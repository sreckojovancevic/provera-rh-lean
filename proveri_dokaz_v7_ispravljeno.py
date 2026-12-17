#!/usr/bin/env python3
"""
proveri_dokaz.py - nezavisna provera Lean 4 dokaza Rimanove hipoteze.
Fokus je na tome da provere budu relevantne za sam dokaz:
1. pretraga izvornog koda za trikove koji zaobilaze kernel ili ostavljaju rupe (komentari se ignorisu)
2. provera toolchain-a, Mathlib izvora/revizije i da li su ciljne teoreme zaista tipa RiemannHypothesis
3. lake build
4. #print axioms i provera tipa svake ciljne teoreme kroz Lean (dozvoljeno: propext, Classical.choice, Quot.sound)
5. leanchecker --fresh (kernel ponovo proverava sve, ukljucujuci Mathlib)
6b. Lean graf zavisnosti: odvojeno konstante u iskazu ciljne teoreme i dokaznom terminu,
uz formalne iskaze lokalnih deklaracija
6. analiza dokazne relevantnosti: lokalne deklaracije, njihove tekstualne zavisnosti,
putanje do ciljne teoreme i deklaracije bez utvrdjene veze sa ciljem.
Ova analiza je staticka i konzervativna; nije zamena za Lean-ov elaborirani graf zavisnosti.
Upotreba (iz foldera projekta, npr. E:\\ALA\\grh-lean\\grh-compact):
python proveri_dokaz.py
python proveri_dokaz.py --brzo
python proveri_dokaz.py --bez-build --bez-leanchecker --timeout 3600
python proveri_dokaz.py --projekat E:\\ALA\\grh-lean\\grh-compact -j 2
python proveri_dokaz.py --samo-relevantnost
python proveri_dokaz.py --samo-graf
"""
import argparse
import csv
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

DOZVOLJENI_AKSIOMI = {"propext", "Classical.choice", "Quot.sound"}
OCEKIVANA_DEF_RH = (
    "def RiemannHypothesis : Prop :=\n"
    "  ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2"
)
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"

# (regex, ozbiljnost, objasnjenje). "GRESKA" obara proveru, "PAZNJA" samo upozorava.
TRIKOVI = [
    (r"\bsorry\b", "GRESKA", "sorry: nedokazan korak"),
    (r"\badmit\b", "GRESKA", "admit: nedokazan korak"),
    (r"(^|\s)axiom\s", "GRESKA", "nova aksioma"),
    (r"\bnative_decide\b", "GRESKA", "native_decide: racunanje van kernela (Lean.ofReduceBool)"),
    (r"\bofReduceBool\b|\bofReduceNat\b", "GRESKA", "kernel veruje kompajliranom kodu"),
    (r"\bimplemented_by\b", "GRESKA", "implemented_by: zamena implementacije"),
    (r"@\[\s*extern\b|\bextern\s+\"", "GRESKA", "extern: spoljni kod"),
    (r"\bunsafe\b", "GRESKA", "unsafe kod"),
    (r"skipKernelTC|debug\.", "GRESKA", "debug opcija (moze iskljuciti proveru kernela)"),
    (r"\baddDecl\b|\baddAndCompile\b|\bEnvironment\.add\b|\breplay\b", "GRESKA", "rucno dodavanje deklaracija u okruzenje"),
    (r"\b(run_cmd|run_elab|run_meta)\b", "GRESKA", "izvrsavanje metaprograma"),
    (r"^\s*(builtin_)?initialize\b", "GRESKA", "initialize blok"),
    (r"^\s*(elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat)\b", "PAZNJA", "sopstvena sintaksa/elaborator"),
    (r"\bimport\s+Lean\b|\bLean\.Elab\b|\bLean\.Meta\b", "PAZNJA", "koristi Lean meta-API"),
    (r"^\s*prelude\b", "GRESKA", "prelude: fajl ne uvozi standardnu biblioteku (moze redefinisati osnove)"),
    (r"^\s*#exit\b", "PAZNJA", "#exit: ostatak fajla se ne proverava"),
    (r"\b(notation|infix|infixl|infixr|prefix|postfix)\b", "PAZNJA", "sopstvena notacija"),
    (r"^\s*(private\s+|protected\s+)?(partial|opaque)\b", "PAZNJA", "partial/opaque definicija"),
]

def ucitaj_tekst(putanja):
    with open(putanja, encoding="utf-8", errors="replace") as f:
        return f.read()

def lean_bez_komentara(tekst):
    """Uklanja -- i /- -/ (ugnezdene) komentare i sadrzaj stringova, cuva redove."""
    out = []
    i, n = 0, len(tekst)
    dubina = 0
    while i < n:
        c = tekst[i]
        if dubina > 0:
            if tekst.startswith("/-", i):
                dubina += 1
                i += 2
                continue
            if tekst.startswith("-/", i):
                dubina -= 1
                i += 2
                continue
            out.append("\n" if c == "\n" else " ")
            i += 1
            continue
        if tekst.startswith("/-", i):
            dubina = 1
            i += 2
            out.append("  ")
            continue
        if tekst.startswith("--", i):
            j = tekst.find("\n", i)
            if j == -1:
                break
            out.append(" " * (j - i))
            i = j
            continue
        if c == '"':
            out.append('"')
            i += 1
            while i < n and tekst[i] != '"':
                if tekst[i] == "\\":
                    i += 1
                    out.append("\n" if i < n and tekst[i] == "\n" else " ")
                    i += 1
                    continue
                out.append("\n" if tekst[i] == "\n" else " ")
                i += 1
            out.append('"')
            i += 1
            continue
        if c == "'" and i + 2 < n and tekst[i + 2] == "'":
            out.append("   ")
            i += 3
            continue
        out.append(c)
        i += 1
    return "".join(out)

class Izvestaj:
    def __init__(self):
        self.greske, self.paznje, self.ok = [], [], []

    def greska(self, s):
        self.greske.append(s)
        print("  [PALO]   " + s)

    def paznja(self, s):
        self.paznje.append(s)
        print("  [PAZNJA] " + s)

    def dobro(self, s):
        self.ok.append(s)
        print("  [OK]     " + s)

def pokreni(cmd, cwd, log=None, timeout=None):
    print("  > " + " ".join(cmd), flush=True)
    t0 = time.time()
    try:
        p = subprocess.run(
            cmd,
            cwd=cwd,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=timeout,
            encoding="utf-8",
            errors="replace",
        )
        out = p.stdout or ""
        rc = p.returncode
    except FileNotFoundError as exc:
        out = f"Nije pronadjena komanda: {exc}"
        rc = 127
    except subprocess.TimeoutExpired as exc:
        partial = exc.stdout or ""
        if isinstance(partial, bytes):
            partial = partial.decode("utf-8", errors="replace")
        out = partial + f"\nIsteklo vreme ({timeout}s) za komandu: {' '.join(cmd)}"
        rc = 124
    if log:
        with open(log, "w", encoding="utf-8", errors="replace") as f:
            f.write(out)
    print("    trajalo %.1f min, izlazni kod %d" % ((time.time() - t0) / 60, rc), flush=True)
    return rc, out

def lean_fajlovi(projekat):
    for koren, dirs, fajlovi in os.walk(projekat):
        dirs[:] = [d for d in dirs if d not in (".lake", ".git", "lake-packages")]
        for f in fajlovi:
            if f.endswith(".lean"):
                yield os.path.join(koren, f)

def korak1_trikovi(projekat, iz):
    print("\n[1] Pretraga izvornog koda za trikove")
    broj, nalazi, test_fajlovi = 0, {}, []
    for p in lean_fajlovi(projekat):
        rel = os.path.relpath(p, projekat)
        ime = os.path.basename(p)
        if ime == "Challenge.lean":
            continue
        if "test" in rel.lower():
            test_fajlovi.append(rel)
        broj += 1
        kod = lean_bez_komentara(ucitaj_tekst(p))
        for br, linija in enumerate(kod.splitlines(), 1):
            for rx, ozb, opis in TRIKOVI:
                if re.search(rx, linija):
                    nalazi.setdefault((ozb, opis), []).append("%s:%d: %s" % (rel, br, linija.strip()[:120]))
    print("  pregledano %d fajlova (Challenge.lean iskljucen kao sablon)" % broj)
    for (ozb, opis), mesta in sorted(nalazi.items()):
        primeri = "\n".join(mesta[:5]) + ("\n... i jos %d" % (len(mesta) - 5) if len(mesta) > 5 else "")
        (iz.greska if ozb == "GRESKA" else iz.paznja)(
            "%s (%d mesta)\n%s" % (opis, len(mesta), primeri)
        )
    if not any(o == "GRESKA" for o, _ in nalazi):
        iz.dobro("nema sorry/axiom/native_decide/unsafe/implemented_by/debug/metaprograma u kodu")
    if test_fajlovi:
        iz.paznja(
            "pronadjeni fajlovi sa nazivom/putanjom 'test' (%d): testovi sami po sebi ne dokazuju teoremu — "
            "kljucni su tip i aksiome ciljne teoreme u koraku 4 (%s)"
            % (len(test_fajlovi), ", ".join(test_fajlovi[:5]))
        )
    for ime in ("lakefile.toml", "lakefile.lean"):
        lf = os.path.join(projekat, ime)
        if os.path.exists(lf):
            s = ucitaj_tekst(lf)
            if re.search(r"debug|skipKernel|trust", s, re.I):
                iz.greska("%s sadrzi sumnjivu opciju (debug/skipKernel/trust)" % ime)
            else:
                iz.dobro("%s nema opcija koje gase kernel" % ime)

def korak2_iskaz(projekat, iz, teoreme, solution_module):
    print("\n[2] Relevantnost teoreme, toolchain i Mathlib")
    if not teoreme:
        iz.greska("lista ciljnih teorema je prazna — nema sta da se verifikuje")
    else:
        iz.dobro("ciljne teoreme za proveru: " + ", ".join(teoreme))
    tc_putanja = os.path.join(projekat, "lean-toolchain")
    if os.path.exists(tc_putanja):
        tc = ucitaj_tekst(tc_putanja).strip()
        if re.fullmatch(r"leanprover/lean4:v4\.\d+\.\d+", tc):
            iz.dobro("zvanicni toolchain: " + tc)
        else:
            iz.greska("toolchain nije zvanicno izdanje: " + tc)
    else:
        iz.greska("nedostaje lean-toolchain")
    for p in lean_fajlovi(projekat):
        kod = lean_bez_komentara(ucitaj_tekst(p))
        if re.search(
            r"\b(def|abbrev|theorem|lemma|structure|class|opaque|axiom|instance)\s+(\S*\.)?(RiemannHypothesis|riemannZeta)\b",
            kod,
        ):
            iz.greska("projekat sam definise RiemannHypothesis/riemannZeta: " + os.path.relpath(p, projekat))
    lokalni_moduli = lean_moduli_projekta(projekat)
    rel_main = lokalni_moduli.get(solution_module)
    if rel_main:
        main = os.path.join(projekat, rel_main)
    else:
        main = os.path.join(projekat, "src", solution_module.replace(".", os.sep) + ".lean")
        if not os.path.exists(main):
            main = os.path.join(projekat, solution_module.replace(".", os.sep) + ".lean")
    if os.path.exists(main):
        kod = lean_bez_komentara(ucitaj_tekst(main))
        for t in teoreme:
            kratko = t.split(".")[-1]
            if re.search(r"\btheorem\s+" + re.escape(kratko) + r"\b", kod):
                iz.dobro(f"modul {solution_module} deklarise teoremu `{kratko}`")
            else:
                iz.paznja(f"deklaracija za `{kratko}` nije nadjena tekstualno u {os.path.relpath(main, projekat)} (moze biti u drugom modulu)")
    else:
        iz.greska("nije nadjen fajl modula %s" % main)
    man_putanja = os.path.join(projekat, "lake-manifest.json")
    ml = None
    if os.path.exists(man_putanja):
        man = json.loads(ucitaj_tekst(man_putanja))
        for pk in man.get("packages", []):
            url = pk.get("url", "")
            if url and not url.startswith(("https://github.com/leanprover-community/", "https://github.com/leanprover/")):
                iz.greska("zavisnost iz nezvanicnog izvora: %s %s" % (pk.get("name"), url))
        ml = next((p for p in man.get("packages", []) if p.get("name") == "mathlib"), None)
        rev = (ml or {}).get("rev", "")
        if ml and ml.get("url", "").rstrip("/").removesuffix(".git") == MATHLIB_URL:
            iz.dobro("Mathlib iz zvanicnog repoa, revizija %s" % (rev[:10] if rev else "nije navedena"))
        else:
            iz.greska("Mathlib nije iz zvanicnog repoa")
    else:
        iz.greska("nedostaje lake-manifest.json")
    mdir = os.path.join(projekat, ".lake", "packages", "mathlib")
    if not os.path.isdir(mdir):
        iz.paznja("Mathlib jos nije preuzet (.lake/packages/mathlib); pokreni `lake exe cache get`")
    else:
        if shutil.which("git"):
            rc_head, head = pokreni(["git", "rev-parse", "HEAD"], mdir)
            rev = (ml or {}).get("rev", "")
            if rc_head == 0 and rev and head.strip() == rev:
                iz.dobro("preuzeti Mathlib je na tacnoj reviziji")
            elif rc_head == 0 and rev:
                iz.greska("preuzeti Mathlib NIJE na reviziji iz manifesta (%s)" % head.strip()[:10])
            else:
                iz.paznja("nije moguce potvrditi reviziju Mathlib-a preko git HEAD")
            rc_st, st = pokreni(["git", "status", "--porcelain", "--untracked-files=no"], mdir)
            if rc_st == 0 and st.strip():
                iz.greska("preuzeti Mathlib je MENJAN:\n" + st.strip()[:500])
            elif rc_st == 0:
                iz.dobro("preuzeti Mathlib nije menjan (git status cist)")
        rz = os.path.join(mdir, "Mathlib", "NumberTheory", "LSeries", "RiemannZeta.lean")
        if os.path.exists(rz) and OCEKIVANA_DEF_RH in ucitaj_tekst(rz):
            iz.dobro("Mathlib-ova definicija RiemannHypothesis odgovara ocekivanoj")
        elif os.path.exists(rz):
            iz.paznja("tekst definicije RiemannHypothesis se razlikuje od ocekivanog sablona; tacan tip se proverava u koraku 4")
        else:
            iz.paznja("nije nadjen Mathlib fajl RiemannZeta.lean; tacan tip se proverava u koraku 4")

def korak3_build(projekat, iz, jobs, log_dir, timeout):
    print("\n[3] lake build")
    cmd = ["lake", "build"] + (["-j", str(jobs)] if jobs else [])
    kod, out = pokreni(cmd, projekat, os.path.join(log_dir, "build.log"), timeout=timeout)
    if kod == 0 and "error:" not in out:
        iz.dobro("build uspesan (%s)" % (re.findall(r"Build completed successfully.*", out) or ["ok"])[-1].strip())
    else:
        greske = [l for l in out.splitlines() if "error" in l.lower()][:10]
        iz.greska("build NIJE uspeo (kod %d):\n%s" % (kod, "\n".join(greske) or out.strip()[:300]))
    if re.search(r"declaration uses 'sorry'", out):
        iz.greska("build prijavljuje 'declaration uses sorry'")
    return kod == 0 and "error:" not in out

# ---------------------------------------------------------------------------
# KORAK 5: LEANCHECKER --fresh
# ---------------------------------------------------------------------------
def korak5_leanchecker(projekat, iz, solution_module, log_dir, timeout):
    print("\n[5] leanchecker --fresh (kernel ponovo proverava sve, ukljucujuci Mathlib)")
    # leanchecker ne trazi export fajl: cita izgradjene .olean fajlove i svaku deklaraciju
    # ponovo provlaci kroz kernel. (`lake build --fresh` ne postoji kao opcija.)
    kod, out = pokreni(
        ["lake", "env", "leanchecker", "--fresh", solution_module],
        projekat,
        os.path.join(log_dir, "leanchecker.log"),
        timeout=timeout,
    )
    if kod == 0:
        iz.dobro("leanchecker --fresh %s: kernel prihvatio sve deklaracije" % solution_module)
    else:
        iz.greska("leanchecker NIJE prosao (kod %d):\n%s"
                  % (kod, "\n".join(out.strip().splitlines()[-10:])))


# ---------------------------------------------------------------------------
# KORAK 6: ANALIZA DOKAZNE RELEVANTNOSTI
# ---------------------------------------------------------------------------
DECL_RE = re.compile(
    r"(?m)^(?P<indent>[ \t]*)(?P<attrs>(?:@\[[^\]]*\][ \t]*)*)"
    r"(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial|"
    r"nonrec|local|scoped)[ \t]+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|opaque|example|instance|"
    r"structure|inductive|class)[ \t]+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_'.]*)"
)
IMPORT_RE = re.compile(r"(?m)^[ \t]*import[ \t]+([A-Za-z0-9_'.]+)")
IDENT_RE_CACHE = {}

def _short_name(name):
    return name.split(".")[-1]

def _normalize_target_name(name):
    return name[7:] if name.startswith("_root_.") else name

def _identifier_pattern(name):
    if name not in IDENT_RE_CACHE:
        IDENT_RE_CACHE[name] = re.compile(
            r"(?<![A-Za-z0-9_'.])" + re.escape(name) + r"(?![A-Za-z0-9_'.])"
        )
    return IDENT_RE_CACHE[name]

def _read_lean_sources(project):
    sources = {}
    for path in lean_fajlovi(project):
        rel = os.path.relpath(path, project).replace("\\", "/")
        raw = ucitaj_tekst(path)
        clean = lean_bez_komentara(raw)
        sources[rel] = {"raw": raw, "clean": clean}
    return sources

def _extract_declarations(sources):
    declarations = {}
    file_imports = {}
    for rel, data in sources.items():
        clean = data["clean"]
        imports = IMPORT_RE.findall(clean)
        file_imports[rel] = imports
        matches = [m for m in DECL_RE.finditer(clean) if not m.group("indent")]
        for idx, match in enumerate(matches):
            start = match.start()
            end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean)
            block = clean[start:end]
            line_no = clean.count("\n", 0, start) + 1
            kind = match.group("kind")
            name = match.group("name")
            key = f"{rel}::{name}"
            statement = block.split(":=", 1)[0].strip()
            statement = re.sub(r"\s+", " ", statement)
            declarations[key] = {
                "key": key,
                "file": rel,
                "line": line_no,
                "kind": kind,
                "name": name,
                "short": _short_name(name),
                "statement": statement[:1000],
                "block": block,
            }
    return declarations, file_imports

def _build_candidate_edges(declarations):
    by_name = {}
    for key, decl in declarations.items():
        by_name.setdefault(decl["name"], []).append(key)
        by_name.setdefault(decl["short"], []).append(key)
    edges = {key: set() for key in declarations}
    for key, decl in declarations.items():
        block = decl["block"]
        for candidate, owners in by_name.items():
            if candidate == decl["name"] or candidate == decl["short"]:
                continue
            if _identifier_pattern(candidate).search(block):
                for owner in owners:
                    if owner != key:
                        edges[key].add(owner)
    return edges

def _resolve_target_keys(target_names, declarations):
    targets = set()
    requested = set()
    for t in target_names:
        norm = _normalize_target_name(t)
        requested.add(norm)
        requested.add(_short_name(norm))
    for key, decl in declarations.items():
        if decl["name"] in requested or decl["short"] in requested:
            targets.add(key)
    return targets

def _reachable_dependencies(targets, edges):
    relevant = set(targets)
    queue = list(targets)
    while queue:
        current = queue.pop()
        for dependency in edges.get(current, ()):
            if dependency not in relevant:
                relevant.add(dependency)
                queue.append(dependency)
    return relevant

def _dependency_paths(targets, edges):
    paths = {target: [target] for target in targets}
    queue = list(targets)
    while queue:
        current = queue.pop(0)
        for dependency in sorted(edges.get(current, ())):
            if dependency not in paths:
                paths[dependency] = paths[current] + [dependency]
                queue.append(dependency)
    return paths

def _import_reachability(target_files, file_imports, source_files):
    module_to_file = {}
    for rel in source_files:
        module = rel[:-5].replace("/", ".") if rel.endswith(".lean") else rel
        module_to_file[module] = rel
    seen = set()
    queue = list(target_files)
    while queue:
        current = queue.pop()
        if current in seen:
            continue
        seen.add(current)
        for module in file_imports.get(current, []):
            imported_file = module_to_file.get(module)
            if imported_file and imported_file not in seen:
                queue.append(imported_file)
    return seen

def korak6_relevantnost(projekat, iz, teoreme, solution_module, log_dir):
    print("\n[6] Analiza relevantnosti Lean teorija i pomocnih deklaracija")
    sources = _read_lean_sources(projekat)
    declarations, file_imports = _extract_declarations(sources)
    if not declarations:
        iz.paznja("nisu pronadjene top-level deklaracije za staticku analizu")
        return
    targets = _resolve_target_keys(teoreme, declarations)
    if not targets:
        iz.greska(
            "ciljna deklaracija nije pronadjena u lokalnim .lean fajlovima; "
            "nije moguce izgraditi lokalni graf relevantnosti"
        )
        return
    edges = _build_candidate_edges(declarations)
    relevant = _reachable_dependencies(targets, edges)
    paths = _dependency_paths(targets, edges)
    target_files = {declarations[t]["file"] for t in targets}
    imported_files = _import_reachability(target_files, file_imports, sources)
    rows = []
    for key, decl in sorted(declarations.items()):
        deps = sorted(edges.get(key, ()))
        users = sorted(k for k, ds in edges.items() if key in ds)
        if key in targets:
            status = "CILJNA TEOREMA"
        elif key in relevant:
            status = "KANDIDAT ZA DOKAZNI LANAC"
        elif decl["file"] in imported_files:
            status = "UVEZEN FAJL, VEZA SA CILJEM NIJE NADJENA"
        else:
            status = "NEMA UTVRDJENE VEZE SA CILJEM"
        rows.append({
            "status": status,
            "kind": decl["kind"],
            "name": decl["name"],
            "file": decl["file"],
            "line": decl["line"],
            "statement": decl["statement"],
            "candidate_dependencies": "; ".join(deps),
            "candidate_users": "; ".join(users),
            "path_from_target": " -> ".join(paths.get(key, [])),
        })
    csv_path = os.path.join(log_dir, "relevantnost_deklaracija.csv")
    json_path = os.path.join(log_dir, "relevantnost_deklaracija.json")
    summary_path = os.path.join(log_dir, "relevantnost_izvestaj.txt")
    with open(csv_path, "w", newline="", encoding="utf-8-sig") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)
    with open(json_path, "w", encoding="utf-8") as f:
        json.dump({
            "analysis_type": "static lexical candidate dependency analysis",
            "warning": (
                "Not a Lean AST or kernel dependency graph. Candidate edges may "
                "contain false positives and false negatives."
            ),
            "targets": sorted(targets),
            "declarations": rows,
            "imports": file_imports,
        }, f, ensure_ascii=False, indent=2)
    counts = {}
    for row in rows:
        counts[row["status"]] = counts.get(row["status"], 0) + 1
    with open(summary_path, "w", encoding="utf-8") as f:
        f.write("IZVESTAJ O RELEVANTNOSTI LEAN DEKLARACIJA\n")
        f.write("=" * 72 + "\n")
        f.write("Ciljne deklaracije:\n")
        for target in sorted(targets):
            f.write(f"  - {target}\n")
        f.write("\nBroj deklaracija: %d\n" % len(rows))
        for status, count in sorted(counts.items()):
            f.write(f"  {status}: {count}\n")
        f.write("\nTUMACENJE:\n")
        f.write(
            "KANDIDAT ZA DOKAZNI LANAC znaci da je pronadjena tekstualna "
            "putanja zavisnosti ka ciljnoj teoremi. To nije potvrda da je "
            "matematicki korak smislen ili neophodan.\n"
        )
        f.write(
            "NEMA UTVRDJENE VEZE znaci da ova staticka analiza nije pronasla "
            "putanju. To nije dokaz da je deklaracija beskorisna.\n"
        )
        f.write(
            "UVEZEN FAJL sam po sebi ne znaci da su sve njegove deklaracije "
            "koriscene u dokazu.\n"
        )
        f.write(
            "Za definitivnu proveru stvarnih zavisnosti potreban je izvoz "
            "Lean elaboriranog Environment/Declaration dependency grafa.\n"
        )
    print("  analizirano deklaracija: %d" % len(rows))
    for status, count in sorted(counts.items()):
        print("  %s: %d" % (status, count))
    print("  CSV: " + csv_path)
    print("  JSON: " + json_path)
    print("  izvestaj: " + summary_path)
    iz.dobro(
        "staticka analiza relevantnosti zavrsena; rezultati su kandidati "
        "za rucnu proveru, ne presuda o matematickoj vrednosti"
    )

def tipovi_iz_challenge(projekat):
    """Iz Challenge.lean (sablon sa sorry) cita tvrdnje: ime -> tip, kako ih je autor najavio."""
    p = os.path.join(projekat, "Challenge.lean")
    if not os.path.exists(p):
        return {}, []
    kod = lean_bez_komentara(ucitaj_tekst(p))
    tipovi = {}
    for m in re.finditer(r"(?m)^theorem\s+(\S+)\s*:\s*(.*?)\s*:=", kod, re.S):
        tipovi[m.group(1)] = " ".join(m.group(2).split())
    return tipovi, IMPORT_RE.findall(kod)

def _nadji_tip_za_teoremu(t, tipovi):
    """Vraca tip samo za eksplicitno i nedvosmisleno uparivanje sa Challenge.lean."""
    norm = _normalize_target_name(t)
    if norm in tipovi:
        return tipovi[norm]
    kratko = norm.split(".")[-1]
    pogodci = [tip for ime, tip in tipovi.items() if ime.split(".")[-1] == kratko]
    return pogodci[0] if len(pogodci) == 1 else None


def korak4_aksiomi(projekat, iz, teoreme, solution_module, log_dir, timeout):
    print("\n[4] #print axioms i provera tipa svake teoreme kroz Lean")
    if not teoreme:
        iz.greska("preskocena provera tipa i aksioma jer nema ciljnih teorema")
        return {"potvrdjeni_tipovi": 0, "samo_postojanje": 0}
    tipovi, _ = tipovi_iz_challenge(projekat)
    if tipovi:
        print("  Tvrdnje iz Challenge.lean (sta autor tvrdi da je dokazao):")
        for t, ty in tipovi.items():
            print("    %s : %s" % (t, ty))
    st = os.path.join(projekat, "src", "Statements.lean")
    if os.path.exists(st):
        imp = IMPORT_RE.findall(lean_bez_komentara(ucitaj_tekst(st)))
        if all(i == "Mathlib" or i.startswith("Mathlib.") for i in imp):
            iz.dobro("Statements.lean (definicije tvrdnji) uvozi samo Mathlib")
        else:
            iz.greska("Statements.lean uvozi nesto osim Mathlib-a: " + ", ".join(imp))
    sadrzaj = "import %s\n" % solution_module
    provereni_tipovi = {}
    for idx, t in enumerate(teoreme):
        norm = _normalize_target_name(t)
        expr = f"_root_.{norm}"
        sadrzaj += "#print axioms %s\n" % expr
        ocekivani_tip = _nadji_tip_za_teoremu(t, tipovi)
        if ocekivani_tip:
            provereni_tipovi[idx] = ocekivani_tip
            sadrzaj += "example : %s := %s\n" % (ocekivani_tip, expr)
        else:
            sadrzaj += "#check %s\n" % expr
    sadrzaj += "\n#print RiemannHypothesis\n"
    for ty in sorted(set(tipovi.values()) - {"RiemannHypothesis"}):
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", ty):
            sadrzaj += "#print %s\n" % ty
    fd, tmp = tempfile.mkstemp(suffix=".lean", prefix="provera_")
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(sadrzaj)
    try:
        kod, out = pokreni(["lake", "env", "lean", tmp], projekat,
                           os.path.join(log_dir, "axioms.log"), timeout=timeout)
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    out = out.replace("\r", "")
    if kod != 0:
        iz.greska("Lean nije prihvatio proveru tipova/aksioma za %s (kod %d):\n%s"
                  % (solution_module, kod, "\n".join(out.splitlines()[:10])))
        return {"potvrdjeni_tipovi": 0, "samo_postojanje": 0}
    kratka_imena = [_normalize_target_name(t).split(".")[-1] for t in teoreme]
    broj_kratkih = {ime: kratka_imena.count(ime) for ime in set(kratka_imena)}
    potvrdjeni_tipovi = 0
    samo_postojanje = 0
    for idx, t in enumerate(teoreme):
        norm = _normalize_target_name(t)
        kratko = norm.split(".")[-1]
        if broj_kratkih[kratko] > 1:
            iz.paznja("aksiomi za %s nisu automatski upareni: vise ciljnih teorema deli kratko ime `%s`" % (t, kratko))
            continue
        m = re.search(r"'[^']*\b" + re.escape(kratko) + r"' depends on axioms: \[([^\]]*)\]", out)
        tip = provereni_tipovi.get(idx)
        if m:
            ax = {a.strip() for a in m.group(1).split(",") if a.strip()}
            visak = ax - DOZVOLJENI_AKSIOMI
            if visak:
                iz.greska("%s koristi NEDOZVOLJENE aksiome: %s" % (t, ", ".join(sorted(visak))))
            elif tip:
                potvrdjeni_tipovi += 1
                iz.dobro("POTVRDJEN TIP: %s : %s  | aksiome [%s]" % (kratko, tip, ", ".join(sorted(ax))))
            else:
                samo_postojanje += 1
                iz.paznja(
                    "SAMO POSTOJANJE (#check): %s ima aksiome [%s], ali tip nije uparen sa Challenge.lean "
                    "(potvrdjeno postojanje i tip izraza, ne kompatibilnost sa ocekivanim tipom)"
                    % (kratko, ", ".join(sorted(ax)))
                )
        elif re.search(r"'[^']*\b" + re.escape(kratko) + r"' does not depend on any axioms", out):
            if tip:
                potvrdjeni_tipovi += 1
                iz.dobro("POTVRDJEN TIP: %s : %s  | bez aksioma" % (kratko, tip))
            else:
                samo_postojanje += 1
                iz.paznja(
                    "SAMO POSTOJANJE (#check): %s nema aksioma, ali tip nije uparen sa Challenge.lean "
                    "(potvrdjeno postojanje i tip izraza, ne kompatibilnost sa ocekivanim tipom)"
                    % kratko
                )
        else:
            iz.greska("nema ispisa aksioma za %s (proveri axioms.log)" % t)
    rh = re.search(
        r"def RiemannHypothesis : Prop :=\n?(.*?)(?=\n(?:def |theorem |lemma |axiom |inductive |structure |#print |example )|\Z)",
        out,
        re.S,
    )
    if rh:
        telo = " ".join(rh.group(1).split())
        print("  Lean kaze da je RiemannHypothesis:\n" + telo)
        delovi = ["riemannZeta s = 0", "s = -2 * (", "s ≠ 1", "s.re = 1 / 2"]
        if telo.startswith("∀ (s : ℂ)") and all(d in telo for d in delovi):
            iz.dobro("RiemannHypothesis je Mathlib-ova definicija (svaka netrivijalna nula zeta ima Re = 1/2)")
        else:
            iz.greska("definicija RiemannHypothesis izgleda neocekivano: " + telo)
    else:
        iz.paznja("nije uhvacen ispis #print RiemannHypothesis, vidi axioms.log")
    return {"potvrdjeni_tipovi": potvrdjeni_tipovi, "samo_postojanje": samo_postojanje}

# ---------------------------------------------------------------------------
# KORAK 6b: TACAN GRAF ZAVISNOSTI IZ LEAN-A
# ---------------------------------------------------------------------------
LEAN_ZAVISNOSTI = r'''
import Lean
%(imports)s
open Lean
open Lean.Meta

def valueDeps (ci : ConstantInfo) : NameSet :=
  -- allowOpaque := true je neophodan da bi se dobile i vrednosti theorem/opaque deklaracija.
  match ci.value? true with
  | some v => v.getUsedConstantsAsSet
  | none => {}

def zatvorenje (env : Environment) (pocetne : NameSet) : NameSet := Id.run do
  let mut vidjeno := pocetne
  let mut stek := pocetne.toList
  while !stek.isEmpty do
    match stek with
    | [] => break
    | n :: ostatak =>
      stek := ostatak
      if let some ci := env.find? n then
        for m in ci.getUsedConstantsAsSet do
          if !vidjeno.contains m then
            vidjeno := vidjeno.insert m
            stek := m :: stek
  return vidjeno

def lokalniModuli : Array Name := #[%(moduli)s]
def ciljevi : Array Name := #[%(ciljevi)s]

run_meta do
  let env ← getEnv
  let mut targetTypeSeeds : NameSet := {}
  let mut targetProofSeeds : NameSet := {}
  let mut targetRows : Array String := #[]
  for c in ciljevi do
    let some ci := env.find? c | throwError "nema ciljne deklaracije {c}"
    let td := ci.type.getUsedConstantsAsSet
    let vd := valueDeps ci
    targetTypeSeeds := targetTypeSeeds ++ td
    targetProofSeeds := targetProofSeeds ++ vd
    let ty ← ppExpr ci.type
    let tyText := (toString ty).replace "\t" " " |>.replace "\n" " "
    let typeNames := String.intercalate ";" (td.toList.map toString)
    let valueNames := String.intercalate ";" (vd.toList.map toString)
    targetRows := targetRows.push
      (String.intercalate "\t" [toString "TARGET", toString c, typeNames, valueNames, tyText])
  let typeClosure := zatvorenje env targetTypeSeeds
  let proofClosure := zatvorenje env targetProofSeeds
  let mut combinedClosure := typeClosure ++ proofClosure
  let mut proofClosure := proofClosure
  for c in ciljevi do
    combinedClosure := combinedClosure.insert c
    proofClosure := proofClosure.insert c
  let mut lokalSet : NameSet := {}
  for m in lokalniModuli do
    lokalSet := lokalSet.insert m
  let mut rows : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    let modIme := env.header.moduleNames[i]!
    unless lokalSet.contains modIme do continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      let prikaz := (privateToUserName? n).getD n
      let rng ← findDeclarationRanges? n
      let pomocna := prikaz.isInternalDetail || rng.isNone || ci.isCtor ||
        (ci matches .recInfo _) || isAuxRecursor env n ||
        isNoConfusion env n || env.isProjectionFn n
      let vrsta := match ci with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "rec"
        | .quotInfo _ => "quot"
      let red := match rng with
        | some r => toString r.range.pos.line
        | none => "0"
      let td := ci.type.getUsedConstantsAsSet
      let vd := valueDeps ci
      let typeNames := String.intercalate ";" (td.toList.map toString)
      let valueNames := String.intercalate ";" (vd.toList.map toString)
      let typeTextFmt ← ppExpr ci.type
      let typeText := (toString typeTextFmt).replace "\t" " " |>.replace "\n" " "
      let typeFlag := if typeClosure.contains n then "DA" else "NE"
      let proofFlag := if proofClosure.contains n then "DA" else "NE"
      let combinedFlag := if combinedClosure.contains n then "DA" else "NE"
      let role := if pomocna then "pomocna" else "glavna"
      rows := rows.push (String.intercalate "\t" [
        "DECL", toString modIme, toString prikaz, vrsta, red, role,
        typeFlag, proofFlag, combinedFlag, typeNames, valueNames, typeText
      ])
  let output := String.intercalate "\n" (targetRows ++ rows).toList ++ "\n"
  IO.FS.writeFile %(izlaz)s output
  IO.println s!"Lean dependency audit: {rows.size} local declarations; type branch {typeClosure.size}; proof branch {proofClosure.size}"
'''

def lean_moduli_projekta(projekat):
    """Vraca Lean module iz Lake source direktorijuma; obuhvata lakefile.toml/lean."""
    src = "."
    toml = os.path.join(projekat, "lakefile.toml")
    leanfile = os.path.join(projekat, "lakefile.lean")
    if os.path.exists(toml):
        text = ucitaj_tekst(toml)
        m = re.search(r'(?m)^\s*srcDir\s*=\s*"([^"]+)"', text)
        if m:
            src = m.group(1)
    elif os.path.exists(leanfile):
        text = ucitaj_tekst(leanfile)
        m = re.search(r'\bsrcDir\s*(?::=|=)\s*"([^"]+)"', text)
        if m:
            src = m.group(1)
    project_root = os.path.realpath(projekat)
    source_root = os.path.realpath(os.path.join(projekat, src))
    modules = {}
    for path in lean_fajlovi(projekat):
        real_path = os.path.realpath(path)
        try:
            common = os.path.commonpath([source_root, real_path])
        except ValueError:
            continue
        if common != source_root:
            continue
        rel = os.path.relpath(real_path, source_root)
        if not rel.endswith(".lean"):
            continue
        module = rel[:-5].replace(os.sep, ".")
        if module == "Challenge" or module.endswith(".Challenge"):
            continue
        modules[module] = os.path.relpath(real_path, project_root).replace("\\", "/")
    return modules

def lean_ime(n):
    cisto = _normalize_target_name(n).lstrip(".")
    return "`" + ".".join(
        "«%s»" % d if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", d) else d
        for d in cisto.split(".")
        if d
    )

def lean_import_ime(n):
    """Lean module identifier for an import command (without Name-literal backtick)."""
    return ".".join(
        "«%s»" % d if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", d) else d
        for d in n.split(".") if d
    )

def korak6b_graf(projekat, iz, teoreme, solution_module, log_dir, timeout):
    print("\n[6b] Lean graf zavisnosti: odvojeno iskaz teoreme i dokazni term")
    if not teoreme:
        iz.greska("preskocen graf zavisnosti jer nema ciljnih teorema")
        return None
    moduli = lean_moduli_projekta(projekat)
    if not moduli:
        iz.greska("nije pronadjen nijedan lokalni Lean modul u Lake source direktorijumu")
        return None
    import_names = sorted(set(moduli) | {solution_module})
    imports = "\n".join("import " + lean_import_ime(m) for m in import_names)
    izlaz = os.path.join(log_dir, "zavisnosti_lean.tsv")
    if os.path.exists(izlaz):
        os.remove(izlaz)
    sadrzaj = LEAN_ZAVISNOSTI % {
        "imports": imports,
        "moduli": ", ".join(lean_ime(m) for m in sorted(moduli)),
        "ciljevi": ", ".join(lean_ime(t) for t in teoreme),
        "izlaz": json.dumps(izlaz.replace("\\", "/")),
    }
    fd, tmp = tempfile.mkstemp(suffix=".lean", prefix="zavisnosti_")
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(sadrzaj)
    try:
        kod, out = pokreni(
            ["lake", "env", "lean", tmp],
            projekat,
            os.path.join(log_dir, "zavisnosti_lean.log"),
            timeout=timeout,
        )
    finally:
        if os.path.exists(tmp):
            os.remove(tmp)
    if kod != 0 or not os.path.exists(izlaz):
        iz.greska(
            "Lean nije izracunao graf zavisnosti. Proveri build i log: "
            + "\n".join(out.replace("\r", "").splitlines()[:12])
        )
        return None
    target_rows, decl_rows = [], []
    for line in ucitaj_tekst(izlaz).splitlines():
        if not line.strip():
            continue
        parts = line.split("\t", 11)
        if parts[0] == "TARGET" and len(parts) == 5:
            target_rows.append(parts)
        elif parts[0] == "DECL" and len(parts) == 12:
            decl_rows.append(parts)
    if not target_rows:
        iz.greska("Lean graf nema TARGET red; ne mogu razdvojiti iskaz od dokaznog terma")
        return None
    main_rows = [r for r in decl_rows if r[5] == "glavna"]
    type_used = [r for r in main_rows if r[6] == "DA"]
    proof_used = [r for r in main_rows if r[7] == "DA"]
    either_used = [r for r in main_rows if r[8] == "DA"]
    neither_used = [r for r in main_rows if r[8] != "DA"]
    per_module = {}
    for r in main_rows:
        counts = per_module.setdefault(r[1], {"all": 0, "type": 0, "proof": 0, "either": 0})
        counts["all"] += 1
        counts["type"] += (r[6] == "DA")
        counts["proof"] += (r[7] == "DA")
        counts["either"] += (r[8] == "DA")

    def write_tsv(path, header, rows):
        with open(path, "w", encoding="utf-8-sig", newline="") as f:
            f.write("\t".join(header) + "\n")
            for row in rows:
                f.write("\t".join(row) + "\n")

    detail_path = os.path.join(log_dir, "lean_deklaracije_i_zavisnosti.tsv")
    write_tsv(
        detail_path,
        ["modul", "deklaracija", "vrsta", "linija", "kategorija",
         "u_iskazu_cilja", "u_dokaznom_lancu", "u_ukupnom_zatvorenju",
         "direktne_zavisnosti_tipa", "direktne_zavisnosti_vrednosti",
         "formalni_iskaz_deklaracije"],
        [[r[1], r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[9], r[10], r[11]]
         for r in decl_rows],
    )
    target_path = os.path.join(log_dir, "lean_ciljne_teoreme.tsv")
    write_tsv(
        target_path,
        ["ciljna_deklaracija", "direktne_zavisnosti_tipa",
         "direktne_zavisnosti_dokaznog_terma", "formalni_iskaz_cilja"],
        [[r[1], r[2], r[3], r[4]] for r in target_rows],
    )
    unused_path = os.path.join(log_dir, "nekoriscene_deklaracije.txt")
    with open(unused_path, "w", encoding="utf-8") as f:
        f.write("LOKALNE DEKLARACIJE VAN TRANZITIVNOG ZATVORENJA CILJNE TEOREME\n")
        f.write("=" * 78 + "\n")
        f.write("Nisu nadjene u zatvorenju tipa niti dokaznog terma cilja.\n")
        f.write("To ne znaci da su matematicki beskorisne ili da nemaju nezavisnu vrednost.\n")
        for r in sorted(neither_used, key=lambda x: (x[1], int(x[4]) if x[4].isdigit() else 0, x[2])):
            f.write(f"  {r[1]}:{r[4]}  {r[3]} {r[2]}\n")
        f.write("\nFAJLOVI BEZ I JEDNE DEKLARACIJE U ZATVORENJU:\n")
        modules_with_used = {r[1] for r in either_used}
        all_modules = {r[1] for r in main_rows}
        for module in sorted(all_modules - modules_with_used):
            f.write(f"  {module}\n")
    summary_path = os.path.join(log_dir, "lean_graf_relevantnosti.txt")
    with open(summary_path, "w", encoding="utf-8") as f:
        f.write("LEAN AUDIT: ISKAZ CILJA I DOKAZNI TERM\n")
        f.write("=" * 78 + "\n")
        f.write("CILJNE DEKLARACIJE I NJIHOVI FORMALNI ISKAZI\n")
        for r in target_rows:
            f.write(f"\n{r[1]}\n")
            f.write(f"  direktne zavisnosti tipa: {r[2]}\n")
            f.write(f"  direktne zavisnosti dokaznog terma: {r[3]}\n")
            f.write(f"  iskaz: {r[4]}\n")
        f.write("\nLOKALNE DEKLARACIJE (glavne, bez generisanih pomocnih)\n")
        f.write(f"  ukupno: {len(main_rows)}\n")
        f.write(f"  u zatvorenju iskaza cilja: {len(type_used)}\n")
        f.write(f"  u zatvorenju dokaznog terma cilja: {len(proof_used)}\n")
        f.write(f"  u bar jednoj grani: {len(either_used)}\n")
        f.write(f"  van obe grane: {len(neither_used)}\n")
        f.write("PO MODULU\n")
        for module, counts in sorted(per_module.items()):
            f.write(
                f"  {module}: ukupno={counts['all']}, iskaz={counts['type']}, "
                f"dokaz={counts['proof']}, unija={counts['either']}\n"
            )
        f.write("\nTUMACENJE\n")
        f.write(
            "Grana iskaza pocinje od konstanti u tipu ciljne teoreme. Grana dokaza "
            "pocinje od konstanti u dokaznom terminu ciljne teoreme. Za svaku "
            "dostignutu konstantu ukljucene su njene zavisnosti iz tipa i vrednosti.\n"
        )
        f.write(
            "Graf meri formalne zavisnosti Lean deklaracija. Ne meri intelektualnu "
            "vaznost, originalnost, minimalnost niti matematicku korisnost leme.\n"
        )
        f.write(
            "Deklaracija u grani iskaza moze biti deo tipa ili definicije, a ne "
            "dokaznog argumenta. Deklaracija u grani dokaza pojavljuje se u "
            "dokaznom terminu ili u njegovom tranzitivnom zatvorenju.\n"
        )
    print(f"  lokalnih deklaracija (glavne): {len(main_rows)}")
    print(f"  u zatvorenju iskaza cilja: {len(type_used)}")
    print(f"  u zatvorenju dokaznog terma cilja: {len(proof_used)}")
    print(f"  u jednoj ili obe grane: {len(either_used)}")
    print(f"  van obe grane: {len(neither_used)}")
    print("  detalji: " + detail_path)
    print("  iskazi ciljeva: " + target_path)
    print("  izvestaj: " + summary_path)
    print("  nekoriscene deklaracije: " + unused_path)
    iz.dobro(
        "Lean je izvezao odvojene grane zavisnosti iskaza i dokaznog terma; "
        "matematicka relevantnost se procenjuje zasebno"
    )
    if neither_used:
        iz.paznja(
            f"{len(neither_used)} lokalnih deklaracija nije u zatvorenju iskaza ni dokaznog terma cilja"
        )
    return {
        "glavne": len(main_rows),
        "iskaz": len(type_used),
        "dokaz": len(proof_used),
        "koriscene": len(either_used),
        "nekoriscene": len(neither_used),
        "fajlovi": len(per_module),
        "mrtvi_fajlovi": len({r[1] for r in main_rows} - {r[1] for r in either_used}),
    }

def main():
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    ap = argparse.ArgumentParser(description="Provera Lean dokaza Rimanove hipoteze")
    ap.add_argument("--projekat", default=".", help="folder sa lean-toolchain (podrazumevano: trenutni)")
    ap.add_argument("--bez-build", action="store_true", help="preskoci lake build")
    ap.add_argument("--bez-aksioma", action="store_true", help="preskoci #print axioms i proveru tipa")
    ap.add_argument("--bez-leanchecker", action="store_true", help="preskoci leanchecker --fresh")
    ap.add_argument("--bez-relevantnosti", action="store_true", help="preskoci staticku analizu dokazne relevantnosti")
    ap.add_argument("--samo-relevantnost", action="store_true", help="pokreni samo staticku analizu relevantnosti")
    ap.add_argument("--bez-grafa", action="store_true", help="preskoci tacan Lean graf zavisnosti (korak 6b)")
    ap.add_argument("--samo-graf", action="store_true", help="pokreni lake build pa Lean graf svih lokalnih modula")
    ap.add_argument("--brzo", action="store_true", help="isto sto i --bez-build --bez-leanchecker")
    ap.add_argument("-j", type=int, default=0, help="broj paralelnih Lean procesa za build (npr. 2)")
    ap.add_argument("--timeout", type=int, default=None, help="maksimalno vreme u sekundama po komandi")
    a = ap.parse_args()
    if a.brzo:
        a.bez_build = a.bez_leanchecker = True
    projekat = os.path.abspath(a.projekat)
    treba_lean = (not a.samo_relevantnost) and (
        a.samo_graf or (not (a.bez_build and a.bez_aksioma and a.bez_leanchecker and a.bez_grafa))
    )
    if (not a.samo_relevantnost) and not os.path.exists(os.path.join(projekat, "lean-toolchain")):
        sys.exit("Nema lean-toolchain u %s. Pokreni iz foldera projekta ili zadaj --projekat." % projekat)
    if treba_lean and not shutil.which("lake"):
        sys.exit("Nije nadjen `lake`. Instaliraj elan ili koristi --samo-relevantnost.")
    teoreme, solution_module = ["_root_.riemannHypothesis"], "Main"
    cj = os.path.join(projekat, "comparator.json")
    if os.path.exists(cj):
        c = json.loads(ucitaj_tekst(cj))
        teoreme = c.get("theorem_names", teoreme)
        solution_module = c.get("solution_module", solution_module)
    log_dir = os.path.join(projekat, "provera-logovi")
    os.makedirs(log_dir, exist_ok=True)
    print("Provera Lean dokaza u: " + projekat)
    print("Modul: " + solution_module)
    print("Teoreme: " + (", ".join(teoreme) if teoreme else "(nijedna)"))
    iz = Izvestaj()
    if a.samo_graf:
        preskoceno = ["trikovi", "toolchain/Mathlib", "aksiomi/tip", "leanchecker", "relevantnost"]
    elif a.samo_relevantnost:
        preskoceno = ["trikovi", "toolchain/Mathlib", "build", "aksiomi/tip", "leanchecker", "graf zavisnosti"]
    else:
        preskoceno = [
            n
            for n, s in (
                ("build", a.bez_build),
                ("aksiomi/tip", a.bez_aksioma),
                ("leanchecker", a.bez_leanchecker),
                ("relevantnost", a.bez_relevantnosti),
                ("graf zavisnosti", a.bez_grafa),
            )
            if s
        ]
    graf = None
    ok4 = False
    ishod4 = {"potvrdjeni_tipovi": 0, "samo_postojanje": 0}
    build_ok = True
    if a.samo_graf:
        build_ok = korak3_build(projekat, iz, a.j, log_dir, a.timeout)
        if build_ok:
            graf = korak6b_graf(projekat, iz, teoreme, solution_module, log_dir, a.timeout)
        else:
            iz.paznja("Lean graf nije pokrenut jer je lake build neuspesan")
    elif a.samo_relevantnost:
        korak6_relevantnost(projekat, iz, teoreme, solution_module, log_dir)
    else:
        korak1_trikovi(projekat, iz)
        korak2_iskaz(projekat, iz, teoreme, solution_module)
        if not a.bez_build:
            build_ok = korak3_build(projekat, iz, a.j, log_dir, a.timeout)
        if not a.bez_aksioma:
            pre4 = len(iz.greske)
            ishod4 = korak4_aksiomi(projekat, iz, teoreme, solution_module, log_dir, a.timeout)
            ok4 = len(iz.greske) == pre4
        if not a.bez_leanchecker:
            korak5_leanchecker(projekat, iz, solution_module, log_dir, a.timeout)
        if not a.bez_relevantnosti:
            korak6_relevantnost(projekat, iz, teoreme, solution_module, log_dir)
        if not a.bez_grafa:
            if a.bez_build:
                iz.paznja("Lean graf je preskocen jer je zadato --bez-build; bez sveze izgradnje graf moze citati zastarele .olean fajlove")
                preskoceno.append("graf zavisnosti (bez sveze izgradnje)")
            elif build_ok:
                graf = korak6b_graf(projekat, iz, teoreme, solution_module, log_dir, a.timeout)
            else:
                iz.paznja("Lean graf nije pokrenut jer je lake build neuspesan")
    print("\n" + "=" * 70)
    print("ODGOVOR NA PITANJE: da li je tvrdnja autora tacno ono sto je provereno?")
    if ok4 and ishod4["potvrdjeni_tipovi"] > 0 and ishod4["samo_postojanje"] == 0:
        print("  DA, za iskaz: ciljne teoreme (%d) imaju eksplicitno uparene i potvrdjene tipove,"
              % ishod4["potvrdjeni_tipovi"])
        print("  bez dodatnih pretpostavki i samo uz dozvoljene standardne aksiome.")
    elif ok4 and ishod4["potvrdjeni_tipovi"] > 0 and ishod4["samo_postojanje"] > 0:
        print("  DELIMICNO: %d ciljnih teorema ima potvrdjen ocekivani tip, dok je za %d potvrdjeno"
              % (ishod4["potvrdjeni_tipovi"], ishod4["samo_postojanje"]))
        print("  samo postojanje/provera izraza (#check bez uparivanja sa ocekivanim tipom).")
    elif ok4 and ishod4["samo_postojanje"] > 0:
        print("  NE POTPUNO: potvrdjeno je samo postojanje/izraz (#check) za %d teorema, ali tip"
              % ishod4["samo_postojanje"])
        print("  nije eksplicitno uparen sa ocekivanim tipom — samo #check ne dokazuje trazenu tvrdnju.")
    else:
        print("  Iskaz nije potvrdjen u ovom pokretanju (korak 4 preskocen ili pao).")
    if graf:
        print("  Lokalnih deklaracija (glavne): %d." % graf["glavne"])
        print("  U zatvorenju iskaza cilja: %d; u zatvorenju dokaznog terma: %d."
              % (graf["iskaz"], graf["dokaz"]))
        print("  U najmanje jednoj grani: %d; van obe grane: %d."
              % (graf["koriscene"], graf["nekoriscene"]))
        print("  Prisustvo u grafu nije procena matematicke vaznosti, originalnosti ili namere autora.")
        print("  Lean graf pokazuje konstante u elaboriranim tipovima i dokaznim terminima.")
        print("  Skripta ne izvodi zakljucak o autorovoj nameri niti sama ocenjuje matematicku snagu argumenta.")
    print("=" * 70)
    if iz.greske:
        print("PRESUDA: PALO (%d problema)" % len(iz.greske))
        for g in iz.greske:
            print("  - " + g.splitlines()[0])
    else:
        if preskoceno:
            print("PRESUDA: PROSLO ZA URADJENE KORAKE (nepotpuno)")
            if a.samo_relevantnost:
                print("  Pokrenuta je samo staticka analiza relevantnosti; Lean dokaz nije validiran.")
            else:
                print("  Provere su prosle za pokrenute korake, ali bez svih Lean validacionih koraka.")
                print("  Ovo nije kompletna potvrda formalnog dokaza.")
        else:
            print("PRESUDA: PROSLO")
            print("  Lean provere su prosle za pokrenute korake.")
            print("  Staticka analiza (korak 6) je gruba procena; tacan graf je korak 6b iz Lean-a.")
        if iz.paznje:
            print("  Upozorenja za rucni pregled: %d (vidi [PAZNJA] gore)" % len(iz.paznje))
        if preskoceno:
            print("  Preskoceno: " + ", ".join(preskoceno) + " -> presuda je nepotpuna.")
    print("  Logovi: " + log_dir)
    print("=" * 70)
    sys.exit(1 if iz.greske else 0)

if __name__ == "__main__":
    main()