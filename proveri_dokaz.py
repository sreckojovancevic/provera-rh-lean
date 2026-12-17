#!/usr/bin/env python3
"""
proveri_dokaz.py - nezavisna provera Lean 4 dokaza Rimanove hipoteze.

Skripta NE ocenjuje matematiku. Ona proverava da li je Lean "prevaren":
  1. pretraga izvornog koda za poznate trikove (komentari se ignorisu)
  2. da li je glavna teorema bas Mathlib-ova `RiemannHypothesis` (i da Mathlib nije menjan)
  3. lake build
  4. #print axioms (dozvoljeno samo propext, Classical.choice, Quot.sound)
  5. leanchecker --fresh (kernel ponovo proverava sve, ukljucujuci Mathlib)

Upotreba (iz foldera projekta, npr. E:\\ALA\\grh-lean\\grh-compact):
    python proveri_dokaz.py                     # sve provere
    python proveri_dokaz.py --brzo              # samo 1, 2 i 4 (bez build-a i leanchecker-a)
    python proveri_dokaz.py --bez-build --bez-leanchecker
    python proveri_dokaz.py --projekat E:\\ALA\\grh-lean\\grh-compact -j 2
"""
import argparse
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


def lean_bez_komentara(tekst):
    """Uklanja -- i /- -/ (ugnezdene) komentare i sadrzaj stringova, cuva redove."""
    out = []
    i, n = 0, len(tekst)
    dubina = 0
    while i < n:
        c = tekst[i]
        if dubina > 0:
            if tekst.startswith("/-", i):
                dubina += 1; i += 2; continue
            if tekst.startswith("-/", i):
                dubina -= 1; i += 2; continue
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if tekst.startswith("/-", i):
            dubina = 1; i += 2; out.append("  "); continue
        if tekst.startswith("--", i):
            j = tekst.find("\n", i)
            if j == -1:
                break
            out.append(" " * (j - i)); i = j; continue
        if c == '"':
            out.append('"'); i += 1
            while i < n and tekst[i] != '"':
                if tekst[i] == "\\":
                    i += 1
                out.append("\n" if i < n and tekst[i] == "\n" else " "); i += 1
            out.append('"'); i += 1; continue
        if c == "'" and i + 2 < n and tekst[i + 2] == "'":  # char literal 'x'
            out.append("   "); i += 3; continue
        out.append(c); i += 1
    return "".join(out)


class Izvestaj:
    def __init__(self):
        self.greske, self.paznje, self.ok = [], [], []

    def greska(self, s): self.greske.append(s); print("  [PALO]  " + s)
    def paznja(self, s): self.paznje.append(s); print("  [PAZNJA] " + s)
    def dobro(self, s): self.ok.append(s); print("  [OK]    " + s)


def pokreni(cmd, cwd, log=None, timeout=None):
    print("  > " + " ".join(cmd), flush=True)
    t0 = time.time()
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       timeout=timeout, encoding="utf-8", errors="replace")
    if log:
        with open(log, "w", encoding="utf-8") as f:
            f.write(p.stdout)
    print("    trajalo %.1f min, izlazni kod %d" % ((time.time() - t0) / 60, p.returncode), flush=True)
    return p.returncode, p.stdout


def lean_fajlovi(projekat):
    for koren, dirs, fajlovi in os.walk(projekat):
        dirs[:] = [d for d in dirs if d not in (".lake", ".git", "lake-packages")]
        for f in fajlovi:
            if f.endswith(".lean"):
                yield os.path.join(koren, f)


def korak1_trikovi(projekat, iz):
    print("\n[1] Pretraga izvornog koda za trikove")
    broj, nalazi = 0, {}
    for p in lean_fajlovi(projekat):
        rel = os.path.relpath(p, projekat)
        # Challenge.lean namerno sadrzi sorry (sablon za comparator), i nista ga ne uvozi
        if os.path.basename(p) == "Challenge.lean":
            continue
        broj += 1
        with open(p, encoding="utf-8", errors="replace") as f:
            kod = lean_bez_komentara(f.read())
        for br, linija in enumerate(kod.splitlines(), 1):
            for rx, ozb, opis in TRIKOVI:
                if re.search(rx, linija):
                    nalazi.setdefault((ozb, opis), []).append("%s:%d: %s" % (rel, br, linija.strip()[:120]))
    print("  pregledano %d fajlova" % broj)
    for (ozb, opis), mesta in sorted(nalazi.items()):
        primeri = "\n            ".join(mesta[:5]) + ("\n            ... i jos %d" % (len(mesta) - 5) if len(mesta) > 5 else "")
        (iz.greska if ozb == "GRESKA" else iz.paznja)("%s (%d mesta)\n            %s" % (opis, len(mesta), primeri))
    if not any(o == "GRESKA" for o, _ in nalazi):
        iz.dobro("nema sorry/axiom/native_decide/unsafe/implemented_by/debug/metaprograma u kodu")
    # podesavanja u lakefile-u
    for ime in ("lakefile.toml", "lakefile.lean"):
        lf = os.path.join(projekat, ime)
        if os.path.exists(lf):
            s = open(lf, encoding="utf-8").read()
            if re.search(r"debug|skipKernel|trust", s, re.I):
                iz.greska("%s sadrzi sumnjivu opciju (debug/skipKernel/trust)" % ime)
            else:
                iz.dobro("%s nema opcija koje gase kernel" % ime)


def korak2_iskaz(projekat, iz, teoreme, solution_module):
    print("\n[2] Iskaz teoreme, toolchain i Mathlib")
    # toolchain
    tc = open(os.path.join(projekat, "lean-toolchain"), encoding="utf-8").read().strip()
    if re.fullmatch(r"leanprover/lean4:v4\.\d+\.\d+", tc):
        iz.dobro("zvanicni toolchain: " + tc)
    else:
        iz.greska("toolchain nije zvanicno izdanje: " + tc)
    # nijedan fajl projekta ne sme da definise RiemannHypothesis ili riemannZeta
    for p in lean_fajlovi(projekat):
        kod = lean_bez_komentara(open(p, encoding="utf-8", errors="replace").read())
        if re.search(r"\b(def|abbrev|theorem|lemma|structure|class|opaque|axiom|instance)\s+(\S*\.)?(RiemannHypothesis|riemannZeta)\b", kod):
            iz.greska("projekat sam definise RiemannHypothesis/riemannZeta: " + os.path.relpath(p, projekat))
    # Main: iskaz
    main = os.path.join(projekat, "src", solution_module.replace(".", os.sep) + ".lean")
    if not os.path.exists(main):
        main = os.path.join(projekat, solution_module.replace(".", os.sep) + ".lean")
    if os.path.exists(main):
        kod = lean_bez_komentara(open(main, encoding="utf-8").read())
        if re.search(r"\btheorem\s+riemannHypothesis\s*:\s*RiemannHypothesis\s*:=", kod):
            iz.dobro("Main: theorem riemannHypothesis : RiemannHypothesis (bez pretpostavki)")
        else:
            iz.greska("u Main nije nadjeno `theorem riemannHypothesis : RiemannHypothesis`")
        if re.search(r"^\s*open\b|^\s*namespace\b", kod, re.M):
            iz.paznja("Main koristi open/namespace; ime RiemannHypothesis se proverava i preko Lean-a u koraku 4")
    else:
        iz.greska("nije nadjen fajl %s" % main)
    # Mathlib: zvanicni repo, tacan commit, nemenjan
    man = json.load(open(os.path.join(projekat, "lake-manifest.json"), encoding="utf-8"))
    for pk in man.get("packages", []):
        url = pk.get("url", "")
        if not url.startswith(("https://github.com/leanprover-community/", "https://github.com/leanprover/")):
            iz.greska("zavisnost iz nezvanicnog izvora: %s %s" % (pk.get("name"), url))
    ml = next((p for p in man.get("packages", []) if p.get("name") == "mathlib"), None)
    if ml and ml.get("url", "").rstrip("/").removesuffix(".git") == MATHLIB_URL:
        iz.dobro("Mathlib iz zvanicnog repoa, commit %s" % ml["rev"][:10])
    else:
        iz.greska("Mathlib nije iz zvanicnog repoa")
    mdir = os.path.join(projekat, ".lake", "packages", "mathlib")
    if os.path.isdir(mdir) and shutil.which("git"):
        _, head = pokreni(["git", "rev-parse", "HEAD"], mdir)
        if ml and head.strip() == ml["rev"]:
            iz.dobro("preuzeti Mathlib je na tacnom commit-u")
        else:
            iz.greska("preuzeti Mathlib NIJE na commit-u iz manifesta (%s)" % head.strip()[:10])
        _, st = pokreni(["git", "status", "--porcelain", "--untracked-files=no"], mdir)
        if st.strip():
            iz.greska("preuzeti Mathlib je MENJAN:\n            " + st.strip()[:500])
        else:
            iz.dobro("preuzeti Mathlib nije menjan (git status cist)")
        rz = os.path.join(mdir, "Mathlib", "NumberTheory", "LSeries", "RiemannZeta.lean")
        if os.path.exists(rz) and OCEKIVANA_DEF_RH in open(rz, encoding="utf-8").read():
            iz.dobro("Mathlib-ova definicija RiemannHypothesis je ocekivana:\n            "
                     + OCEKIVANA_DEF_RH.replace("\n", "\n            "))
        else:
            iz.paznja("definicija RiemannHypothesis u Mathlib-u se razlikuje od ocekivane, pogledaj korak 4")
    else:
        iz.paznja("Mathlib jos nije preuzet (.lake/packages/mathlib); pokreni `lake exe cache get`")


def korak3_build(projekat, iz, jobs, log_dir):
    print("\n[3] lake build (moze trajati satima)")
    cmd = ["lake", "build"] + (["-j", str(jobs)] if jobs else [])
    kod, out = pokreni(cmd, projekat, os.path.join(log_dir, "build.log"))
    if kod == 0 and "error:" not in out:
        iz.dobro("build uspesan (%s)" % (re.findall(r"Build completed successfully.*", out) or ["ok"])[-1].strip())
    else:
        greske = [l for l in out.splitlines() if "error" in l.lower()][:10]
        iz.greska("build NIJE uspeo:\n            " + "\n            ".join(greske))
    if re.search(r"declaration uses 'sorry'", out):
        iz.greska("build prijavljuje 'declaration uses sorry'")


def korak4_aksiomi(projekat, iz, teoreme, solution_module, log_dir):
    print("\n[4] #print axioms i provera tipa kroz Lean")
    sadrzaj = "import %s\n\n" % solution_module
    for t in teoreme:
        sadrzaj += "#print axioms %s\n" % t
    sadrzaj += ("\n#print RiemannHypothesis\n"
                "example : _root_.RiemannHypothesis := _root_.riemannHypothesis\n"
                "#check (_root_.riemannHypothesis : _root_.RiemannHypothesis)\n")
    fd, tmp = tempfile.mkstemp(suffix=".lean", prefix="provera_")
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(sadrzaj)
    try:
        kod, out = pokreni(["lake", "env", "lean", tmp], projekat, os.path.join(log_dir, "axioms.log"))
    finally:
        os.remove(tmp)
    if kod != 0:
        iz.greska("Lean nije mogao da ucita %s (da li je build gotov?):\n            %s"
                  % (solution_module, "\n            ".join(out.splitlines()[:10])))
        return
    for t in teoreme:
        m = re.search(r"'%s' depends on axioms: \[([^\]]*)\]" % re.escape(t), out)
        if m:
            ax = {a.strip() for a in m.group(1).split(",") if a.strip()}
            visak = ax - DOZVOLJENI_AKSIOMI
            if visak:
                iz.greska("%s koristi NEDOZVOLJENE aksiome: %s" % (t, ", ".join(sorted(visak))))
            else:
                iz.dobro("%s: [%s]" % (t, ", ".join(sorted(ax))))
        elif re.search(r"'%s' does not depend on any axioms" % re.escape(t), out):
            iz.dobro("%s: bez aksioma" % t)
        else:
            iz.greska("nema ispisa aksioma za %s" % t)
    out = out.replace("\r", "")
    rh = re.search(r"def RiemannHypothesis : Prop :=\n?(.*?)\n(?=\S+ :|\Z)", out, re.S)
    if rh:
        telo = " ".join(rh.group(1).split())
        print("  Lean kaze da je RiemannHypothesis:\n    " + telo)
        delovi = ["riemannZeta s = 0", "s = -2 * (", "s ≠ 1", "s.re = 1 / 2"]
        if telo.startswith("∀ (s : ℂ)") and all(d in telo for d in delovi):
            iz.dobro("riemannHypothesis ima tip _root_.RiemannHypothesis (Mathlib), Lean potvrdio")
        else:
            iz.greska("definicija RiemannHypothesis izgleda neocekivano")
    else:
        iz.paznja("nije uhvacen ispis #print RiemannHypothesis, vidi axioms.log")


def korak5_leanchecker(projekat, iz, solution_module, log_dir):
    print("\n[5] leanchecker --fresh (kernel ponovo proverava sve; ~1-2 h)")
    kod, out = pokreni(["lake", "env", "leanchecker", "--fresh", solution_module], projekat,
                       os.path.join(log_dir, "leanchecker.log"))
    if kod == 0:
        iz.dobro("leanchecker --fresh %s: kernel prihvatio sve deklaracije" % solution_module)
    else:
        iz.greska("leanchecker NIJE prosao (kod %d):\n            %s"
                  % (kod, "\n            ".join(out.strip().splitlines()[-10:])))


def main():
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    ap = argparse.ArgumentParser(description="Provera Lean dokaza Rimanove hipoteze")
    ap.add_argument("--projekat", default=".", help="folder sa lean-toolchain (podrazumevano: trenutni)")
    ap.add_argument("--bez-build", action="store_true", help="preskoci lake build")
    ap.add_argument("--bez-aksioma", action="store_true", help="preskoci #print axioms")
    ap.add_argument("--bez-leanchecker", action="store_true", help="preskoci leanchecker --fresh")
    ap.add_argument("--brzo", action="store_true", help="isto sto i --bez-build --bez-leanchecker")
    ap.add_argument("-j", type=int, default=0, help="broj paralelnih Lean procesa za build (npr. 2)")
    a = ap.parse_args()
    if a.brzo:
        a.bez_build = a.bez_leanchecker = True
    projekat = os.path.abspath(a.projekat)
    if not os.path.exists(os.path.join(projekat, "lean-toolchain")):
        sys.exit("Nema lean-toolchain u %s. Pokreni iz foldera projekta ili zadaj --projekat." % projekat)
    if not (a.bez_build and a.bez_aksioma and a.bez_leanchecker) and not shutil.which("lake"):
        sys.exit("Nije nadjen `lake`. Instaliraj elan ili koristi --brzo --bez-aksioma.")

    teoreme, solution_module = ["riemannHypothesis"], "Main"
    cj = os.path.join(projekat, "comparator.json")
    if os.path.exists(cj):
        c = json.load(open(cj, encoding="utf-8"))
        teoreme = c.get("theorem_names", teoreme)
        solution_module = c.get("solution_module", solution_module)
    log_dir = os.path.join(projekat, "provera-logovi")
    os.makedirs(log_dir, exist_ok=True)

    print("Provera Lean dokaza u: " + projekat)
    print("Teoreme: " + ", ".join(teoreme))
    iz = Izvestaj()
    preskoceno = [n for n, s in (("build", a.bez_build), ("aksiomi", a.bez_aksioma),
                                 ("leanchecker", a.bez_leanchecker)) if s]
    korak1_trikovi(projekat, iz)
    korak2_iskaz(projekat, iz, teoreme, solution_module)
    if not a.bez_build:
        korak3_build(projekat, iz, a.j, log_dir)
    if not a.bez_aksioma:
        korak4_aksiomi(projekat, iz, teoreme, solution_module, log_dir)
    if not a.bez_leanchecker:
        korak5_leanchecker(projekat, iz, solution_module, log_dir)

    print("\n" + "=" * 70)
    if iz.greske:
        print("PRESUDA: PALO (%d problema)" % len(iz.greske))
        for g in iz.greske:
            print("  - " + g.splitlines()[0])
    else:
        if preskoceno:
            print("PRESUDA: PROSLO ZA URADJENE KORAKE (nepotpuno)")
            print("  Kod je cist, ali bez build-a, aksioma i leanchecker-a ovo NIJE potvrda dokaza.")
        else:
            print("PRESUDA: PROSLO")
            print("  Lean kernel prihvata dokaz Mathlib-ove RiemannHypothesis samo uz standardne aksiome,")
            print("  i nije nadjen nijedan poznati nacin da se Lean prevari.")
    if iz.paznje:
        print("  Upozorenja za rucni pregled: %d (vidi [PAZNJA] gore)" % len(iz.paznje))
    if preskoceno:
        print("  Preskoceno: " + ", ".join(preskoceno) + " -> presuda je nepotpuna.")
    print("  Napomena: ovo potvrdjuje FORMALNU ispravnost. Ne kaze da li matematicari razumeju argument.")
    print("  Logovi: " + log_dir)
    print("=" * 70)
    sys.exit(1 if iz.greske else 0)


if __name__ == "__main__":
    main()
