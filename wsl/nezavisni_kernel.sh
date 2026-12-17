#!/usr/bin/env bash
# Nezavisna provera GRH dokaza: lean4export -> nanoda (Rust kernel, ne Lean-ov C++ kernel)
# Pokretanje u WSL:  bash /mnt/e/ALA/wsl/nezavisni_kernel.sh [korak]
# Koraci: alati | projekat | export | nanoda | sve (podrazumevano)
set -euo pipefail
LEAN_VER=v4.35.0
SRC=/mnt/e/ALA/grh-lean/grh-compact
W="$HOME/nk"
OUT=/mnt/e/ALA/wsl
THMS=(riemannHypothesis riemannZeta_eq_zero_re LFunction_ne_zero_of_half_lt_re LFunction_eq_zero_re LFunction_eq_zero_re_of_isPrimitive)
KORAK="${1:-sve}"
mkdir -p "$W"
ulimit -s unlimited || true
log(){ echo "[$(date +%H:%M:%S)] $*" | tee -a "$OUT/nk.log"; }

alati(){
  log "Instaliram sistemske pakete, elan, rust"
  sudo apt-get update -y && sudo apt-get install -y git curl build-essential rsync pkg-config time
  command -v elan  >/dev/null || curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  command -v cargo >/dev/null || curl -sSf https://sh.rustup.rs | sh -s -- -y
}
env_load(){ source "$HOME/.elan/env" 2>/dev/null || true; source "$HOME/.cargo/env" 2>/dev/null || true; }

projekat(){
  env_load
  log "Kopiram projekat u WSL (bez .lake) i gradim (Mathlib iz kesa)"
  rsync -a --delete --exclude .lake "$SRC/" "$W/grh-compact/"
  cd "$W/grh-compact"
  cat lean-toolchain
  lake exe cache get
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" lake build Main 2>&1 | tail -20
}

export_(){
  env_load
  log "Gradim lean4export za $LEAN_VER"
  [ -d "$W/lean4export" ] || git clone https://github.com/leanprover/lean4export "$W/lean4export"
  cd "$W/lean4export"
  if git rev-parse -q --verify "refs/tags/$LEAN_VER" >/dev/null; then git checkout -q "$LEAN_VER"; log "lean4export tag $LEAN_VER";
  else log "UPOZORENJE: nema taga $LEAN_VER, koristim $(git rev-parse --short HEAD) uz toolchain $LEAN_VER"; git tag | tail -5;
       echo "leanprover/lean4:$LEAN_VER" > lean-toolchain; fi
  lake build
  log "Izvozim okruzenje (samo zavisnosti 5 teorema) u $W/main.export"
  cd "$W/grh-compact"
  /usr/bin/time -v lake env "$W/lean4export/.lake/build/bin/lean4export" Main -- "${THMS[@]}" > "$W/main.export" 2> "$OUT/export_time.log"
  ls -lh "$W/main.export" | tee -a "$OUT/nk.log"
  sha256sum "$W/main.export" | tee -a "$OUT/nk.log"
}

nanoda(){
  env_load
  log "Gradim nanoda_lib"
  [ -d "$W/nanoda_lib" ] || git clone https://github.com/ammkrn/nanoda_lib "$W/nanoda_lib"
  cd "$W/nanoda_lib"; git log -1 --format='nanoda commit %h %cd' | tee -a "$OUT/nk.log"
  cargo build --release
  cat > "$W/nanoda.json" <<JSON
{
  "export_file_path": "$W/main.export",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "num_threads": 4,
  "pp_declars": [$(printf '"%s",' "${THMS[@]}" | sed 's/,$//')],
  "unknown_pp_declar_hard_error": true,
  "pp_to_stdout": true,
  "print_axioms": true
}
JSON
  BIN=""
  for b in target/release/nanoda_bin target/release/nanoda; do [ -x "$b" ] && { BIN="$b"; break; }; done
  [ -n "$BIN" ] || BIN=$(find target/release -maxdepth 1 -type f -executable -name 'nanoda*' | head -1)
  [ -n "$BIN" ] || { log "Nisam nasao nanoda binarni fajl:"; ls target/release | tee -a "$OUT/nk.log"; exit 1; }
  log "Pokrecem $BIN (ovo traje)"
  if /usr/bin/time -v "$BIN" "$W/nanoda.json" 2>&1 | tee "$OUT/rezultat_nanoda.log"; then
    log "nanoda ZAVRSIO bez greske. Vidi $OUT/rezultat_nanoda.log"
  else
    log "nanoda GRESKA. Format konfiguracije iz README:"; grep -n -B2 -A20 'permitted_axioms' README.md | head -60 | tee -a "$OUT/nk.log"
  fi
}

case "$KORAK" in
  alati) alati;; projekat) projekat;; export) export_;; nanoda) nanoda;;
  sve) alati; projekat; export_; nanoda;;
  *) echo "nepoznat korak: $KORAK"; exit 1;;
esac
