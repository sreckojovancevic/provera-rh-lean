# Nezavisna provera Lean dokaza Rimanove hipoteze (grh-compact)

Ovaj repozitorijum sadrži skripte i ključne logove moje nezavisne provere formalnog
Lean 4 dokaza Rimanove hipoteze i GRH za Dirihleove L-funkcije
(Levent Alpöge + Claude, novembar 2026).

- Provereni projekat: [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean), podfolder `grh-compact`
- Commit: `72fead102f663d5c7a407964a13dc0cf9d977207` (25. nov 2026)
- Lean toolchain: `leanprover/lean4:v4.35.0`
- Mašina: Windows PC, 32 GB RAM, + WSL2 (Ubuntu) za nezavisni kernel

## Šta je tačno provereno

Cilj nije bio da se proceni matematička ideja, već da se odgovori na pitanje:
**da li Lean zaista prihvata dokaz tačno onih tvrdnji koje autori navode, bez
dodatnih aksioma i bez „varanja" Lean-a?**

Proverenih 5 teorema (iz `Challenge.lean` / `src/Main.lean`):

| Teorema | Iskaz |
|---|---|
| `riemannHypothesis` | `RiemannHypothesis` (definicija iz Mathlib-a) |
| `riemannZeta_eq_zero_re` | `RiemannZetaZerosOnLine` |
| `LFunction_ne_zero_of_half_lt_re` | `DirichletLNonvanishingRightOfHalf` |
| `LFunction_eq_zero_re` | `DirichletLZerosOnLine` |
| `LFunction_eq_zero_re_of_isPrimitive` | `PrimitiveDirichletLZerosOnLine` |

## Rezultati

### 1. `proveri_dokaz.py`, pun prolaz (16. 12. 2026): PROŠLO
- `lake build`: uspešno (9843 posla, `-j 2` zbog RAM-a)
- `#print axioms` za svih 5 teorema: samo `propext`, `Classical.choice`, `Quot.sound`
  (standardne aksiome koje koristi ceo Mathlib); nema `sorryAx`, nema novih aksioma
- `leanchecker --fresh Main`: prošao (ponovna provera Main i svih zavisnosti od nule, ~1 h 20 min)
- Log: [`logovi/windows/results.log`](logovi/windows/results.log)

### 2. `proveri_dokaz_v7_ispravljeno.py`, pun prolaz (17. 12. 2026): PROŠLO
- `leanchecker` ponovo prošao (57 min)
- Graf zavisnosti izvučen iz samog Lean okruženja (ne tekstualnom pretragom):
  - lokalnih deklaracija (bez generisanih pomoćnih): **11297**
  - u tranzitivnom zatvorenju dokaznog terma ciljnih teorema: **11156**
  - u zatvorenju *iskaza* ciljnih teorema: **4** (iskazi zavise od skoro ničega lokalnog)
  - nekorišćenih (van obe grane): **140**, spisak u
    [`nekoriscene_deklaracije.txt`](logovi/graf-zavisnosti/nekoriscene_deklaracije.txt)
- Logovi: [`logovi/graf-zavisnosti/`](logovi/graf-zavisnosti/)

### 3. Nezavisni kernel: nanoda (Rust), 17. 12. 2026: PROŠLO
Da rezultat ne bi zavisio samo od Lean-ovog C++ kernela, okruženje je izvezeno
pomoću `lean4export` i provereno potpuno nezavisnim type-checker-om
[`nanoda_lib`](https://github.com/ammkrn/nanoda_lib).
- `lean4export` tag `v4.35.0`; izvezene samo zavisnosti 5 teorema; export 4.9 GB,
  sha256 `e4e38359ab72d85b9ac058c768ca98c20b0538c9c99e23998e8748fa64b8297a`
- nanoda commit `7aa17cf`
- **Checked 209639 declarations with no errors**
- tipovi svih 5 teorema su tačno očekivani iskazi
- dozvoljene aksiome: samo `propext`, `Quot.sound`, `Classical.choice` (nepoznata aksioma = greška)
- ~8 min, 7.8 GB RAM
- Skripta: [`wsl/nezavisni_kernel.sh`](wsl/nezavisni_kernel.sh), logovi: [`logovi/wsl/`](logovi/wsl/)

### 4. Ručni pregled iskaza
Pregledan `src/Statements.lean`: definicije iskaza odgovaraju onome što autori tvrde.
`RiemannHypothesis` je Mathlib-ova definicija; Dirihleova GRH obuhvata i neprimitivne
karaktere; iskazi su definisani samo na tom mestu i isti se koriste u `Challenge.lean`
i `Main.lean`. Pregled izvornog koda nije našao `sorry`, `axiom`, `native_decide`,
`unsafe`, `implemented_by` niti trikove sa elaboracijom.

## Šta ova provera NE tvrdi

- Ovo je **isključivo formalna provera**: Lean (i nezavisno nanoda) prihvataju dokaz
  navedenih iskaza uz samo standardne aksiome.
- Iskazi se oslanjaju na **definicije iz Mathlib-a** (`riemannZeta`,
  `DirichletCharacter.LFunction`, ...). Ako bi neka Mathlib definicija bila pogrešna,
  ova provera to ne bi otkrila.
- Ovo **nije** sud o matematičkom razumevanju, originalnosti ili čitljivosti dokaza,
  niti recenzija argumenta.
- Puna verzija projekta (`grh`, ~175k fajlova) i alat `lake comparator` nisu pokretani
  ovde (traže ~64–100 GB RAM).
- Ljudska (matematička) provera argumenta red po red, prema mojim saznanjima,
  nije završena do decembra 2026. Nezavisni matematičari ocenjuju da je dokaz
  gotovo sigurno tačan ([Scientific American](https://www.scientificamerican.com/article/the-ai-riemann-hypothesis-proof-is-almost-certainly-true-independent-mathematicians-attest/)).
  Kritike da kod prolazi proveru, ali je namerno teško čitljiv, odnose se na
  novije Alpögeove dokaze (abc), a ne na ovaj RH dokaz
  ([OfficeChai](https://officechai.com/ai/anti-scientific-behaviour-levent-alpoges-newer-math-proofs-compile-but-are-obfuscated-say-mathematicians/)).

## Kako ponoviti

Windows (PowerShell, iz foldera `grh-compact` sa `elan`-om u PATH-u):
```powershell
python proveri_dokaz.py --projekat <putanja>\grh-lean\grh-compact -j 2
python proveri_dokaz_v7_ispravljeno.py --projekat <putanja>\grh-lean\grh-compact -j 2
```

WSL (prilagoditi `SRC` i `OUT` na vrhu skripte; `wsl/wslconfig.txt` ide u
`%USERPROFILE%\.wslconfig`):
```bash
bash wsl/nezavisni_kernel.sh          # svi koraci: alati, projekat, export, nanoda
```

`check/` sadrži manju PowerShell skriptu i `Check.lean` iz prvog ručnog prolaza.

Napomena: `logovi/windows/results.log` je zapisan iz PowerShell-a pa su neki
Unicode znakovi (∀, ℂ, ⚠) pokvareni u ispisu; sadržaj je inače netaknut.
Veliki fajlovi (TSV/CSV/JSON grafova od 50–120 MB, export od 4.9 GB) nisu uključeni.

## Licenca

MIT, vidi [`LICENSE`](LICENSE). Provereni projekat `grh-lean` ima sopstvenu licencu.
