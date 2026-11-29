# cm-ramanujan-pi

Generation and analysis of **Ramanujan-type series for `1/π`** built from
complex-multiplication (CM) values of the Gauss hypergeometric function
`₂F₁(a, b; 1; z)`.

The construction evaluates `F = ₂F₁(a, b; 1; λ)` and `T = z·F'(z)` at a CM
singular value `z = λ(τ)`, cancels the imaginary part to fix the linear
coefficients `A : B`, and recognises the rational prefactor.  For class-number-one
discriminants the modular value `λ` is a quadratic algebraic number, and powers
`λⁿ` are replaced by an integer trace recurrence, giving a series written with
integers, fractions, a square root and a summation only.

This repository contains the core library, a self-contained script that
reproduces the `D = -7` results below, and Lean 4 proofs of some elementary
digit-counting and polynomial facts (see [Formal verification](#formal-verification-lean-4)).

## Layout

| Path | Description |
|------|-------------|
| `ramanujan_series.py` | Core library: exact hypergeometric coefficients, integer-clearing base, modular `λ` via Jacobi theta functions, `F_and_T`, series construction (`build_series`), PSLQ-based `A,B,K` recognition, the lambda-free trace rewrite, and a Ramanujan–Sato (`ₖFₖ₋₁`, `k ≥ 2`) search. Includes a CLI (`build` / `search` / `sato-search`). |
| `reproduce/cm_exact46.py` | The `D = -7` analysis: an interval-arithmetic proof, an analytic lower bound, and an explicit example (see below). |
| `tests/` | Unit tests for the core library. |
| `lean/` | Lean 4 / Mathlib project with formal proofs of digit-counting and polynomial facts (see [Formal verification](#formal-verification-lean-4)). |

## Install

```bash
python -m pip install -r requirements.txt   # mpmath (gmpy2 optional, for speed)
```

## Reproduce

```bash
python reproduce/cm_exact46.py         # Theorem 1, Theorem 2, Proposition 3 (uses multiprocessing)
pytest                                  # core library tests
```

`reproduce/cm_exact46.py` reproduces, for the family
`1/π = (K/2) Σ (A n + B) cₙ Tₙ / 16ⁿ` with `cₙ = (a)ₙ(b)ₙ/(n!)²`,
`Tₙ = Tₙ₋₁ − 16 Tₙ₋₂` at `D = -7` (`λ = (1 + i√63)/32`):

- **Theorem 1** — interval arithmetic proves `-Im F / Im T ∈ (-47/46, -1)` for all
  `a ∈ [0, 1]` with `a + b = 1` (i.e. `u = a(1-a) ∈ [0, 1/4]`, the range the script
  encloses); that interval contains no reduced fraction with numerator or denominator ±46, so
  `|A|, |B| ≠ 46`.  Outside this range the statement fails: `a = 733/281`,
  `b = -452/281` gives `A = -47`, `B = 46`.
- **Theorem 2** — `prefactor_den ≥ π·|Σ| ≥ 98 > 46`, so when `a + b = 1`, `0 < a < 1`, the value
  46 can occur in at most one written constant (the prefactor numerator).
- **Proposition 3** — for `a + b ≠ 1` the ratio's range widens to contain
  fractions with numerator or denominator ±46, and an explicit formula carries **two**
  constants equal to 46 (`a = 2043699/2340307`, `b = 2438337/6130301`: `A = -46` and
  prefactor `46/13195`, residual `≈ 2.3·10⁻¹⁶`).

Note: the `D = -7` trace-recurrence formulas are high-precision *approximations*
(`A/B` is the best rational approximant of an irrational ratio); the
Ramanujan–Sato forms (for example Ramanujan's 9801 series) are *exact* identities.

## Formal verification (Lean 4)

`lean/` is a Lake project (Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, pinned in
`lean/lean-toolchain` and `lean/lake-manifest.json`).  It checks elementary facts about
how such formulas are *written down*, not the formulas' values.  Here the "46-density"
of a presentation is the fraction of the decimal digits of its written integer constants
that are covered by occurrences of the string `46`; `cov n` / `len n` are the covered
digits / all digits of `n`.

| File | Main results |
|------|--------------|
| `CmRamanujanPi/Density46.lean` | Base identity `1/π = (√2/4) Σ (6n+1) C(2n,n)³ / (−512)ⁿ` scaled by an integer `t` (growing constants `6t`, `t`, `Mt`). `ceiling_two_thirds`: for **all** `t` and `M`, `3·cov ≤ 2·len + len M + 6`, i.e. density `≤ 2/3 + O(1/len t)`. `sharp`: an explicit family attains `2/3` in the limit. `instance_60_of_95`: the scale `t = T 5` gives a presentation with 60 of its 95 digits covered; `rationalise`: `√450/(60t) = √2/(4t)`. `lambda_orbit_D7`: factorisation over `ℤ` of `256(1−x+x²)³ + 3375x²(1−x)²`. |
| `CmRamanujanPi/DensityFourFifths.lean` | Base identity `1/π = (2√2/9) Σ (10n+1) (4n)! / ((n!)⁴ 12⁴ⁿ)` with prefactor `2√39762/(1269t)`. `ceiling_four_fifths`: for all `t > 0`, `5·cov ≤ 4·len + 40` over `10t`, `t`, `1269t`. `instance80`: a 154-digit `t` for which the whole written formula has density 364/475 (76.6 %); `rationalise141`. The certificate (an integer potential on 5076 transducer states) is packed into one natural number and checked with `decide +kernel`. |
| `CmRamanujanPi/TenDigitCap.lean` | A presentation of the same base identity in which every constant has at most 10 digits and the density is 16/30 (53.33 %), and its value preservation. |
| `CmRamanujanPi/Value46Structural.lean` | For **every** integer `j`: if `ax² + bx + c` (`a ≠ 0`) divides `P_j(x) = 256(1−x+x²)³ − j x²(1−x)²` in `ℤ[x]`, then `a ∣ 256` and `c ∣ 256`, so `a, c, ac ≠ ±46`; if the factor is primitive and `b² < 4ac`, then `b ≠ ±46`.  With `gcd(A,B) = gcd(p,q) = 1`, at most two of `A, B, p, q` equal `±46`.  The `D = -7` factor `16x² − x + 1` is checked as an instance. |

Every file builds with no `sorry`; the `#print axioms` commands at the end of each file show
that the theorems listed there use only `propext`, `Classical.choice` and `Quot.sound`.
`native_decide` is not used.

**Not verified.**  None of the `1/π` identities themselves is formalised — neither the
classical base identities above nor the `D = -7` series of this repository (Clausen's
formula, CM values of `₂F₁` and modular equations are not available in Mathlib).  Theorems 1
and 2 and Proposition 3 above (interval arithmetic and numerics) are not formalised either,
and the correspondence between the trace-recurrence constants and the coefficients of a
factor of `P_j` is used informally.  Results that depend on transcendence theory
(Huber–Wüstholz) are out of scope.

**Build.**

```bash
cd lean
lake exe cache get   # downloads prebuilt Mathlib (about 7 GB in lean/.lake)
lake build
```

With the Mathlib cache in place, `lake build` took about 1.5 minutes on two CPU cores
(`DensityFourFifths.lean`, the slowest file, about 16 s on its own).  Each `lean` process
peaked at 4.5–5.2 GB resident memory, most of it the memory-mapped Mathlib import; with
files compiled in parallel the observed total was about 10 GB.

## License

BSD-3-Clause. Copyright (c) 2026, Kagami Aso. See [LICENSE](LICENSE).
