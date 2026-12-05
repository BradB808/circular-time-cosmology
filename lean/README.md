# Lean 4 formalization

Machine-checked mathematics for the paper [`../paper/circular_time.pdf`](../paper/circular_time.pdf).
Section 10 of the paper (Tables 3 and 4) maps each step of the paper to the Lean declaration that
checks it.

- Lean `v4.35.0` and Mathlib `v4.35.0`, pinned in `lean-toolchain`, `lakefile.toml` and
  `lake-manifest.json` (exact Mathlib commit), so a fresh checkout builds the same thing.
- No `sorry`, no `admit`, no added axioms. `AXIOM_AUDIT.txt` lists the axioms behind every one of the
  153 theorems: only `propext`, `Classical.choice` and `Quot.sound`, Lean's standard three.

## Check it

Install [elan](https://github.com/leanprover/elan) (the Lean toolchain manager), then:

```bash
cd lean
bash check.sh
```

`check.sh` downloads the prebuilt Mathlib cache (about 1 GB; 5 to 7 GB on disk), builds all eight
modules, checks that every theorem is listed in `Audit.lean`, regenerates the axiom audit and compares
it with the committed `AXIOM_AUDIT.txt`. It ends with

```
OK: 153 theorems build and depend only on propext, Classical.choice and Quot.sound.
```

The same steps by hand: `lake exe cache get`, `lake build`, `lake env lean Audit.lean`.
The `.lake/` folder that Lake creates is a cache and can be deleted at any time.

## Modules

| Module | Paper | What it checks |
|---|---|---|
| `CircularTime/Geometry.lean` | Sec. 2 | finite conformal period iff Λ > 0 (matter present, Λ ≥ 0); radiation regularizes the bang end; de Sitter future and reciprocal map; proper time to the loop diverges |
| `CircularTime/StateTheorem.lean` | Sec. 3, Theorem 1 | positivity of the image-sum state via Poisson summation, in physical frequency units; images timelike in double cones of time extent < T; uniform light-cone gap; summable image remainder; F-locality from Huygens (Huygens is a hypothesis) |
| `CircularTime/PointSplit.lean` | Sec. 3.3, App. A | point-split second derivatives of the Hadamard term give the per-image tensor; □(1/Q) = 0 off the light cone; independence of the curvature coupling |
| `CircularTime/VacuumStress.lean` | Sec. 3.3 | per-image tensor traceless; unified image sum; Gott–Li tensor and ⟨φ²⟩; thermal and Casimir benchmarks |
| `CircularTime/Seam.lean` | Sec. 4, App. A | deviation identity; exact LQC bounce; velocity law; super-inflation band; seam potential; aeon map from the reciprocal substitution; drifting tower; final algebraic step of α = 1; ₂F₁ primitive (coefficient identity, chain rule); series coefficients; C₄ sign |
| `CircularTime/Perturbations.lean` | Sec. 5 | de Sitter and radiation tensor modes; their data at the crossover; Frobenius exponents; √33 vs 3 |
| `CircularTime/Data.lean` | Sec. 6 | logic of the falsification; fading of inherited power; tensor corollary r = 0 |
| `CircularTime/Recurrence.lean` | Sec. 7, Theorem 2, Corollary 2 | recurrence without repetition: lap map P ↦ tP + N, its fixed point N/(1−t) and relaxation; every bounded endless (n ∈ ℤ) chain sits at the fixed point, a deterministic one carries no perturbations, t = 1 with N > 0 is excluded; circle of L aeons; lap variance, covariance and correlations in an inner-product space; rank-one quantum covariance fixed point (existence, uniqueness, endless chain); single-valued field on a one-aeon circle and variance N(1+Tᴸ)/((1−T²)(1−Tᴸ)) on a circle of L aeons; invariant state of the Gaussian loop channel exists, is unique and Gaussian for |λ| < 1, none for |λ| ≥ 1; Holevo–Werner forces det Y ≥ 1/4 and noise in every quadrature |

Physical inputs (Huygens' principle, measured data, effective LQC as a model, the Holevo–Werner condition, the Markov model of the crossover noise) appear as explicit
hypotheses of the theorems or as definitions taken from the paper, never as axioms. A Lean proof certifies that the conclusions follow
from those inputs; it does not certify the inputs.
