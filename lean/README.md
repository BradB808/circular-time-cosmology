# Lean 4 formalization — "Circular time"

Machine-checked mathematics for the paper `../circular_time.pdf` (Section 13 and its Tables 4–7 map
each result to the Lean declaration that checks it).

- Lean `v4.35.0`, Mathlib tag `v4.35.0` (pinned in `lean-toolchain` and `lakefile.toml`).
- No `sorry`, no `admit`, no added axioms. `AXIOM_AUDIT.txt` lists the axioms behind every one of the
  223 theorems: only `propext`, `Classical.choice`, `Quot.sound` (Lean's standard three).

## Modules

| Module | Paper | What it checks |
|---|---|---|
| `CircularTime/Geometry.lean` | Sec. 2 | finite conformal period iff Λ > 0 (matter present, Λ ≥ 0); radiation regularizes the bang end; de Sitter future and reciprocal map; proper time to the loop diverges |
| `CircularTime/StateTheorem.lean` | Sec. 3, Theorem 1 | positivity of the image-sum state via Poisson summation, in physical frequency units; images timelike in double cones of time extent < T; uniform light-cone gap; summable image remainder; F-locality from Huygens (Huygens is a hypothesis) |
| `CircularTime/PointSplit.lean` | Sec. 3.3, App. A | point-split second derivatives of the Hadamard term give the per-image tensor; □(1/Q) = 0 off the light cone; independence of the curvature coupling |
| `CircularTime/VacuumStress.lean` | Sec. 3.3 | per-image tensor traceless; unified image sum; Gott–Li tensor and ⟨φ²⟩; thermal and Casimir benchmarks |
| `CircularTime/Seam.lean` | Sec. 4, App. A | deviation identity; exact LQC bounce; velocity law; super-inflation band; seam potential; aeon map from the reciprocal substitution; drifting tower; the special case α = 1 (one radiation constant for the whole aeon); ₂F₁ primitive (coefficient identity, chain rule); series coefficients; C₄ sign |
| `CircularTime/Perturbations.lean` | Sec. 5 | de Sitter and radiation tensor modes; their data at the crossover; Frobenius exponents; √33 vs 3 |
| `CircularTime/Data.lean` | Sec. 6 | logic of the falsification; fading of inherited power; tensor corollary r = 0 |
| `CircularTime/Recurrence.lean` | Sec. 7, Theorem 2, Corollary 2 | recurrence without repetition: lap map P ↦ tP + N, its fixed point N/(1−t) and relaxation; every bounded endless (n ∈ ℤ) chain sits at the fixed point, a deterministic one carries no perturbations, t = 1 with N > 0 is excluded; circle of L aeons; lap variance, covariance and correlations in an inner-product space; rank-one quantum covariance fixed point (existence, uniqueness, endless chain); single-valued field on a one-aeon circle and variance N(1+Tᴸ)/((1−T²)(1−Tᴸ)) on a circle of L aeons; invariant state of the Gaussian loop channel exists, is unique and Gaussian for |λ| < 1, none for |λ| ≥ 1; Holevo–Werner forces det Y ≥ 1/4 and noise in every quadrature |
| `CircularTime/Dilation.lean` | Secs. 5–10 | the stretching law λ⁴ = m_Σ/m_b and its floors; Tod's continuation with the sign of each image (leftover dust has negative energy); only w = −1 gives a simple zero, and the crossover needs only H → H∞ > 0; slow decay never yields clean radiation; the variable that crosses (curvature on uniform conformal-radiation slices) and its frame invariance; the reciprocal hypothesis as a frame choice; dilated chains, with spectra bounded only on the scales k, λk, λ²k, … (deterministic inheritance is empty, every such endless chain is stationary, the stationary sum, the inheritance bound t ≤ λ^(1−n_s), the plateau of a blue source); entropy (thermal entropy per own cell recurs, a fixed bundle grows by λ³, tends to 0 toward the past and to infinity toward the future, the second-law floor S_Σ/S_b ≤ λ³); inflation after the bounce (reheating, total stretch, ∫H³dt over half the bounce and the corresponding trace-anomaly push, and the oddness of H that cancels it over the full bounce) |
| `CircularTime/InflationStart.lean` | Sec. 9 | what can start inflation after a radiation bounce: curvature locking Ḣ + 2H² = M²(F − 1)/2 in R + R²/(6M²); the exact M → 0 solution F = 1 + ρ/(3ρ_c) of the loop-quantum fluid in the Jordan frame, with its derivatives certified (pure radiation collapse, no bounce); the Einstein-frame turning point at ρ = 3ρ_c; the turning-point bound (F − 1)² ≤ 8ρ_c/(3M²); the published Jordan-frame source −(2κ/3)ρ(1 − cos b) ≤ 0 and hence F(t) ≤ F(t₀) (wrong direction); the trace attractor F ∝ a_J^(1−3w); the climb √(3/2)τ/(1 + τ/2) per Einstein e-fold (√(2/3) for dust) with kinetic share τ²/(2 + τ)² ≤ 1/9; a plasma pushing through its trace holds a field within a Hubble time only at \|φ\| ≤ √3 M_P, below where walls inflate (no topological start from a hot bang); at the onset of the plateau (m_T/H)⁴ = 30κN/((1 + κ/2)g* v⁴) < 60N/(g* v⁴), so a hot restart of a hilltop needs a small vacuum value; the bounce in its loop-quantum angle, ρ = ρ_c sin²θ and H = √(ρ_c/3) sin θ cos θ, gives H² = (ρ/3)(1 − ρ/ρ_c), turns θ' = −(√3/(2√ρ_c))(ρ + p) into ρ' = −3H(ρ + p), and bounces at θ = π/2 with H' = (ρ + p)/2 (the variables of the self-consistent particle production); the e-fold count strictly increasing in the starting value (A17 is a floor) |

Physical inputs (Huygens' principle, measured data, effective LQC as a model, the Holevo–Werner condition, the Markov model of the crossover noise) appear as explicit
hypotheses of the theorems or as definitions taken from the paper, never as axioms. A Lean proof certifies that the conclusions follow
from those inputs; it does not certify the inputs.

## Build

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh   # or install elan another way
lake exe cache get     # download prebuilt Mathlib (≈1 GB download, ≈7 GB on disk)
lake build             # builds the ten modules
lake env lean Audit.lean > AXIOM_AUDIT.txt   # regenerate the axiom audit
```

`.lake/` (the Mathlib checkout and build cache) is not part of the source and can be deleted;
`lake exe cache get` restores it.
