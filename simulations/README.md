# Simulations

Every computed number in the paper is produced by one of the scripts below. Each script writes its
numbers to `results/<name>.json` and its figure to `figures/<name>.png`; the committed copies are
the ones quoted in the paper.

## Run them all and compare

```bash
pip install -r requirements.txt          # Python 3.15; versions used for the stored results
python reproduce.py                      # all 21 scripts, about 16 minutes
python reproduce.py --quick              # skips the three slowest, about 3 minutes
python reproduce.py --only seam_crossing statistical_loop
```

`reproduce.py` runs each script in a fresh temporary folder, never touching the committed files, and
compares every number it writes with the stored JSON. Physical quantities must agree to 10⁻⁶ in
relative terms, however small they are; for the scripts built on long numerical integrations
(`seam_crossing.py`, `seam_perturbation_numbers.py`, `fade_transfer.py`, `aeon_budget.py`,
`inflation_after_bounce.py`) the tolerance is 10⁻⁴, because their last digits depend on the
machine's floating-point library (Linux and macOS differ at about 10⁻⁵). `inflation_start.py` is
compared to 10⁻³: its hot-start scan integrates eternal starts with millions of e-folds, whose
totals move by about 10⁻⁴ when the library's rounding changes. A run whose integrator stopped at a
singularity is compared by that fact alone, not by the numbers it recorded on the way there.
Measures of numerical error, and quantities stored as exactly zero, may differ by up to 10⁻⁶ in
absolute terms, because rounding differs between machines. Table labels that are computed numbers
are matched to 10 significant digits. Scripts that write no JSON are checked
by their exit status and their PASS markers.

To run a single script by hand: `cd simulations && python <name>.py`.

## The scripts

| Script | Paper | What it computes | Output | Time |
|---|---|---|---|---|
| `lqc_core.py` | (shared) | Effective loop-quantum Friedmann system and a fourth-order symplectic (Yoshida) integrator, used by the toy-model scripts | (module) | < 1 s |
| `validate_single_cycle.py` | Sec. 2 | Closed toy model: it cycles, the bounce is non-singular, and three methods agree on the turning point | `single_cycle_validation.json` | 20 s |
| `stability_longrun.py` | Sec. 2 | 10⁴ bounce cycles (peak-to-peak drift 7.6 × 10⁻⁸ in a_max) and a Monte Carlo over parameters | `stability_longrun.json` | 1 min |
| `lambda_threshold.py` | Sec. 2 | Whether the closed toy model still cycles once a cosmological constant is added | `lambda_threshold.json` | 20 s |
| `ccc_crossover.py` | Sec. 2 | The conformal crossover for the realistic flat Λ > 0 aeon; conformal times | `ccc_crossover.json` | < 1 s |
| `joint_aeon.py` | Sec. 2 | One flat aeon carried through both mechanisms: loop-quantum bounce at the start, conformal crossover at the end | `joint_aeon.json` | 1 s |
| `vacuum_state_theorem.py` | Sec. 3, Theorem 1 | Five numerical tests of Theorem 1: the image sum equals the frequency-shell sum, the image-sum Gram matrix of eight wave packets is positive definite, the massive image commutator vanishes like m² as m → 0 and is not identically zero for m > 0, and the massive shell sum and positivity | `vacuum_state_theorem.json` | 9 min |
| `lorentzian_stress.py` | Sec. 3 | Symbolic derivation of the Gott–Li stress tensor three ways, with the thermal and Casimir benchmarks | (prints) | < 1 s |
| `verify_conformal_Tmunu_formula.py` | Sec. 3 | Symbolic check of the conformally flat stress-tensor formula and the trace anomaly | (prints) | 1 s |
| `thermal_stress.py` | Sec. 3 | Finite thermal stress for a smooth periodic identification (Stefan–Boltzmann check) | (prints) | 1 s |
| `circular_time_magnitude.py` | Sec. 3.4 | The vacuum term on the Planck 2018 background: 1.1 × 10⁻¹²⁴ of critical | `circular_time_magnitude.json` | 1 s |
| `massive_cylinder_stress.py` | Sec. 3.5 | Massive scalar on time-periodic Minkowski space; the heavy-field bound of about 2 × 10⁷ GeV | `massive_cylinder_stress.json` | 3 s |
| `verify_massive_cylinder.py` | Sec. 3.5 | Independent numerical checks of the massive-field formulas (prints comparisons for reading) | (prints) | 40 s |
| `seam_crossing.py` | Sec. 4 | A full two-aeon crossing with the loop-quantum seam: 61 of 61 predictions pass | `seam_crossing.json` | 3 s |
| `anisotropy_bounce.py` | Sec. 4 | Whether the bounce survives anisotropic shear (stiff-term proxy) | `anisotropy_bounce.json` | 20 s |
| `seam_perturbation_numbers.py` | Sec. 5, App. A | Seam constants δτ = 2C₄ and G∞; the order-k² tensor transfer through the bounce (c₂ = 3.19); Planck-background numbers | `seam_perturbation_numbers.json` | 2 min |
| `statistical_loop.py` | Secs. 6–7 | Eisenstein–Hu transfer function (for comparison), growth and nonlinear scale, conformal times and causal overlap, Monte Carlo chains of aeons, literal-circle variances, quantum fixed-point check, a three-aeon illustration (not used in the paper) | `statistical_loop.json` | 5 s |
| `fade_transfer.py` | Secs. 6–7, Fig. 7 | Einstein–Boltzmann transfer, from the bang to the crossover, of the datum that crosses (the radiation's curvature on uniform-density slices) for an aeon whose matter fades; its small- and large-k forms and convergence; stationary chains with the stretch set by particle thresholds | `fade_transfer.json` | 40 s |
| `aeon_budget.py` | Secs. 5, 7–10 | The stretch λ⁴ = m_Σ/m_b and its floors; entropy budget, second-law floor and ancestry; images of leftover matter under Tod's continuation; internal noise sources; conversion of matter into radiation with energy conserved | `aeon_budget.json` | 1 s |
| `inflation_after_bounce.py` | Sec. 9 | Inflation after every bounce: Starobinsky predictions and their distance from the data, timeline and stretch, erasure transfer, the inflaton's displacement and the trace-anomaly push | `inflation_after_bounce.json` | 1 s |
| `inflation_start.py` | Sec. 9.4 | What can start inflation after a radiation bounce: the loop-quantum fluid in the Jordan frame of R + R²/(6M²) (exact solution checked symbolically, direct integration at the fitted M: no bounce), the linear estimate and why it fails, the published and an alternative Jordan-frame loop quantization, the Einstein-frame case, the floor and ceiling of the starting value, and the thresholds of the trace push | `inflation_start.json` | 45 s |

Times are on a laptop. The random numbers in the Monte Carlo scripts come from fixed seeds, so
every run gives the same results.
