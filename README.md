# Circular time in a conformal-cyclic cosmology

**A well-defined vacuum, what the CMB excludes, and recurrence without repetition**

Bradley Brunton, 2026

[![Lean proofs](https://github.com/BradB808/circular-time-cosmology/actions/workflows/lean.yml/badge.svg)](https://github.com/BradB808/circular-time-cosmology/actions/workflows/lean.yml)
[![Simulations](https://github.com/BradB808/circular-time-cosmology/actions/workflows/simulations.yml/badge.svg)](https://github.com/BradB808/circular-time-cosmology/actions/workflows/simulations.yml)
[![Paper](https://github.com/BradB808/circular-time-cosmology/actions/workflows/paper.yml/badge.svg)](https://github.com/BradB808/circular-time-cosmology/actions/workflows/paper.yml)

- **The paper:** [`paper/circular_time.pdf`](paper/circular_time.pdf) (35 pages), with its LaTeX source.
- **Machine-checked mathematics:** 153 theorems in Lean 4 with Mathlib, every one depending only on
  Lean's three standard axioms ([`lean/`](lean/)).
- **Reproducible numbers:** every computed number in the paper comes from one of 17 Python scripts,
  and one command re-runs them all and compares the output with the stored results ([`simulations/`](simulations/)).

This repository exists so that anyone can check the paper independently: rebuild the proofs, re-run
the calculations and recompile the paper.

---

## The question

Ask what came before the Big Bang, and every answer invites the same question again. If time is a
line, the regress never ends. If time is a *circle*, it cannot even be asked, because no point of a
circle comes first. The paper asks whether a cosmology with circular time can be made precise, and
what survives when it is.

The construction uses three established ingredients:

- **Penrose's conformal cyclic cosmology (CCC):** the far future of one universe ("aeon") is
  identified, after a change of scale, with the Big Bang of the next.
- **Loop quantum cosmology (LQC):** quantum geometry replaces the Big Bang singularity with a bounce.
- **The observed universe:** a positive cosmological constant, the Planck 2018 background, and the
  measured spectrum of primordial fluctuations in the cosmic microwave background (CMB).

## What the paper finds, in plain language

1. **Quantum fields do not blow up on circular time.** The standard objection to closed loops in time is
   that quantum fields diverge on them. For the simplest kind of field, on the exactly circular model,
   they do not. There is a well-behaved vacuum state, and its energy is finite: about 10⁻¹²⁴ of the
   critical density when carried over to our universe.
2. **An exact copy of the universe on every loop is ruled out by the CMB.** If each loop had to repeat
   the last one exactly, the universe's ripples would have to come back unchanged. But the universe's
   own evolution wears them down, by different amounts on different scales, so an exact copy cannot
   come back. The measured CMB rules this version out outright, not just as a statistical tension.
3. **What survives is "recurrence without repetition."** Picture an endless spiral staircase whose
   flights all look alike, with no bottom step and no top step: an endless chain of universes. The
   paper proves that if this chain has no beginning, every universe must have the same statistics:
   the same laws and the same overall pattern of ripples, but never the same details. It is like
   shuffling the same deck forever, where every deal follows the same odds but no hand repeats. The
   largest-scale patterns carry over almost unchanged (about 97% is inherited at the scale of
   multipole ℓ ≈ 14 on the sky), while at the scales of the CMB acoustic peaks and below more than
   96% is new in every universe.
4. **Quantum mechanics forbids exact copies anyway.** The hand-over from one universe to the next
   throws information away, and quantum mechanics then forces it to add fresh randomness. Without that
   fresh randomness, an endless chain would be perfectly smooth, with no galaxies at all.
5. **What is still missing.** Nobody, including this paper, has explained where the fresh randomness
   comes from or why its strength is the observed 2 × 10⁻⁹. That is the same gap that inflation fills in
   standard cosmology. The one sharp test today is that dark energy must be exactly constant
   (w = −1); current DESI data lean the other way at about 3σ.

## Main results, technically

| | Result | Where |
|---|---|---|
| 1 | **Theorem 1.** On Minkowski space with time periodically identified, the method-of-images vacuum of a free massless scalar is a positive quasi-free state on Kay's F-local algebra; it is locally Hadamard, its singularities lie on the winding null geodesics, and its renormalized stress is the Gott–Li tensor diag(π²/30T⁴, π²/90T⁴, π²/90T⁴, π²/90T⁴). Transported to the observed aeon: 1.1 × 10⁻¹²⁴ of critical. Massive fields: positive and locally Hadamard, but the algebra is not F-local, and the image stress of a scalar heavier than about 2 × 10⁷ GeV would exceed the critical density. | Sec. 3 |
| 2 | **CCC–LQC seam (Proposition 1).** A loop-quantum bounce glued to the conformal crossover, with a corrected reciprocal hypothesis that recovers Penrose and Tod in the classical limit; conformal defect δτ = 2C₄, C₄ = √π Γ(3/4)/Γ(1/4) = 0.599070. | Sec. 4 |
| 3 | **Perturbations and α = 1.** Tensor and scalar perturbations cross the classical crossover with unit transfer; the loop-quantum seam adds only a correction c₂(kδτ)² ≈ 4 × 10⁻⁵⁵ at the CMB pivot. On the circle the conformal crossover forces the comoving rescaling α = 1. | Sec. 5 |
| 4 | **Exclusion.** With deterministic inheritance, α = 1 reduces the Gould–Afshordi periodicity condition to \|T(k)\| = 1 mode by mode, which the observed acoustic peaks violate: exact circular time is excluded. | Sec. 6 |
| 5 | **Theorem 2, recurrence without repetition.** Because the crossover is (given the matching conditions) a projection, complete positivity forces added noise N(k) > 0. Any endless chain of identical aeons with bounded perturbations then has the stationary spectrum P\* = N/(1 − \|T\|²) in every aeon, reached from any history; with N = 0 it carries no perturbations. Consecutive aeons are correlated with coefficient T(k). The invariant quantum state exists and is unique for \|λ\| < 1, and there is none for \|λ\| ≥ 1. The data are matched if and only if N = (1 − \|T\|²) P_obs. | Sec. 7 |
| 6 | **Machine-checked steps.** 153 theorems in eight Lean modules; Tables 3 and 4 map each step of the paper to its declaration. | Sec. 10 |

## What is not established

Read this before citing the paper. Each item is stated as a named assumption or an open problem in
Secs. 7 to 9 of the paper.

- **The loop-quantum seam rests on a contested postulate (A1):** quantum geometry is read in the next
  aeon's own frame. Meissner and Penrose hold that the crossover stays classical. The observable
  predictions do not depend on this.
- **The surviving version owes its fluctuations.** The regeneration spectrum N(k) is not derived, so
  the amplitude A_s and tilt n_s are not predicted. Fluctuations generated only at the seam would have
  the wrong shape; they must come from processes spread over the previous aeon.
- **It also rests on three named assumptions:** that the comoving curvature is the quantity that
  crosses (A15), that the added noise is uncorrelated with earlier aeons (A16), and the matching
  conditions at the crossover (A13).
- **On the surviving chain, time is a line of aeons, not a circle.** A literal one-aeon circle
  survives only under a weaker, Deutsch-type standard of self-consistency than the one the vacuum
  satisfies.
- **Entropy:** that each aeon's entropy is removed before the crossover is assumed (A7), not derived.
- **Theorem 1 covers free conformal fields on exactly conformally flat backgrounds.** Interacting
  fields and gravitons are open.
- **Two fragile inputs:** the large-scale numbers in Sec. 7 come from the Eisenstein–Hu transfer
  function fit and should be confirmed with a Boltzmann code; and dark energy must be exactly a
  cosmological constant.

## Repository layout

```
paper/         circular_time.tex, circular_time.pdf, figures/, abstract.txt
lean/          Lean 4 + Mathlib formalization: 8 modules, 153 theorems, check.sh, AXIOM_AUDIT.txt
simulations/   17 Python scripts, stored results/ (JSON) and figures/, reproduce.py
.github/       automatic checks run on every push (proofs, simulations, paper)
```

| Paper | Topic | Lean module | Scripts |
|---|---|---|---|
| Sec. 2 | Geometry of the identification | `Geometry` | `ccc_crossover.py`, `joint_aeon.py`, `validate_single_cycle.py`, `stability_longrun.py`, `lambda_threshold.py` |
| Sec. 3 | Quantum vacuum on the time circle (Theorem 1) | `StateTheorem`, `PointSplit`, `VacuumStress` | `vacuum_state_theorem.py`, `lorentzian_stress.py`, `verify_conformal_Tmunu_formula.py`, `thermal_stress.py`, `circular_time_magnitude.py`, `massive_cylinder_stress.py`, `verify_massive_cylinder.py` |
| Sec. 4 | CCC–LQC seam junction | `Seam` | `seam_crossing.py`, `anisotropy_bounce.py` |
| Sec. 5 | Perturbation transfer, α = 1 | `Perturbations`, `Seam` | `seam_perturbation_numbers.py` |
| Sec. 6 | Confrontation with data | `Data` | (uses the published spectra) |
| Sec. 7 | Recurrence without repetition (Theorem 2) | `Recurrence` | `statistical_loop.py` |

`simulations/lqc_core.py` holds the loop-quantum Friedmann system and integrator that several
scripts share. [`simulations/README.md`](simulations/README.md) lists every script with what it
computes and how long it takes.

## How to check it yourself

### 1. The Lean proofs

Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager, then run:

```bash
cd lean
bash check.sh
```

This downloads the prebuilt Mathlib library (about 1 GB), builds all eight modules, confirms that
every theorem is in the axiom audit, and checks that every theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` or a new axiom would show up in the audit and fail the
check. The expected last line is:

```
OK: 153 theorems build and depend only on propext, Classical.choice and Quot.sound.
```

Lean checks mathematics, not physics. Physical inputs such as Huygens' principle, measured data and
effective loop quantum cosmology enter the theorems as explicit hypotheses, never as axioms. Sec. 10
of the paper lists what is formalized and what is not.

### 2. The numbers

You need Python 3.15. The stored results were made with the versions in `simulations/requirements.txt`.

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -r simulations/requirements.txt
python simulations/reproduce.py            # all 17 scripts, about 15 minutes
python simulations/reproduce.py --quick    # skips the 3 slowest, about 3 minutes
```

`reproduce.py` runs every script in a temporary folder, so the committed results are never
overwritten. It then compares every number with the stored `simulations/results/*.json`:

- Physical quantities must agree to a relative tolerance of 10⁻⁶, however small they are.
  The two scripts built on long numerical integrations (`seam_crossing.py`,
  `seam_perturbation_numbers.py`) are compared to 10⁻⁴, because their last digits depend on the
  machine's floating-point library (Linux and macOS differ at about 10⁻⁵).
- Measures of numerical error, which depend on the machine's rounding, may differ by up to 10⁻⁶.
- Scripts that write no JSON are checked by their exit status and their PASS markers.

It prints one line per script and exits with status 0 only if everything reproduced.

### 3. The paper

```bash
cd paper
tectonic -X compile circular_time.tex     # https://tectonic-typesetting.github.io
```

The source is plain ASCII LaTeX with standard packages, so `pdflatex` (run twice) also works.

## Automatic checks

On every push to `main`, GitHub Actions repeats all three checks on a clean Ubuntu machine:

- `lean.yml` builds the proofs from scratch and verifies the audit.
- `simulations.yml` re-runs all 17 scripts and compares the results.
- `paper.yml` compiles the paper.

## Citing

See [`CITATION.cff`](CITATION.cff), or:

```bibtex
@misc{Brunton2026CircularTime,
  author       = {Bradley Brunton},
  title        = {Circular time in a conformal-cyclic cosmology: a well-defined vacuum,
                  what the {CMB} excludes, and recurrence without repetition},
  year         = {2026},
  howpublished = {\url{https://github.com/BradB808/circular-time-cosmology}}
}
```

## License

- **Code:** the simulation scripts, the Lean formalization and the check scripts are under the MIT
  License ([`LICENSE`](LICENSE)).
- **Paper:** the paper's text and figures in `paper/` are under Creative Commons Attribution 4.0 International
  ([`paper/LICENSE`](paper/LICENSE)).

## AI-use statement

As stated in the paper, its derivations, scripts, Lean proofs and text were developed with extensive
use of an AI system (Claude, Anthropic), which also carried out internal review passes. Those passes
are not independent peer review, which is one reason this repository makes every step checkable.
Statements described as machine-checked correspond to the Lean declarations listed in the paper's
Tables 3 and 4. The author takes full responsibility for the content.
