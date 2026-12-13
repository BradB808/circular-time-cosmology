# Circular time in a conformal-cyclic cosmology

**A well-defined vacuum, what the CMB excludes, and recurrence without repetition**

Bradley Brunton, 2026

[![Lean proofs](https://github.com/BradB808/circular-time-cosmology/actions/workflows/lean.yml/badge.svg)](https://github.com/BradB808/circular-time-cosmology/actions/workflows/lean.yml)
[![Simulations](https://github.com/BradB808/circular-time-cosmology/actions/workflows/simulations.yml/badge.svg)](https://github.com/BradB808/circular-time-cosmology/actions/workflows/simulations.yml)
[![Paper](https://github.com/BradB808/circular-time-cosmology/actions/workflows/paper.yml/badge.svg)](https://github.com/BradB808/circular-time-cosmology/actions/workflows/paper.yml)

- **The paper:** [`paper/circular_time.pdf`](paper/circular_time.pdf) (34 pages), with its LaTeX source.
- **Machine-checked mathematics:** 223 theorems in Lean 4 with Mathlib, every one depending only on
  Lean's three standard axioms ([`lean/`](lean/)).
- **Reproducible numbers:** every computed number in the paper comes from one of 21 Python scripts,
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
2. **Each universe is a stretched copy of the last, not a same-size copy.** The hand-over passes on
   the light that reaches the old universe's far future. Matter turning into light and particles
   annihilating add to that light, so for the next universe to be identical, its map is the old one
   magnified by a factor λ (λ⁴ is the ratio of the light at the far future to the light at the
   bang). An earlier version of this paper said λ = 1; that is true only if nothing turns into light.
   For our universe λ is at least about 10, and on average at least 66,000 once its black holes
   evaporate (in that case the hand-over is far from smooth).
3. **An exact copy of the universe on every loop is ruled out.** The CMB rules it out for any stretch,
   and when the inherited pattern fades on small scales it is ruled out even without data: a universe
   that only inherits would have no ripples at all.
4. **What survives is "recurrence without repetition."** Picture an endless spiral staircase whose
   flights all look alike, with no bottom step and no top step: an endless chain of universes. The
   paper shows that if this chain has no beginning, every universe has the same statistics, the
   same laws and the same overall pattern of ripples, but never the same details. The data require
   fresh randomness in every hand-over, and where the hand-over throws information away, quantum
   mechanics requires it too. What crosses is the pattern in the light. If the old universe's matter
   simply fades away, that light smears itself out on its way to the far future and almost nothing of
   the old ripples survives on the scales we observe (about 14% of the power at multipole ℓ ≈ 14,
   against the 97% an earlier version claimed); if the matter turns into light instead, the old
   lumps are amplified.
5. **Entropy does not need to be destroyed.** The heat crosses unchanged, but each universe's map is
   stretched, so the heat per unit of each universe's own map is the same every time. A fixed patch
   gains entropy every cycle, and going back in time its entropy shrinks toward zero without ever
   going negative. This replaces an assumption the earlier version needed (that entropy is somehow
   removed).
6. **None of the candidate sources inside the model supplies the fresh randomness.** Each one
   examined is too faint (by 62 to 113 powers of ten), has the wrong shape, or is far too lumpy. And a universe with black holes
   hands on a wildly lumpy start unless something smooths it.
7. **Inflation after every bounce does both jobs.** A short burst of inflation at the start of each
   universe stretches away what was inherited and supplies new quantum ripples with the observed
   properties. It predicts the tilt and the gravitational-wave signal of the inflation model used
   (for the simplest, Starobinsky's, n_s ≈ 0.962–0.965 and r ≈ 0.003–0.004) and predicts that no
   relics of the previous universe (such as "Hawking points") are visible. The price: the inflaton
   field must start each universe at least 5.5 reduced Planck masses up its hill. That is a floor,
   not a fine-tuned number (anything up to about 16.5–17.6 works), but nothing in the model gets it there.
   The light that crosses into the new universe cannot push it. A quantum effect at the bounce (the
   trace anomaly) pushes it on the way out but pulls it back by as much on the way in. The quantum
   bounce itself gives no push, the wrong push, or one fixed by an unsettled choice in how it is
   quantized, and every large push sets the field racing at the start. What would
   work is heavy matter carrying about a quarter of the energy from the very start. The particles the
   bounce itself creates looked close at first glance, so we did the full calculation, with the
   created particles feeding back on the bounce. On its own a heavy particle seemed to start
   inflation, but that gain came from how the calculation treats modes above the Planck scale, and the
   bounce also creates gravitational waves, which take most of the energy and leave at most 31 of the
   60 e-folds needed. Extra dimensions filled at the bang might supply it, which is physics
   beyond the model. Two last
   routes were checked and closed: the heat of the bang cannot set up the walls whose cores would
   inflate (a hot gas can only hold the field on its hilltop where such walls would not inflate),
   and inflation cannot be inherited from regions still inflating when the old universe ends
   (they take up no volume of the hand-over). One door does open: if the inflaton is instead a
   small-field hilltop (the original "new inflation" of 1982), the heat of every bang pulls it back
   onto its hilltop and inflation restarts by itself, because the hand-over supplies exactly the hot,
   smooth universe new inflation always needed. But only an inflaton built for it works: about a
   hundred kinds of particle must get their mass from it, and its self-coupling must be tuned to give
   the observed tilt. It would leave primordial gravitational waves at r ≈ 10⁻¹⁰ or less, far too weak ever
   to detect, while the plateau version predicts r ≈ 0.003, which coming experiments can reach, so a
   measurement of those waves would decide between the two.
8. **Dark energy.** The hand-over asks of dark energy only that it settle to a positive constant in
   the far future. "Exactly constant forever" is needed only by the version without inflation, which
   cannot supply its own randomness anyway. Current DESI and DES data lean toward evolving dark energy
   at about 2–3σ, which tests that version, not the hand-over itself.

## Main results, technically

| | Result | Where |
|---|---|---|
| 1 | **Theorem 1.** On Minkowski space with time periodically identified, the method-of-images vacuum of a free massless scalar is a positive quasi-free state on Kay's F-local algebra; it is locally Hadamard, its singularities lie on the winding null geodesics, and its renormalized stress is the Gott–Li tensor diag(π²/30T⁴, π²/90T⁴, π²/90T⁴, π²/90T⁴). Transported to the observed aeon: 1.1 × 10⁻¹²⁴ of critical. Massive fields: positive and locally Hadamard, but the algebra is not F-local, and the image stress of a scalar heavier than about 2 × 10⁷ GeV would exceed the critical density. | Sec. 3 |
| 2 | **CCC–LQC seam (Proposition 1).** A loop-quantum bounce glued to the conformal crossover, with a corrected reciprocal hypothesis that recovers Penrose and Tod in the classical limit; conformal defect δτ = 2C₄, C₄ = √π Γ(3/4)/Γ(1/4) = 0.599070. | Sec. 4 |
| 3 | **What crosses, and the stretch.** Tensor perturbations cross with unit transfer. The scalar datum that crosses is the curvature of the radiation on slices of uniform conformal radiation density, ζ = ζ_a + ¼ δ ln ρ_g, frame invariant; the reciprocal hypothesis selects the frame in which ρ_g is uniform. Identical aeons are related by a comoving stretch λ⁴ = m_Σ/m_b (radiation constant at the crossover over that at the bang): λ = 1.11–1.27 from Standard-Model thresholds alone, λ ≥ 9.69 if today's matter converts to radiation, a mean stretch ≥ 6.6 × 10⁴ from the second law if black holes evaporate. | Sec. 5 |
| 4 | **Exclusion.** Exact repetition with deterministic inheritance is excluded for every stretch: at λ = 1 because \|T(k)\| ≠ 1 where the CMB has power; for λ > 1 because deterministic inheritance then carries no perturbations at all when the transfer dies away on small scales, and forces a steeply falling spectrum when it grows. The transfer of the crossing datum is computed with an Einstein–Boltzmann code: free streaming erases it (0.37 at k = 10⁻³ Mpc⁻¹, 0.028 at 10⁻²), and it exceeds 1 for k < 2.7 × 10⁻⁴ Mpc⁻¹. | Sec. 6 |
| 5 | **Theorem 2 and Proposition 2, recurrence without repetition.** Where the crossover is a projection (tensor modes under the matching conditions; scalar modes if the new bang is a perfect fluid), complete positivity forces added noise N(k) > 0; the data require it in any case. Every bounded endless chain of identical aeons, with or without stretch, has one stationary spectrum, P\* = Σⱼ Πᵢ t(λⁱk) N(λʲk), reached from any history; with N = 0 it carries no perturbations. | Sec. 7 |
| 6 | **Theorem 3, entropy by dilation.** Radiation entropy and conformal energy cross unchanged; thermal entropy per own cell recurs; a fixed bundle's entropy grows by λ³ per aeon and tends to 0 toward the past; λ³ ≥ S_Σ/S_b. No entropy is removed (replaces the earlier assumption A7). | Sec. 8 |
| 7 | **Fresh fluctuations.** No internal source works (conformal vacuum 1.9 × 10⁻¹⁰⁸ at the pivot, de Sitter gravitons 4.8 × 10⁻¹²², shot noise white or too lumpy). Inflation after every bounce supplies the fluctuations and erases a perturbative inheritance; Starobinsky plateau: n_s = 0.962–0.965, r = 0.003–0.004; cost: inflaton displaced by ≥ 5.42–5.60 M_P (N_tot = 60–70) each aeon, a floor up to the eternal threshold 16.5–17.6 M_P, unexplained. The trace-anomaly push (35.2 c_A M_P over half the bounce) cancels over the full symmetric bounce. The loop-quantum fluid minimally coupled in the Jordan frame of R + R²/6M² has no bounce (exact M → 0 solution F = 1 + ρ/3ρ_c); with the holonomy correction in the Einstein frame the push is zero; the published Jordan-frame quantization pushes the wrong way (F → 0.53); an alternative polymerization gives 4.2 M_P (21 e-folds) with the field's kinetic energy near ρ_c. Matter with a trace lifts the scalaron gently (F ∝ a_J^(1−3w), kinetic share ≤ 1/9) but needs a dust fraction ≥ 0.25–0.29 at the bounce (or a plasma trace ≥ 0.73–0.75); the bounce's own production of a stable minimally coupled Planck-mass scalar gives N_tot = 53 at face value, in a test-field calculation that is not self-consistent. A hot-bang (topological) start fails because a plasma holds a symmetry-breaking inflaton on its hilltop only for v ≲ √3 M_P, below where defects inflate (1.65 M_P); inflation is not heritable through the crossover (the still-inflating set has zero volume and a Hubble rate 1.2 × 10⁵⁵ times higher than its surroundings). A small-field hilltop (new inflation) is restarted by the bang's heat for many coupled species (N = 100: κ ≥ 6.8 × 10⁻⁵ at v = 0.01 M_P), with n_s = 0.938–0.952 untuned or 0.961–0.973 with a tuned self-coupling, and r ≲ 10⁻¹⁰. | Sec. 9 |
| 8 | **Dark energy.** The crossover needs H → H∞ > 0; a simple zero of 1/a needs w → −1. Leftover dust reappears as a w = −2/3 component, 39.7 ρ_Λ in size for all of today's matter at λ = 1 (negative under Tod's continuation, positive in the loop-quantum seam's reflection; excluded either way). | Sec. 10 |
| 9 | **Machine-checked steps.** 223 theorems in ten Lean modules; Tables 4–7 map each step of the paper to its declaration. | Sec. 13 |

## What is not established

Read this before citing the paper. Each item is stated as a named assumption or an open problem in
Secs. 7 to 12 of the paper.

- **The start of inflation is not derived from circular time.** In the version that works the fresh
  randomness comes from inflation after every bounce, whose inflaton must start displaced by at least
  5.5 reduced Planck masses in every aeon (A17). Nothing in the model reaches that starting value: the
  radiation that crosses has no trace to push it, the trace-anomaly push cancels over the symmetric
  bounce, and the loop-quantum bounce's push depends on an unsettled quantization choice (Sec. 9.4).
  The bounce's own particle production, which looked closest, falls short once computed
  self-consistently: the gravitational waves it also makes leave at most 31 e-folds (and the
  semiclassical equations break down for modes above about 12 to 26 Planck masses). A small-field hilltop inflaton is restarted by the bang's own heat (new
  inflation), but only if it is built for it: many species coupled to it and a self-coupling tuned to
  the observed tilt, a tuning that grows finer if those species come into equilibrium only slowly
  (to a 2.3% band at v = 0.003 M_P, and no working case at v = 0.01 M_P; Sec. 9.4). The inflationary version also assumes a quiet dark-energy era, with no
  quantum jumps of the inflaton back up its plateau (A18).
- **The loop-quantum seam rests on a contested postulate (A1):** quantum geometry is read in the next
  aeon's own frame. Meissner and Penrose hold that the crossover stays classical. The observable
  statements do not depend on this.
- **What crosses is a choice between two rules (A15).** The paper uses Einstein's equations with the
  transmitted radiation after the bang; Tod's own Yamabe prescription would hand on no scalar
  curvature at leading order. Free-streaming radiation's energy flux and anisotropic stress at the
  bang are not computed.
- **Without inflation the version needs all matter to become radiation (A7) and still cannot supply
  its own fluctuations.** With inflation, how massive particles continue through the crossover is open.
- **On the surviving chain, time is a line of aeons, not a circle.** A literal one-aeon circle
  survives only under a weaker, Deutsch-type standard of self-consistency than the one the vacuum
  satisfies.
- **Theorem 1 covers free conformal fields on exactly conformally flat backgrounds.** Interacting
  fields and gravitons are open.
- **Numerical caveats:** the fade transfer is the radiation's energy-density monopole at the far
  future; its flux and anisotropic stress, of the same order on observable scales, are not included,
  so the inherited fractions are indicative to a factor of order one. It also omits recombination
  width, Silk damping and reionisation. The conversion, handover and inflation-erasure numbers use
  linear theory, and the inflaton's state through the bounce for the largest observable modes is
  assumed, not derived.

## Repository layout

```
paper/         circular_time.tex, circular_time.pdf, figures/, abstract.txt
lean/          Lean 4 + Mathlib formalization: 10 modules, 223 theorems, check.sh, AXIOM_AUDIT.txt
simulations/   21 Python scripts, stored results/ (JSON) and figures/, reproduce.py
.github/       automatic checks run on every push (proofs, simulations, paper)
```

| Paper | Topic | Lean module | Scripts |
|---|---|---|---|
| Sec. 2 | Geometry of the identification | `Geometry` | `ccc_crossover.py`, `joint_aeon.py`, `validate_single_cycle.py`, `stability_longrun.py`, `lambda_threshold.py` |
| Sec. 3 | Quantum vacuum on the time circle (Theorem 1) | `StateTheorem`, `PointSplit`, `VacuumStress` | `vacuum_state_theorem.py`, `lorentzian_stress.py`, `verify_conformal_Tmunu_formula.py`, `thermal_stress.py`, `circular_time_magnitude.py`, `massive_cylinder_stress.py`, `verify_massive_cylinder.py` |
| Sec. 4 | CCC–LQC seam junction | `Seam` | `seam_crossing.py`, `anisotropy_bounce.py` |
| Sec. 5 | Perturbation transfer, the stretch λ | `Perturbations`, `Seam`, `Dilation` | `seam_perturbation_numbers.py`, `aeon_budget.py` |
| Sec. 6 | Confrontation with data | `Data`, `Dilation` | `fade_transfer.py` |
| Sec. 7 | Recurrence without repetition (Theorem 2, Proposition 2) | `Recurrence`, `Dilation` | `statistical_loop.py`, `fade_transfer.py`, `aeon_budget.py` |
| Sec. 8 | Entropy by dilation (Theorem 3) | `Dilation` | `aeon_budget.py` |
| Sec. 9 | Where the fresh fluctuations come from, and what could start inflation | `Dilation`, `InflationStart` | `aeon_budget.py`, `inflation_after_bounce.py`, `inflation_start.py` |
| Sec. 10 | What the dark energy must do | `Dilation` | `aeon_budget.py` |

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

This downloads the prebuilt Mathlib library (about 1 GB), builds all ten modules, confirms that
every theorem is in the axiom audit, and checks that every theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` or a new axiom would show up in the audit and fail the
check. The expected last line is:

```
OK: 223 theorems build and depend only on propext, Classical.choice and Quot.sound.
```

Lean checks mathematics, not physics. Physical inputs such as Huygens' principle, measured data and
effective loop quantum cosmology enter the theorems as explicit hypotheses, never as axioms. Sec. 13
of the paper lists what is formalized and what is not.

### 2. The numbers

You need Python 3.15. The stored results were made with the versions in `simulations/requirements.txt`.

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -r simulations/requirements.txt
python simulations/reproduce.py            # all 21 scripts, about 16 minutes
python simulations/reproduce.py --quick    # skips the 3 slowest, about 3 minutes
```

`reproduce.py` runs every script in a temporary folder, so the committed results are never
overwritten. It then compares every number with the stored `simulations/results/*.json`:

- Physical quantities must agree to a relative tolerance of 10⁻⁶, however small they are.
  The scripts built on long numerical integrations (`seam_crossing.py`,
  `seam_perturbation_numbers.py`, `fade_transfer.py`, `aeon_budget.py`,
  `inflation_after_bounce.py`) are compared to 10⁻⁴, because their last digits depend on the
  machine's floating-point library (Linux and macOS differ at about 10⁻⁵). `inflation_start.py` is
  compared to 10⁻³, because its scan through eternal starts with millions of e-folds moves by
  about 10⁻⁴ when the rounding changes.
- A run whose integrator stopped at a singularity is compared by that fact alone; the numbers it
  recorded on the way to the singularity are not results.
- Measures of numerical error, and quantities stored as exactly zero, may differ by up to 10⁻⁶,
  because they depend on the machine's rounding.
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
- `simulations.yml` re-runs all 21 scripts and compares the results.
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

As stated in the paper, the author worked with an AI system (Claude, Anthropic) to develop its
derivations, scripts, Lean proofs and text; the system also carried out internal review passes. Those passes
are not independent peer review, which is one reason this repository makes every step checkable.
Statements described as machine-checked correspond to the Lean declarations listed in the paper's
Tables 4 to 7. The author takes full responsibility for the content.
