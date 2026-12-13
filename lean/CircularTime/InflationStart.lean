import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# What can and cannot start inflation after a radiation bounce (paper, Sec. 9.4)

The scalaron of `f(R) = R + R²/(6M²)` is `F = f'(R) = 1 + R/(3M²)`; in the Einstein frame it is the
canonical field `φ = √(3/2) ln F` with the Starobinsky plateau, and matter couples to it only through
its trace `ρ - 3p`. Units `M_P = 1`, `κ = 1`; dots are derivatives in the Jordan (matter) frame time.

The loop-quantum fluid in the Jordan frame (no bounce):
* `curvature_locking` — on every solution `Ḣ + 2H² = M²(F - 1)/2`.
* `Fsol_hasDerivAt`, `Fdot_hasDerivAt`, `Hsol_hasDerivAt`, `jordan_exact_solution` — for `M → 0`,
  `F = 1 + ρ/(3ρ_c)` with `ρ = 3/(4(t₀ - t)²)` and `H = -1/(2(t₀ - t))` solves the trace, `00` and
  `R = 0` equations exactly: the matter collapses as pure radiation and never turns around.
* `einstein_turning_point` — the Einstein-frame scale factor turns at `ρ = 3ρ_c`, where `F = 2`.
* `turning_bound` — a Jordan-frame turning point at `ρ ≤ 2ρ_c` needs `(F - 1)² ≤ 8ρ_c/(3M²)`.

The published Jordan-frame loop quantization (wrong direction):
* `published_source_nonpos`, `published_never_rises` — a source `-(2κ/3)ρ(1 - cos b) ≤ 0` for `a³Ḟ`
  means a scalaron at rest at the bounce can only move down, `F(t) ≤ F(t₀)`.

The trace push (what would work):
* `trace_attractor` — for `M → 0` a fluid with constant `w` drives `F = c t^p`, `p = (1 - 3w)/2`, so
  `F ∝ a_J^(1-3w)`.
* `climb_rate`, `dust_climb_rate`, `kinetic_share_le`, `kinetic_share_dust` — per Einstein e-fold the
  field climbs `√(3/2) τ/(1 + τ/2)` with trace fraction `τ = 1 - 3w`, and its kinetic share
  `τ²/(2 + τ)²` never exceeds `1/9`: no stiff phase.

The hot bang's defects (topological inflation):
* `plasma_hold_bound` — a plasma pushing through its trace holds a field within a Hubble time only
  at `|φ| ≤ √3 M_P`, below where walls inflate.
* `hot_pull_ratio`, `hot_pull_lt` — at the onset of the plateau `(m_T²/H²)² = 30κN/((1 + κ/2) g* v⁴)
  < 60N/(g* v⁴)`: a hot restart of a hilltop (new inflation) needs a small vacuum value.

The bounce in its loop-quantum angle (the variables of the self-consistent production calculation):
* `lqc_angle_friedmann` — `ρ = ρ_c sin²θ`, `H = √(ρ_c/3) sin θ cos θ` give `H² = (ρ/3)(1 - ρ/ρ_c)`.
* `lqc_angle_conservation` — `θ' = -(√3/(2√ρ_c))(ρ + p)` is `ρ' = -3H(ρ + p)`.
* `lqc_angle_bounce_rate` — at `θ = π/2`: `ρ = ρ_c`, `H = 0` and `H' = (ρ + p)/2`.

The start is a floor:
* `efolds_strictMonoOn` — the slow-roll e-fold count `(3/4)(e^{aφ} - aφ)` increases strictly with the
  starting value, so any start above the minimum gives more inflation.

Physical inputs (effective loop quantum cosmology, the published effective Hamiltonian, the slow-roll
count) enter as definitions or hypotheses; Lean checks the conclusions that the paper draws from them.
-/

open Real Set

namespace CircularTime.InflationStart

/-- **Curvature locking.** With `F = 1 + R/(3M²)` and `R = 6(Ḣ + 2H²)` for a flat Friedmann metric,
`Ḣ + 2H² = M²(F - 1)/2`: in Starobinsky gravity the matter-frame expansion is tied to the scalaron. -/
theorem curvature_locking (M R F Hd H : ℝ) (hM : M ≠ 0) (hF : F = 1 + R / (3 * M ^ 2))
    (hR : R = 6 * (Hd + 2 * H ^ 2)) : Hd + 2 * H ^ 2 = M ^ 2 * (F - 1) / 2 := by
  subst hF
  subst hR
  field_simp
  ring

/-- The exact `M → 0` scalaron driven by the loop-quantum fluid: `F(t) = 1 + 1/(4ρ_c(t₀ - t)²)`. -/
noncomputable def Fsol (ρc t₀ t : ℝ) : ℝ := 1 + 1 / (4 * ρc * (t₀ - t) ^ 2)

/-- Its time derivative `Ḟ = 1/(2ρ_c(t₀ - t)³)`. -/
noncomputable def Fdot (ρc t₀ t : ℝ) : ℝ := 1 / (2 * ρc * (t₀ - t) ^ 3)

/-- The Jordan-frame Hubble rate of a collapsing radiation universe, `H = -1/(2(t₀ - t))`. -/
noncomputable def Hsol (t₀ t : ℝ) : ℝ := -1 / (2 * (t₀ - t))

theorem Fsol_hasDerivAt (ρc t₀ t : ℝ) (hρ : 0 < ρc) (ht : t < t₀) :
    HasDerivAt (Fsol ρc t₀) (Fdot ρc t₀ t) t := by
  have hs : 0 < t₀ - t := sub_pos.mpr ht
  have hu : HasDerivAt (fun t => t₀ - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub t₀
  have hne : 4 * ρc * (t₀ - t) ^ 2 ≠ 0 := by positivity
  have h := (((hu.pow 2).const_mul (4 * ρc)).inv hne).const_add 1
  have e : Fsol ρc t₀ = fun x => 1 + (4 * ρc * (t₀ - x) ^ 2)⁻¹ := by
    ext x; simp [Fsol, one_div]
  rw [e]
  convert h using 1
  unfold Fdot
  norm_num
  field_simp
  ring

theorem Fdot_hasDerivAt (ρc t₀ t : ℝ) (hρ : 0 < ρc) (ht : t < t₀) :
    HasDerivAt (Fdot ρc t₀) (3 / (2 * ρc * (t₀ - t) ^ 4)) t := by
  have hs : 0 < t₀ - t := sub_pos.mpr ht
  have hu : HasDerivAt (fun t => t₀ - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub t₀
  have hne : 2 * ρc * (t₀ - t) ^ 3 ≠ 0 := by positivity
  have h := ((hu.pow 3).const_mul (2 * ρc)).inv hne
  have e : Fdot ρc t₀ = fun x => (2 * ρc * (t₀ - x) ^ 3)⁻¹ := by
    ext x; simp [Fdot, one_div]
  rw [e]
  convert h using 1
  norm_num
  field_simp

theorem Hsol_hasDerivAt (t₀ t : ℝ) (ht : t < t₀) :
    HasDerivAt (Hsol t₀) (-1 / (2 * (t₀ - t) ^ 2)) t := by
  have hs : 0 < t₀ - t := sub_pos.mpr ht
  have hu : HasDerivAt (fun t => t₀ - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub t₀
  have hne : 2 * (t₀ - t) ≠ 0 := by positivity
  have h := ((hu.const_mul 2).inv hne).const_mul (-1)
  have e : Hsol t₀ = fun x => -1 * (2 * (t₀ - x))⁻¹ := by
    ext x; simp [Hsol, div_eq_mul_inv]
  rw [e]
  convert h using 1
  field_simp

/-- **The loop-quantum fluid in the Jordan frame of `R + R²/(6M²)` has no bounce** (`M → 0`). With
`ρ = 3/(4(t₀ - t)²)` (pure radiation collapse), `H = -1/(2(t₀ - t))` and `F = Fsol`, whose
derivatives are certified by `Fsol_hasDerivAt`, `Fdot_hasDerivAt` and `Hsol_hasDerivAt`:
the scalar curvature vanishes, `F = 1 + ρ/(3ρ_c)`, the trace equation `F̈ + 3HḞ = (4/3)ρ²/ρ_c` and the
`00` equation `3H(FH + Ḟ) = ρ(1 - ρ/ρ_c)` hold. The scalaron absorbs the quantum repulsion term for
term and `H < 0` throughout. -/
theorem jordan_exact_solution (ρc t₀ t : ℝ) (hρ : 0 < ρc) (ht : t < t₀) :
    let ρ := 3 / (4 * (t₀ - t) ^ 2)
    Fsol ρc t₀ t = 1 + ρ / (3 * ρc) ∧
    (-1 / (2 * (t₀ - t) ^ 2)) + 2 * Hsol t₀ t ^ 2 = 0 ∧
    3 / (2 * ρc * (t₀ - t) ^ 4) + 3 * Hsol t₀ t * Fdot ρc t₀ t = 4 / 3 * ρ ^ 2 / ρc ∧
    3 * Hsol t₀ t * (Fsol ρc t₀ t * Hsol t₀ t + Fdot ρc t₀ t) = ρ * (1 - ρ / ρc) ∧
    Hsol t₀ t < 0 := by
  intro ρ
  have hs : 0 < t₀ - t := sub_pos.mpr ht
  have hs' : t₀ - t ≠ 0 := hs.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fsol, ρ]; field_simp
  · simp only [Hsol]; field_simp; ring
  · simp only [Hsol, Fdot, ρ]; field_simp; ring
  · simp only [Hsol, Fdot, Fsol, ρ]; field_simp; ring
  · simp only [Hsol]
    have : 0 < 2 * (t₀ - t) := by positivity
    exact div_neg_of_neg_of_pos (by norm_num) this

/-- **Where the Einstein frame turns.** With `a_J ∝ (t₀ - t)^{1/2}`, `a_E² = F a_J² ∝ s(1 + 1/(4ρ_c s²))`
for `s = t₀ - t`; its `s`-derivative is `1 - ρ/(3ρ_c)` (`ρ = 3/(4s²)`), which vanishes exactly at
`ρ = 3ρ_c`, where `F = 2` (`φ = √(3/2) ln 2`). -/
theorem einstein_turning_point (ρc s : ℝ) (hρ : 0 < ρc) (hs : 0 < s) :
    HasDerivAt (fun s => s * (1 + 1 / (4 * ρc * s ^ 2))) (1 - (3 / (4 * s ^ 2)) / (3 * ρc)) s ∧
    ((1 - (3 / (4 * s ^ 2)) / (3 * ρc) = 0) ↔ 3 / (4 * s ^ 2) = 3 * ρc) ∧
    (3 / (4 * s ^ 2) = 3 * ρc → 1 + 1 / (4 * ρc * s ^ 2) = 2) := by
  have hs' : s ≠ 0 := hs.ne'
  refine ⟨?_, ?_, ?_⟩
  · have e : (fun s => s * (1 + 1 / (4 * ρc * s ^ 2))) = fun s => s + (4 * ρc)⁻¹ * s⁻¹ := by
      ext x
      rcases eq_or_ne x 0 with hx | hx
      · subst hx; simp
      · field_simp
    rw [e]
    have h := (hasDerivAt_id' s).add ((hasDerivAt_inv hs').const_mul (4 * ρc)⁻¹)
    convert h using 1
    field_simp
    ring
  · constructor
    · intro h
      have h3 : (3 / (4 * s ^ 2)) / (3 * ρc) = 1 := by linarith
      field_simp at h3
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  · intro h
    have h' : 1 / (4 * ρc * s ^ 2) = 1 := by
      have : 4 * ρc * s ^ 2 = 1 := by
        field_simp at h
        nlinarith
      rw [this]; norm_num
    rw [h']; norm_num

/-- **A Jordan-frame turning point near `ρ_c` needs the scalaron already high.** At a turning point
(`H = 0`) the `00` equation reads `ρ_c y(1 - y) + (3/4)M²(F - 1)² = 0` with `y = ρ/ρ_c`; a turning at
`1 ≤ y ≤ 2` therefore needs `(F - 1)² ≤ 8ρ_c/(3M²)` (paper: `φ ≤ 17.9`). -/
theorem turning_bound (M ρc y F : ℝ) (hM : 0 < M) (hρ : 0 < ρc) (hy1 : 1 ≤ y) (hy2 : y ≤ 2)
    (h00 : ρc * y * (1 - y) + 3 / 4 * M ^ 2 * (F - 1) ^ 2 = 0) :
    (F - 1) ^ 2 ≤ 8 * ρc / (3 * M ^ 2) := by
  have hM2 : 0 < 3 * M ^ 2 := by positivity
  rw [le_div_iff₀ hM2]
  have h2y : 0 ≤ 2 - y := by linarith
  have hy0 : 0 ≤ y + 1 := by linarith
  have key : ρc * y * (y - 1) ≤ 2 * ρc := by
    nlinarith [mul_nonneg (mul_nonneg hρ.le h2y) hy0]
  nlinarith [h00, key]

/-- **The published Jordan-frame source has one sign.** In the effective Hamiltonian of
Zhang, Artymowski and Ma with `g(b) = sin b`, radiation drives `a³Ḟ` by `-(2κ/3)ρ(1 - cos b)`, which is
never positive. -/
theorem published_source_nonpos (κ ρ b : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) :
    -(2 * κ / 3) * ρ * (1 - Real.cos b) ≤ 0 := by
  have hc := Real.cos_le_one b
  have h1 : 0 ≤ 1 - Real.cos b := by linarith
  have h2 : 0 ≤ 2 * κ / 3 * ρ := by positivity
  nlinarith

/-- **So a scalaron at rest at the bounce can only move down.** If `g = a³Ḟ` has a non-positive
derivative everywhere and vanishes at `t₀`, and `Ḟ = g/A` with `A = a³ > 0`, then `F(t) ≤ F(t₀)` for
all `t ≥ t₀`: the published scheme never lifts the field toward the plateau (`F > 1`). -/
theorem published_never_rises (g A F s : ℝ → ℝ) (t₀ : ℝ)
    (hg : ∀ t, HasDerivAt g (s t) t) (hs : ∀ t, s t ≤ 0) (h0 : g t₀ = 0)
    (hA : ∀ t, 0 < A t) (hF : ∀ t, HasDerivAt F (g t / A t) t) :
    ∀ t, t₀ ≤ t → F t ≤ F t₀ := by
  have hganti : Antitone g := by
    apply antitone_of_deriv_nonpos (fun t => (hg t).differentiableAt)
    intro t
    rw [(hg t).deriv]
    exact hs t
  have hFanti : AntitoneOn F (Ici t₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t₀)
    · exact fun t _ => (hF t).continuousAt.continuousWithinAt
    · exact fun t _ => (hF t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hF t).deriv]
      have hgt : g t ≤ 0 := by
        have := hganti (le_of_lt ht)
        rw [h0] at this
        exact this
      exact div_nonpos_of_nonpos_of_nonneg hgt (hA t).le
  intro t ht
  exact hFanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

/-- **The trace attractor.** For `M → 0` the Jordan frame expands as `H = 1/(2t)` whatever the matter,
and a fluid with constant `w` and density `ρ = D t^{p-2}` drives `F = c t^p` with `p = (1 - 3w)/2`
(so `F ∝ a_J^{1-3w}`), provided `c(p + 1/2) = 2D/3`: then `F̈ + 3HḞ = ((1 - 3w)/3)ρ` and
`3H(FH + Ḟ) = ρ`. Radiation (`w = 1/3`) gives `p = 0`: no push. -/
theorem trace_attractor (c D w t : ℝ) (ht : 0 < t)
    (hc : c * ((1 - 3 * w) / 2 + 1 / 2) = 2 * D / 3) :
    HasDerivAt (fun t => c * t ^ ((1 - 3 * w) / 2))
      (c * ((1 - 3 * w) / 2 * t ^ ((1 - 3 * w) / 2 - 1))) t ∧
    HasDerivAt (fun t => c * ((1 - 3 * w) / 2 * t ^ ((1 - 3 * w) / 2 - 1)))
      (c * ((1 - 3 * w) / 2 * (((1 - 3 * w) / 2 - 1) * t ^ ((1 - 3 * w) / 2 - 2)))) t ∧
    c * ((1 - 3 * w) / 2 * (((1 - 3 * w) / 2 - 1) * t ^ ((1 - 3 * w) / 2 - 2)))
      + 3 * (1 / (2 * t)) * (c * ((1 - 3 * w) / 2 * t ^ ((1 - 3 * w) / 2 - 1)))
      = (1 - 3 * w) / 3 * (D * t ^ ((1 - 3 * w) / 2 - 2)) ∧
    3 * (1 / (2 * t)) * (c * t ^ ((1 - 3 * w) / 2) * (1 / (2 * t))
      + c * ((1 - 3 * w) / 2 * t ^ ((1 - 3 * w) / 2 - 1)))
      = D * t ^ ((1 - 3 * w) / 2 - 2) := by
  set p := (1 - 3 * w) / 2 with hp
  have htne : t ≠ 0 := ht.ne'
  have e1 : t ^ (p - 1) = t ^ (p - 2) * t := by
    rw [← Real.rpow_add_one htne]; ring_nf
  have e0 : t ^ p = t ^ (p - 2) * t ^ 2 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht]; ring_nf
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Real.hasDerivAt_rpow_const (Or.inl htne)).const_mul c
  · have h := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl htne)).const_mul p).const_mul c
    convert h using 3
    ring_nf
  · have this : c * (p + 1 / 2) = 2 * D / 3 := hc
    have hw : (1 - 3 * w) / 3 = 2 * p / 3 := by rw [hp]; ring
    rw [e1, hw]
    have h3 : 3 * (1 / (2 * t)) * (c * (p * (t ^ (p - 2) * t))) = 3 / 2 * (c * (p * t ^ (p - 2))) := by
      field_simp
    rw [h3]
    linear_combination (p * t ^ (p - 2)) * this
  · have this : c * (p + 1 / 2) = 2 * D / 3 := hc
    rw [e1, e0]
    have h4 : 3 * (1 / (2 * t)) * (c * (t ^ (p - 2) * t ^ 2) * (1 / (2 * t))
        + c * (p * (t ^ (p - 2) * t))) = 3 / 2 * t ^ (p - 2) * (c * (p + 1 / 2)) := by
      field_simp
      ring
    rw [h4, this]
    ring

/-- **How fast the field climbs, and how gently.** With `F ∝ a_J^τ` (`τ = 1 - 3w`), `φ = √(3/2) ln F`
and `a_E = √F a_J`, the field climbs `√(3/2) τ/(1 + τ/2)` per Einstein e-fold, and its kinetic share
`(1/6)(dφ/dN_E)²` equals `τ²/(2 + τ)²`. -/
theorem climb_rate (τ : ℝ) (h : 0 ≤ τ) :
    (1 / 6) * (Real.sqrt (3 / 2) * τ / (1 + τ / 2)) ^ 2 = τ ^ 2 / (2 + τ) ^ 2 := by
  have h2 : (0 : ℝ) < 1 + τ / 2 := by linarith
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  field_simp
  ring

/-- For dust (`τ = 1`) the climb is `√(2/3)` per Einstein e-fold. -/
theorem dust_climb_rate : Real.sqrt (3 / 2) * 1 / (1 + 1 / 2) = Real.sqrt (2 / 3) := by
  have h1 : Real.sqrt (3 / 2) * 1 / (1 + 1 / 2) = Real.sqrt (3 / 2) * (2 / 3) := by ring
  rw [h1]
  have h2 : Real.sqrt (2 / 3) = Real.sqrt (3 / 2) * Real.sqrt (4 / 9) := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [h2]
  congr 1
  rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **No stiff phase.** For any trace fraction `0 ≤ τ ≤ 1` the kinetic share stays at or below `1/9`. -/
theorem kinetic_share_le (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : τ ^ 2 / (2 + τ) ^ 2 ≤ 1 / 9 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem kinetic_share_dust : (1 : ℝ) ^ 2 / (2 + 1) ^ 2 = 1 / 9 := by norm_num

/-- **A hot bang cannot make the walls that would inflate.** Species whose mass comes from the field,
`m = g|φ|`, push it only through their trace `ρ_χ - 3p_χ`: the force on the field is `-(ρ_χ - 3p_χ)/φ`,
so the plasma's restoring (secant) mass obeys `μ² = (ρ_χ - 3p_χ)/φ²`. With `p_χ ≥ 0` and the plasma
at most all of the energy, `ρ_χ ≤ 3H²`, a field that follows the plasma within a Hubble time
(`μ ≥ H`) lies at most `√3 M_P` from the symmetric point, while walls inflate only for vacuum values
above `0.33 m_Pl ≈ 1.65 M_P` (Sakai et al. 1996). -/
theorem plasma_hold_bound (H ρχ p μ φ : ℝ) (hH : 0 < H) (hφ : φ ≠ 0) (hp : 0 ≤ p)
    (hρ : ρχ ≤ 3 * H ^ 2) (hμ : μ ^ 2 = (ρχ - 3 * p) / φ ^ 2) (hfollow : H ≤ μ) :
    |φ| ≤ Real.sqrt 3 := by
  apply Real.abs_le_sqrt
  have hφ2 : 0 < φ ^ 2 := by positivity
  have hH2 : 0 < H ^ 2 := by positivity
  have h1 : H ^ 2 ≤ μ ^ 2 := by nlinarith
  have h2 : μ ^ 2 * φ ^ 2 = ρχ - 3 * p := by rw [hμ, div_mul_cancel₀ _ (pow_ne_zero 2 hφ)]
  have h3 : H ^ 2 * φ ^ 2 ≤ H ^ 2 * 3 := by nlinarith [mul_le_mul_of_nonneg_right h1 hφ2.le]
  exact le_of_mul_le_mul_left h3 hH2

/-- **Why a hot restart needs a small vacuum value.** At the onset of the plateau the radiation equals the
plateau's height, `π² g* T⁴/30 = V₀(1 + κ/2)` and `H² = 2V₀(1 + κ/2)/3`; a bath of `N` species of mass `g|φ|`
gives the field the thermal mass `m_T² = N g² T²/12`, and the same species give the one-loop term
`κ V₀ = N g⁴ v⁴/(64π²)`. Then `(m_T²/H²)² = 30 κ N/((1 + κ/2) g* v⁴)`. -/
theorem hot_pull_ratio (N g T H V0 κ v gs : ℝ) (hN : 0 < N) (hV0 : 0 < V0) (hκ : 0 ≤ κ) (hv : 0 < v)
    (hgs : 0 < gs) (hH : H ^ 2 = 2 * (V0 * (1 + κ / 2)) / 3)
    (hrad : Real.pi ^ 2 * gs * T ^ 4 / 30 = V0 * (1 + κ / 2))
    (hloop : N * g ^ 4 * v ^ 4 = 64 * Real.pi ^ 2 * κ * V0) :
    ((N * g ^ 2 * T ^ 2 / 12) / H ^ 2) ^ 2 = 30 * κ * N / ((1 + κ / 2) * gs * v ^ 4) := by
  have hk : 0 < 1 + κ / 2 := by linarith
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hT4 : T ^ 4 = 30 * (V0 * (1 + κ / 2)) / (Real.pi ^ 2 * gs) := by
    rw [eq_div_iff (by positivity)]; linarith [hrad]
  have hg4 : g ^ 4 = 64 * Real.pi ^ 2 * κ * V0 / (N * v ^ 4) := by
    rw [eq_div_iff (by positivity)]; linarith [hloop]
  have hL : ((N * g ^ 2 * T ^ 2 / 12) / H ^ 2) ^ 2
      = N ^ 2 * g ^ 4 * T ^ 4 / (64 * (V0 * (1 + κ / 2)) ^ 2) := by
    rw [hH]; field_simp; ring
  rw [hL, hT4, hg4]
  field_simp

/-- Whatever the loop strength, `(m_T²/H²)² < 60 N/(g* v⁴)` at the onset of the plateau: the pull toward the
top is fast enough only for a small vacuum value `v`. -/
theorem hot_pull_lt (κ N gs v : ℝ) (hκ : 0 ≤ κ) (hN : 0 < N) (hgs : 0 < gs) (hv : 0 < v) :
    30 * κ * N / ((1 + κ / 2) * gs * v ^ 4) < 60 * N / (gs * v ^ 4) := by
  have hk : 0 < 1 + κ / 2 := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < N * gs * v ^ 4 := by positivity
  calc 30 * κ * N * (gs * v ^ 4) = 30 * κ * (N * gs * v ^ 4) := by ring
    _ < 30 * κ * (N * gs * v ^ 4) + 60 * (N * gs * v ^ 4) := by linarith
    _ = 60 * N * ((1 + κ / 2) * gs * v ^ 4) := by ring

/-- The loop-quantum angle reproduces the effective Friedmann equation. -/
theorem lqc_angle_friedmann (ρc θ : ℝ) (hρ : 0 < ρc) :
    (Real.sqrt (ρc / 3) * Real.sin θ * Real.cos θ) ^ 2
      = (ρc * Real.sin θ ^ 2 / 3) * (1 - ρc * Real.sin θ ^ 2 / ρc) := by
  have h3 : Real.sqrt (ρc / 3) ^ 2 = ρc / 3 := Real.sq_sqrt (by positivity)
  have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by rw [← Real.sin_sq_add_cos_sq θ]; ring
  have hne : ρc ≠ 0 := hρ.ne'
  rw [mul_pow, mul_pow, h3, hc]
  field_simp

/-- The angle equation `θ' = -(√3/(2√ρc))(ρ + p)` is energy conservation `ρ' = -3H(ρ + p)` for
`ρ = ρc sin²θ`, `H = √(ρc/3) sin θ cos θ`. -/
theorem lqc_angle_conservation (θ : ℝ → ℝ) (ρc0 t θd p : ℝ) (hρ : 0 < ρc0)
    (hθ : HasDerivAt θ θd t)
    (hθd : θd = -(Real.sqrt 3 / (2 * Real.sqrt ρc0)) * (ρc0 * Real.sin (θ t) ^ 2 + p)) :
    HasDerivAt (fun s => ρc0 * Real.sin (θ s) ^ 2)
      (-3 * (Real.sqrt (ρc0 / 3) * Real.sin (θ t) * Real.cos (θ t)) * (ρc0 * Real.sin (θ t) ^ 2 + p)) t := by
  have hs : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * θd) t := (Real.hasDerivAt_sin (θ t)).comp t hθ
  have h2 := (hs.pow 2).const_mul ρc0
  convert h2 using 1
  rw [hθd]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqr : Real.sqrt ρc0 ^ 2 = ρc0 := Real.sq_sqrt hρ.le
  have hpos : 0 < Real.sqrt ρc0 := Real.sqrt_pos.mpr hρ
  have hd : Real.sqrt (ρc0 / 3) = Real.sqrt ρc0 / Real.sqrt 3 := Real.sqrt_div' ρc0 (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := by positivity
  rw [hd]
  field_simp
  norm_num
  rw [hsqr]
  ring

/-- At the bounce, `θ = π/2`: the density is `ρc`, `H = 0`, and `H' = √(ρc/3) cos 2θ · θ'` equals
`(ρ + p)/2 > 0`. -/
theorem lqc_angle_bounce_rate (ρc p : ℝ) (hρ : 0 < ρc) :
    ρc * Real.sin (Real.pi / 2) ^ 2 = ρc ∧
    Real.sqrt (ρc / 3) * Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2) = 0 ∧
    Real.sqrt (ρc / 3) * Real.cos (2 * (Real.pi / 2)) * (-(Real.sqrt 3 / (2 * Real.sqrt ρc)) * (ρc + p))
      = (ρc + p) / 2 := by
  refine ⟨by simp [Real.sin_pi_div_two], by simp [Real.cos_pi_div_two], ?_⟩
  have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [h2, Real.cos_pi]
  have hd : Real.sqrt (ρc / 3) = Real.sqrt ρc / Real.sqrt 3 := Real.sqrt_div' ρc (by norm_num)
  have hpos : 0 < Real.sqrt ρc := Real.sqrt_pos.mpr hρ
  have h3pos : 0 < Real.sqrt 3 := by positivity
  rw [hd]
  field_simp

/-- **The start is a floor, not a tuned value.** The slow-roll e-fold count of the plateau,
`N(φ) = (3/4)(e^{aφ} - aφ)` up to a constant (`a = √(2/3)`), increases strictly with the starting value,
so every start above the minimum needed gives at least that much inflation. -/
theorem efolds_strictMonoOn (a : ℝ) (ha : 0 < a) :
    StrictMonoOn (fun φ => 3 / 4 * (Real.exp (a * φ) - a * φ)) (Ici 0) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun φ => 3 / 4 * (Real.exp (a * φ) - a * φ))
      (3 / 4 * (Real.exp (a * x) * a - a)) x := by
    intro x
    have h1 : HasDerivAt (fun φ => a * φ) a x := by simpa using (hasDerivAt_id x).const_mul a
    have h2 := (h1.exp).sub h1
    simpa using h2.const_mul (3 / 4 : ℝ)
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact fun x _ => (hd x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have hx' : (0 : ℝ) < x := hx
    have h0 : Real.exp 0 < Real.exp (a * x) := Real.exp_lt_exp.mpr (by positivity)
    rw [Real.exp_zero] at h0
    nlinarith [mul_pos ha (sub_pos.mpr h0)]

end CircularTime.InflationStart
