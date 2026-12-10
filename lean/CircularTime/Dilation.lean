import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import CircularTime.Recurrence
import CircularTime.Seam

/-!
# The dilated chain: what crosses, the stretching law, and entropy by dilution

Corrections and extensions to the cosmological half of the paper.

* The crossover hands the next aeon the radiation that *reaches* future infinity. If the radiation
  constant (`ρ a⁴`, conformal radiation energy per comoving volume) is `m_b` at the bang and `m_Σ` at
  the crossover, identical aeons are related by a comoving dilation `λ` with `λ⁴ = m_Σ / m_b`. The
  earlier statement `α = 1` (`Seam.alpha_eq_one`) is the special case `m_Σ = m_b`.
* Under the reciprocal map a late component with equation of state `w` reappears at the next bang
  with `w' = -2/3 - w`.
* The scalar that crosses is the curvature perturbation on slices of uniform conformal radiation
  density; the reciprocal hypothesis selects the bridging frame in which that density is uniform.
* Chains with dilation: deterministic inheritance still carries no perturbations, a red tilt
  contradicts it outright, and the stationary spectrum with fresh noise is an explicit sum.
* Entropy: thermal entropy per own comoving cell recurs under the dilation; the entropy of a fixed
  bundle of world lines grows every aeon and stays positive toward the past.

Physical inputs (Tod's map, energy conservation, the separate-universe Friedmann equation, the lap
model of the perturbations) enter as explicit hypotheses; Lean checks that the conclusions follow.

Aeon map and dilation:
* `check_radiation_eq_late`, `dilation_law`, `dilation_eq_one_iff`, `dilation_gt_one`,
  `conversion_floor`, `dilation_floor`.

The `w`-duality and slow decay:
* `w_dual_term`, `w_dual_exponent`, `w_dual_involution`, `bang_radiation_iff`,
  `decay_radiation_hasDerivAt`, `decay_radiation_zero`, `slow_decay_unbounded`,
  `fast_decay_tendsto`.

What crosses (separate-universe algebra):
* `check_friedmann_iff`, `metric_on_uniform_density`, `zeta_check`, `zeta_frame_invariant`,
  `reciprocal_iff`, `reciprocal_frame_density`.

Chains with dilation:
* `dilated_iterate`, `dilated_deterministic_trivial`, `dilated_chain_unique`,
  `dilated_chain_tsum`, `red_tilt_excludes`, `dilated_required_noise`.

Entropy:
* `thermal_entropy_dilation`, `entropy_recurs`, `arriving_entropy_le_thermal`,
  `ancestral_entropy_pos`, `ancestral_entropy_strictMono`, `ancestral_entropy_tendsto_zero`.

Inflation after the bounce:
* `reheated_radiation`, `total_dilation`.

Added after the second review round:
* Tod's continuation and the sign of an image: `tod_continuation_term`, `dust_image_negative`.
* What the crossover needs from dark energy: `conformal_factor_deriv`, `simple_zero_iff`.
* The second-law floor on the dilation: `second_law_floor`.
* What a dilating chain may inherit, and the plateau of a blue source: `inheritance_bound`,
  `blue_source_plateau`.
* Endless chains of stretched aeons are stationary: `dilated_eternal_iterate`,
  `dilated_eternal_stationary`.
* The bundle's entropy grows without bound toward the future: `ancestral_entropy_tendsto_atTop`.
* The trace-anomaly push through the loop-quantum bounce: `anomalyPrimitive_hasDerivAt`,
  `anomaly_integral`, `bounce_hubble_cubed_integral`, `anomaly_push` (half bounce), and
  `bounce_hubble_odd` (the full bounce gives no net push).
-/

open Filter Topology MeasureTheory Set

namespace CircularTime.Dilation

/-! ## The aeon map with a late radiation constant, and the dilation -/

/-- **The next bang inherits the late radiation constant.** In Tod's map the new cosmological
constant is `Λ̌ = m_Σ c⁴` and the new radiation constant is `m̌ = Λ c⁻⁴`, where `m_Σ` is the old
aeon's radiation constant *at the crossover*. Recurrence of `Λ` (`m_Σ c⁴ = Λ`) forces `m̌ = m_Σ`. -/
theorem check_radiation_eq_late (c mS Λ : ℝ) (hc : 0 < c) (h : mS * c ^ 4 = Λ) :
    Λ * (c ^ 4)⁻¹ = mS := by
  have hc4 : c ^ 4 ≠ 0 := by positivity
  rw [← h]
  field_simp

/-- **The dilation law.** A comoving dilation by `λ` rescales the radiation constant by `λ⁻⁴`.
If it brings the late constant `m_Σ` back to the bang value `m_b`, then `λ⁴ = m_Σ / m_b`. -/
theorem dilation_law (lam mS mb : ℝ) (hl : 0 < lam) (hmb : 0 < mb) (h : mS / lam ^ 4 = mb) :
    lam ^ 4 = mS / mb := by
  have hl4 : lam ^ 4 ≠ 0 := by positivity
  rw [div_eq_iff hl4] at h
  rw [h]
  field_simp

/-- **`α = 1` exactly when no net radiation is produced.** -/
theorem dilation_eq_one_iff (lam mS mb : ℝ) (hl : 0 < lam) (hmb : 0 < mb)
    (h : mS / lam ^ 4 = mb) : lam = 1 ↔ mS = mb := by
  have h4 := dilation_law lam mS mb hl hmb h
  constructor
  · intro h1
    rw [h1] at h
    simpa using h
  · intro hm
    rw [hm, div_self hmb.ne'] at h4
    exact (pow_eq_one_iff_of_nonneg hl.le (by norm_num)).mp h4

/-- Net radiation production forces a genuine stretching, `λ > 1`. -/
theorem dilation_gt_one (lam mS mb : ℝ) (hl : 0 < lam) (hmb : 0 < mb)
    (h : mS / lam ^ 4 = mb) (hgt : mb < mS) : 1 < lam := by
  have h4 := dilation_law lam mS mb hl hmb h
  by_contra hle
  rw [not_lt] at hle
  have h1 : lam ^ 4 ≤ 1 := pow_le_one₀ hl.le hle
  have h2 : 1 < mS / mb := by rw [lt_div_iff₀ hmb]; linarith
  linarith

/-- **Energy bookkeeping.** Matter of comoving energy `μ i` converted to radiation at scale factor
`a i ≥ 1` (after today, `a = 1`) adds `a i * μ i` to the radiation constant, so the late constant is
at least the bang value plus all the converted energy. -/
theorem conversion_floor {ι : Type*} (s : Finset ι) (a μ : ι → ℝ) (mb mS : ℝ)
    (ha : ∀ i ∈ s, 1 ≤ a i) (hμ : ∀ i ∈ s, 0 ≤ μ i) (h : mS = mb + ∑ i ∈ s, a i * μ i) :
    mb + ∑ i ∈ s, μ i ≤ mS := by
  rw [h]
  have : ∑ i ∈ s, μ i ≤ ∑ i ∈ s, a i * μ i :=
    Finset.sum_le_sum fun i hi => le_mul_of_one_le_left (hμ i hi) (ha i hi)
  linarith

/-- **The floor on the dilation.** With the same bookkeeping, `λ⁴ ≥ 1 + (Σ μ)/m_b`: for the observed
aeon `Σ μ / m_b = Ω_m/Ω_r`. -/
theorem dilation_floor {ι : Type*} (s : Finset ι) (a μ : ι → ℝ) (lam mb mS : ℝ)
    (hl : 0 < lam) (hmb : 0 < mb) (ha : ∀ i ∈ s, 1 ≤ a i) (hμ : ∀ i ∈ s, 0 ≤ μ i)
    (h : mS = mb + ∑ i ∈ s, a i * μ i) (hd : mS / lam ^ 4 = mb) :
    1 + (∑ i ∈ s, μ i) / mb ≤ lam ^ 4 := by
  rw [dilation_law lam mS mb hl hmb hd]
  have hfloor := conversion_floor s a μ mb mS ha hμ h
  rw [le_div_iff₀ hmb]
  have : (1 + (∑ i ∈ s, μ i) / mb) * mb = mb + ∑ i ∈ s, μ i := by field_simp
  linarith

/-! ## The `w`-duality of the reciprocal map, and slow decay -/

/-- **The `w`-duality.** A hat component `ρ̂ ∝ R^{-3(1+w)}` contributes `K R^{1-3w}` to
`(dR/dτ)²`. With `R = c⁻²/X` and `(dR/dτ)² = c⁻⁴ X⁻⁴ (dX/dτ)²` it contributes
`K c^{2+6w} X^{1-3w'}` to `(dX/dτ)²` with `w' = -2/3 - w`.

This is the *reflected* map `R̂ = c⁻²/Ř`, which fixes exponents and magnitudes. Tod's map continues
one function through the crossover, `R̂ = -c⁻²/Ř`, which in addition flips the sign of every term with
an odd power: see `tod_continuation_term` and `dust_image_negative`. -/
theorem w_dual_term (c X K w : ℝ) (hc : 0 < c) (hX : 0 < X) :
    c ^ (4 : ℝ) * X ^ (4 : ℝ) * (K * (c ^ (-2 : ℝ) / X) ^ (1 - 3 * w))
      = K * c ^ (2 + 6 * w) * X ^ (1 - 3 * (-(2 : ℝ) / 3 - w)) := by
  rw [Real.div_rpow (Real.rpow_pos_of_pos hc _).le hX.le, ← Real.rpow_mul hc.le]
  have hXp : 0 < X ^ (1 - 3 * w) := Real.rpow_pos_of_pos hX _
  have hc' : c ^ (4 : ℝ) * c ^ (-2 * (1 - 3 * w)) = c ^ (2 + 6 * w) := by
    rw [← Real.rpow_add hc]; ring_nf
  have hX' : X ^ (4 : ℝ) / X ^ (1 - 3 * w) = X ^ (1 - 3 * (-(2 : ℝ) / 3 - w)) := by
    rw [← Real.rpow_sub hX]; ring_nf
  calc c ^ (4 : ℝ) * X ^ (4 : ℝ) * (K * (c ^ (-2 * (1 - 3 * w)) / X ^ (1 - 3 * w)))
      = K * (c ^ (4 : ℝ) * c ^ (-2 * (1 - 3 * w))) * (X ^ (4 : ℝ) / X ^ (1 - 3 * w)) := by
        field_simp
    _ = K * c ^ (2 + 6 * w) * X ^ (1 - 3 * (-(2 : ℝ) / 3 - w)) := by rw [hc', hX']

/-- The exponent bookkeeping of the duality: `4 - (1 - 3w) = 1 - 3w'` with `w' = -2/3 - w`. -/
theorem w_dual_exponent (w : ℝ) : 4 - (1 - 3 * w) = 1 - 3 * (-(2 : ℝ) / 3 - w) := by ring

/-- The duality is an involution: applying it twice returns `w`. -/
theorem w_dual_involution (w : ℝ) : -(2 : ℝ) / 3 - (-(2 : ℝ) / 3 - w) = w := by ring

/-- **Only an exactly constant dark energy gives a radiation bang**: `w' = 1/3` iff `w = -1`. -/
theorem bang_radiation_iff (w : ℝ) : (-(2 : ℝ) / 3 - w = 1 / 3) ↔ w = -1 := by
  constructor <;> intro h <;> linarith

/-- Radiation made by matter decaying at rate `Γ` in the de Sitter era (`a = e^{Ht}`, comoving matter
energy normalized to 1 at `t = 0`): the radiation constant gained by time `t` is
`F t = Γ (e^{(H-Γ)t} - 1)/(H - Γ)`. It is the solution of `F' = Γ e^{(H-Γ)t}` (rate `Γ e^{-Γt}`, weight
`a = e^{Ht}`) with `F 0 = 0`. -/
theorem decay_radiation_hasDerivAt (Γ H t : ℝ) (hne : H ≠ Γ) :
    HasDerivAt (fun s : ℝ => Γ * (Real.exp ((H - Γ) * s) - 1) / (H - Γ))
      (Γ * Real.exp ((H - Γ) * t)) t := by
  have hd : H - Γ ≠ 0 := sub_ne_zero.mpr hne
  have h1 : HasDerivAt (fun s : ℝ => (H - Γ) * s) (H - Γ) t := by
    simpa using (hasDerivAt_id t).const_mul (H - Γ)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp ((H - Γ) * s))
      (Real.exp ((H - Γ) * t) * (H - Γ)) t := h1.exp
  have h3 := ((h2.sub_const 1).const_mul Γ).div_const (H - Γ)
  convert h3 using 1
  field_simp

/-- The gained radiation constant starts from zero. -/
theorem decay_radiation_zero (Γ H : ℝ) : Γ * (Real.exp ((H - Γ) * 0) - 1) / (H - Γ) = 0 := by
  simp

/-- **Slow decay never yields a clean radiation term.** If `0 < Γ < H` the gained radiation constant
grows without bound: the late decays, weighted by the scale factor, always dominate. -/
theorem slow_decay_unbounded (Γ H : ℝ) (hΓ : 0 < Γ) (hlt : Γ < H) :
    Tendsto (fun t : ℝ => Γ * (Real.exp ((H - Γ) * t) - 1) / (H - Γ)) atTop atTop := by
  have hd : 0 < H - Γ := sub_pos.mpr hlt
  have h1 : Tendsto (fun t : ℝ => (H - Γ) * t) atTop atTop :=
    tendsto_id.const_mul_atTop hd
  have h2 : Tendsto (fun t : ℝ => Real.exp ((H - Γ) * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp h1
  have h3 : Tendsto (fun t : ℝ => Real.exp ((H - Γ) * t) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) h2
  have h4 : Tendsto (fun t : ℝ => Γ / (H - Γ) * (Real.exp ((H - Γ) * t) - 1)) atTop atTop :=
    h3.const_mul_atTop (div_pos hΓ hd)
  refine h4.congr fun t => ?_
  ring

/-- **Fast decay converges.** If `Γ > H` the gained radiation constant tends to `Γ/(Γ - H)`. -/
theorem fast_decay_tendsto (Γ H : ℝ) (hgt : H < Γ) :
    Tendsto (fun t : ℝ => Γ * (Real.exp ((H - Γ) * t) - 1) / (H - Γ)) atTop
      (𝓝 (Γ / (Γ - H))) := by
  have hd : H - Γ < 0 := sub_neg.mpr hgt
  have h1 : Tendsto (fun t : ℝ => (H - Γ) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg hd
  have h2 : Tendsto (fun t : ℝ => Real.exp ((H - Γ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h1
  have h3 : Tendsto (fun t : ℝ => Γ * (Real.exp ((H - Γ) * t) - 1) / (H - Γ)) atTop
      (𝓝 (Γ * (0 - 1) / (H - Γ))) := ((h2.sub_const 1).const_mul Γ).div_const (H - Γ)
  have he : Γ * (0 - 1) / (H - Γ) = Γ / (Γ - H) := by
    have hne : H - Γ ≠ 0 := hd.ne
    have hne' : Γ - H ≠ 0 := (sub_pos.mpr hgt).ne'
    field_simp
    ring
  rwa [he] at h3

/-! ## What crosses: the separate-universe algebra -/

/-- **The check conformal factor.** With `Ω̌ = ω τ` the local Hubble rate is `∂_τΩ̌/Ω̌² = ω/(ωτ)²` and
the transmitted radiation has density `ρ_g/Ω̌⁴`. The Friedmann equation `H² = (κ/3) ρ` holds iff
`ω² = (κ/3) ρ_g`. -/
theorem check_friedmann_iff (ω τ κ ρg : ℝ) (hτ : τ ≠ 0) (hω : ω ≠ 0) :
    (ω / (ω * τ) ^ 2) ^ 2 = κ / 3 * (ρg / (ω * τ) ^ 4) ↔ ω ^ 2 = κ / 3 * ρg := by
  have h4 : (ω * τ) ^ 4 ≠ 0 := by positivity
  have h2 : (ω * τ) ^ 2 ≠ 0 := by positivity
  have hl : (ω / (ω * τ) ^ 2) ^ 2 = ω ^ 2 / (ω * τ) ^ 4 := by
    rw [div_pow, ← pow_mul]
  have hr : κ / 3 * (ρg / (ω * τ) ^ 4) = (κ / 3 * ρg) / (ω * τ) ^ 4 := by ring
  rw [hl, hr, div_left_inj' h4]

/-- On the slice of constant proper time `t = ω τ²/2` (a slice of uniform density) the conformal
factor squared is `2 t ω`. -/
theorem metric_on_uniform_density (ω τ : ℝ) : (ω * τ) ^ 2 = 2 * (ω * τ ^ 2 / 2) * ω := by ring

/-- **The transmitted curvature perturbation.** On a uniform-density slice the check 3-metric is
`2 t ω e^{2ζ_a} δ_ij` with `ω = √(κ ρ_g/3)`, so its curvature perturbation is
`ζ_a + (1/4) log ρ_g` up to a constant: the curvature perturbation on slices of uniform conformal
radiation density. -/
theorem zeta_check (ζa t κ ρg : ℝ) (ht : 0 < t) (hκ : 0 < κ) (hρ : 0 < ρg) :
    (1 / 2) * Real.log (2 * t * Real.sqrt (κ / 3 * ρg) * Real.exp (2 * ζa))
      = ζa + (1 / 4) * Real.log ρg + ((1 / 2) * Real.log (2 * t) + (1 / 4) * Real.log (κ / 3)) := by
  have h3 : 0 < κ / 3 := by positivity
  have hs : 0 < Real.sqrt (κ / 3 * ρg) := Real.sqrt_pos.mpr (mul_pos h3 hρ)
  have h2t : 0 < 2 * t := by positivity
  rw [Real.log_mul (mul_pos h2t hs).ne' (Real.exp_pos _).ne', Real.log_mul h2t.ne' hs.ne',
    Real.log_exp, Real.log_sqrt (mul_pos h3 hρ).le, Real.log_mul h3.ne' hρ.ne']
  ring

/-- **Frame invariance.** Changing the bridging frame by a factor `ϑ` sends `ζ_a ↦ ζ_a + log ϑ` and
`ρ_g ↦ ρ_g/ϑ⁴`; the combination `ζ_a + (1/4) log ρ_g` does not change. -/
theorem zeta_frame_invariant (ζa ρg ϑ : ℝ) (hρ : 0 < ρg) (hϑ : 0 < ϑ) :
    (ζa + Real.log ϑ) + (1 / 4) * Real.log (ρg / ϑ ^ 4) = ζa + (1 / 4) * Real.log ρg := by
  have h4 : (0 : ℝ) < ϑ ^ 4 := by positivity
  rw [Real.log_div hρ.ne' h4.ne', Real.log_pow]
  push_cast
  ring

/-- **The reciprocal hypothesis fixes the frame.** With `Ω̂ = -1/(Hτ)` on the de Sitter side and
`Ω̌ = ω τ` on the bang side, `Ω̂ Ω̌ = -1` holds iff `ω = H`. -/
theorem reciprocal_iff (H ω τ : ℝ) (hH : H ≠ 0) (hτ : τ ≠ 0) :
    -1 / (H * τ) * (ω * τ) = -1 ↔ ω = H := by
  have hHτ : H * τ ≠ 0 := mul_ne_zero hH hτ
  constructor
  · intro h
    have h1 : -1 / (H * τ) * (ω * τ) = -(ω / H) := by field_simp
    rw [h1] at h
    have h2 : ω / H = 1 := by linarith
    exact (div_eq_one_iff_eq hH).mp h2
  · intro h
    rw [h]
    field_simp

/-- In that frame the conformal radiation density equals the vacuum density: `κ ρ_g = Λ`. -/
theorem reciprocal_frame_density (ω H κ ρg Λ : ℝ) (h1 : ω ^ 2 = κ / 3 * ρg) (h2 : H ^ 2 = Λ / 3)
    (h : ω = H) : κ * ρg = Λ := by
  rw [h] at h1
  linarith

/-! ## Chains with dilation -/

/-- **Unrolling the dilated lap.** If `P k = t (λk) P (λk) + N k` for every `k`, then after `J`
steps `P k` is the partial sum of inherited noise plus the product of transfers times `P (λᴶ k)`. -/
theorem dilated_iterate (P t N : ℝ → ℝ) (lam : ℝ)
    (h : ∀ k, P k = t (lam * k) * P (lam * k) + N k) (J : ℕ) (k : ℝ) :
    P k = (∑ j ∈ Finset.range J, (∏ i ∈ Finset.range j, t (lam ^ (i + 1) * k)) * N (lam ^ j * k))
      + (∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)) * P (lam ^ J * k) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ih, h (lam ^ J * k)]
    have e : lam * (lam ^ J * k) = lam ^ (J + 1) * k := by ring
    rw [e]
    ring

/-- **Deterministic chains with dilation carry nothing.** If `P k = t (λk) P (λk)` for every `k`,
`P` is bounded on the scales `k, λk, λ²k, …`, and the transfers along them multiply to zero
(inheritance is cut off on small scales), then `P k = 0`. Only boundedness along that orbit is
assumed, so spectra that grow toward `k → 0`, like the observed red one, are covered. -/
theorem dilated_deterministic_trivial (P t : ℝ → ℝ) (lam : ℝ)
    (h : ∀ k, P k = t (lam * k) * P (lam * k)) (k : ℝ)
    (hB : ∃ B, ∀ J : ℕ, |P (lam ^ J * k)| ≤ B)
    (hprod : Tendsto (fun J : ℕ => ∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)) atTop (𝓝 0)) :
    P k = 0 := by
  obtain ⟨B, hB⟩ := hB
  have hit := dilated_iterate P t (fun _ => 0) lam (by intro k; simp [h k])
  have hbound : ∀ J : ℕ, |P k| ≤ |∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)| * B := by
    intro J
    have := hit J k
    simp only [mul_zero, Finset.sum_const_zero, zero_add] at this
    rw [this, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  have hlim : Tendsto (fun J : ℕ => |∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)| * B) atTop
      (𝓝 0) := by
    have := (hprod.abs).mul_const B
    simpa using this
  have : |P k| ≤ 0 := ge_of_tendsto' hlim hbound
  exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))

/-- **Uniqueness of the stationary spectrum with dilation.** Two bounded solutions of the same
dilated lap equation (bounded on `k, λk, λ²k, …`) agree wherever the transfers along those scales
multiply to zero. -/
theorem dilated_chain_unique (P Q t N : ℝ → ℝ) (lam : ℝ)
    (hP : ∀ k, P k = t (lam * k) * P (lam * k) + N k)
    (hQ : ∀ k, Q k = t (lam * k) * Q (lam * k) + N k)
    (k : ℝ) (hBP : ∃ B, ∀ J : ℕ, |P (lam ^ J * k)| ≤ B)
    (hBQ : ∃ B, ∀ J : ℕ, |Q (lam ^ J * k)| ≤ B)
    (hprod : Tendsto (fun J : ℕ => ∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)) atTop (𝓝 0)) :
    P k = Q k := by
  have hD : ∀ k, (fun k => P k - Q k) k
      = t (lam * k) * (fun k => P k - Q k) (lam * k) := by
    intro k
    simp only
    rw [hP k, hQ k]
    ring
  obtain ⟨B1, hB1⟩ := hBP
  obtain ⟨B2, hB2⟩ := hBQ
  have hB : ∃ B, ∀ J : ℕ, |(fun k => P k - Q k) (lam ^ J * k)| ≤ B :=
    ⟨B1 + B2, fun J => (abs_sub _ _).trans (add_le_add (hB1 J) (hB2 J))⟩
  have h0 : P k - Q k = 0 :=
    dilated_deterministic_trivial (fun k => P k - Q k) t lam hD k hB hprod
  linarith

/-- **The stationary spectrum with dilation is the sum of inherited noise.** For a bounded solution
of `P k = t (λk) P (λk) + N k` (bounded on `k, λk, λ²k, …`), where the transfers multiply to zero
and the series converges,
`P k = Σ_j (Π_{i<j} t (λ^{i+1} k)) N (λʲ k)`. -/
theorem dilated_chain_tsum (P t N : ℝ → ℝ) (lam : ℝ)
    (h : ∀ k, P k = t (lam * k) * P (lam * k) + N k) (k : ℝ)
    (hB : ∃ B, ∀ J : ℕ, |P (lam ^ J * k)| ≤ B)
    (hprod : Tendsto (fun J : ℕ => ∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)) atTop (𝓝 0))
    (hsum : Summable fun j : ℕ =>
      (∏ i ∈ Finset.range j, t (lam ^ (i + 1) * k)) * N (lam ^ j * k)) :
    P k = ∑' j : ℕ, (∏ i ∈ Finset.range j, t (lam ^ (i + 1) * k)) * N (lam ^ j * k) := by
  obtain ⟨B, hB⟩ := hB
  have h1 := hsum.hasSum.tendsto_sum_nat
  have hrem : Tendsto (fun J : ℕ =>
      (∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)) * P (lam ^ J * k)) atTop (𝓝 0) := by
    apply squeeze_zero_norm
      (a := fun J : ℕ => |∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)| * B)
    · intro J
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
    · have := (hprod.abs).mul_const B
      simpa using this
  have h2 := h1.add hrem
  rw [add_zero] at h2
  have h3 : Tendsto (fun _ : ℕ => P k) atTop
      (𝓝 (∑' j : ℕ, (∏ i ∈ Finset.range j, t (lam ^ (i + 1) * k)) * N (lam ^ j * k))) :=
    h2.congr fun J => (dilated_iterate P t N lam h J k).symm
  exact tendsto_nhds_unique tendsto_const_nhds h3

/-- **A red tilt contradicts deterministic inheritance with dilation.** If the power at the smaller
scale `λk` is below the power at `k` (a red spectrum) and the transfer does not amplify (`t ≤ 1`),
the deterministic relation `P(k) = t P(λk)` is impossible. -/
theorem red_tilt_excludes (Pk Plk t : ℝ) (ht1 : t ≤ 1) (hpos : 0 ≤ Plk) (hred : Plk < Pk)
    (h : Pk = t * Plk) : False := by
  have : t * Plk ≤ Plk := mul_le_of_le_one_left hpos ht1
  linarith

/-- The fresh noise the data require of a dilated chain: `N(k) = P(k) - t(λk) P(λk)`. -/
theorem dilated_required_noise (Pk Plk t N : ℝ) : Pk = t * Plk + N ↔ N = Pk - t * Plk := by
  constructor <;> intro h <;> linarith

/-! ## Entropy: dilution, not removal -/

/-- Thermal radiation entropy per comoving cell scales as `m^{3/4}`; a radiation constant larger by
`λ⁴` carries `λ³` times the entropy. -/
theorem thermal_entropy_dilation (lam m : ℝ) (hl : 0 < lam) (hm : 0 < m) :
    (lam ^ 4 * m) ^ ((3 : ℝ) / 4) = lam ^ 3 * m ^ ((3 : ℝ) / 4) := by
  have h4 : (0 : ℝ) ≤ lam ^ 4 := by positivity
  rw [Real.mul_rpow h4 hm.le]
  congr 1
  rw [← Real.rpow_natCast lam 4, ← Real.rpow_mul hl.le, ← Real.rpow_natCast lam 3]
  norm_num

/-- **Entropy per own comoving cell recurs.** A cell of the next aeon is `λ³` times smaller in the old
aeon's coordinates, so the thermal entropy per own cell returns to the bang value. -/
theorem entropy_recurs (lam mb : ℝ) (hl : 0 < lam) (hmb : 0 < mb) :
    (lam ^ 4 * mb) ^ ((3 : ℝ) / 4) / lam ^ 3 = mb ^ ((3 : ℝ) / 4) := by
  rw [thermal_entropy_dilation lam mb hl hmb]
  have : lam ^ 3 ≠ 0 := by positivity
  field_simp

/-- **Thermalization can only raise the entropy to the bang value.** If the radiation arriving at the
crossover carries at most the thermal entropy for its energy (`s_Σ ≤ c m_Σ^{3/4}`), the entropy
arriving per own cell of the next aeon is at most the thermal bang value `c m_b^{3/4}`. -/
theorem arriving_entropy_le_thermal (lam mb sS c : ℝ) (hl : 0 < lam) (hmb : 0 < mb)
    (hs : sS ≤ c * (lam ^ 4 * mb) ^ ((3 : ℝ) / 4)) : sS / lam ^ 3 ≤ c * mb ^ ((3 : ℝ) / 4) := by
  rw [thermal_entropy_dilation lam mb hl hmb] at hs
  have h3 : (0 : ℝ) < lam ^ 3 := by positivity
  rw [div_le_iff₀ h3]
  calc sS ≤ c * (lam ^ 3 * mb ^ ((3 : ℝ) / 4)) := hs
    _ = c * mb ^ ((3 : ℝ) / 4) * lam ^ 3 := by ring

/-- **Entropy stays positive toward the past.** If the entropy of a fixed bundle of world lines grows
by a factor `g > 0` every aeon, it is positive in every aeon, however far back. -/
theorem ancestral_entropy_pos (S : ℤ → ℝ) (g : ℝ) (hg : 0 < g)
    (h : ∀ n : ℤ, S (n + 1) = g * S n) (h0 : 0 < S 0) (n : ℤ) : 0 < S n := by
  rcases le_total 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have := Recurrence.shift_mul h 0 k
    rw [zero_add] at this
    rw [this]
    positivity
  · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn
    have := Recurrence.shift_mul h (-(k : ℤ)) k
    rw [neg_add_cancel] at this
    rw [this] at h0
    exact pos_of_mul_pos_right h0 (pow_pos hg k).le

/-- The entropy of a fixed bundle of world lines increases from each aeon to the next when `g > 1`. -/
theorem ancestral_entropy_strictMono (S : ℤ → ℝ) (g : ℝ) (hg : 1 < g)
    (h : ∀ n : ℤ, S (n + 1) = g * S n) (h0 : 0 < S 0) (n : ℤ) : S n < S (n + 1) := by
  have hpos := ancestral_entropy_pos S g (by linarith) h h0 n
  rw [h n]
  nlinarith

/-- **Toward the past the entropy tends to zero, not to minus infinity.** -/
theorem ancestral_entropy_tendsto_zero (S : ℤ → ℝ) (g : ℝ) (hg : 1 < g)
    (h : ∀ n : ℤ, S (n + 1) = g * S n) :
    Tendsto (fun k : ℕ => S (-(k : ℤ))) atTop (𝓝 0) := by
  have hg0 : 0 < g := by linarith
  have hform : ∀ k : ℕ, S (-(k : ℤ)) = S 0 * (g⁻¹) ^ k := by
    intro k
    have := Recurrence.shift_mul h (-(k : ℤ)) k
    rw [neg_add_cancel] at this
    have hgk : g ^ k ≠ 0 := by positivity
    rw [this, inv_pow]
    field_simp
  have hlim : Tendsto (fun k : ℕ => S 0 * (g⁻¹) ^ k) atTop (𝓝 (S 0 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hg0.le)
      (inv_lt_one_of_one_lt₀ hg)).const_mul _
  rw [mul_zero] at hlim
  exact hlim.congr fun k => (hform k).symm

/-! ## Inflation after the bounce -/

/-- **Reheating multiplies the radiation constant by `e^{4N}`.** If inflation starts when the
radiation has diluted to the plateau energy `V` (`V a_i⁴ = m_Σ`) and reheats to the same density
after `N` e-folds, the new radiation constant is `m_Σ e^{4N}`. -/
theorem reheated_radiation (V ai N mS : ℝ) (h : V * ai ^ 4 = mS) :
    V * (ai * Real.exp N) ^ 4 = mS * Real.exp (4 * N) := by
  have he : Real.exp N ^ 4 = Real.exp (4 * N) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [mul_pow, he, ← h]
  ring

/-- The dilation of an aeon with `N` e-folds of inflation is `λ e^N`. -/
theorem total_dilation (lam N : ℝ) : (lam * Real.exp N) ^ 4 = lam ^ 4 * Real.exp (4 * N) := by
  have he : Real.exp N ^ 4 = Real.exp (4 * N) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [mul_pow, he]


/-! ## Added after the second review round -/


/-- **Tod's continuation map, term by term, with its sign.** Write the old aeon's conformal Friedmann
function as a sum of terms `K R̂^j` (a density `∝ a^{-(4-j)}`: `j = 4` for `Λ`, `j = 0` for radiation,
`j = 1` for dust, `j = 2` for curvature, `j = -2` for kination). Continuing `R̂ = -c⁻²/Ř` through the
crossover, `c⁴ Ř⁴ K R̂^j = (-1)^j K c^{4-2j} Ř^{4-j}`: the exponent is reflected (`w' = -2/3 - w`) and an
odd `j` flips the sign. -/
theorem tod_continuation_term (c X K : ℝ) (hc : c ≠ 0) (hX : X ≠ 0) (j : ℤ) :
    c ^ (4 : ℤ) * X ^ (4 : ℤ) * (K * (-(c ^ (2 : ℤ) * X)⁻¹) ^ j)
      = (-1) ^ j * K * c ^ (4 - 2 * j) * X ^ (4 - j) := by
  have h1 : (-(c ^ (2 : ℤ) * X)⁻¹) ^ j = (-1) ^ j * (c ^ (-(2 * j)) * X ^ (-j)) := by
    rw [neg_eq_neg_one_mul, mul_zpow, inv_zpow', mul_zpow, neg_mul_eq_neg_mul, ← zpow_mul]
    ring_nf
  rw [h1, zpow_sub₀ hc, zpow_sub₀ hX, zpow_neg, zpow_neg]
  field_simp

/-- **Leftover dust reappears with negative energy.** The dust term `μ R̂` of the old aeon continues
to `-μ c² Ř³`: a `w = -2/3` component of *negative* energy density in the next aeon. -/
theorem dust_image_negative (c X μ : ℝ) (hc : 0 < c) (hX : X ≠ 0) (hμ : 0 < μ) :
    c ^ 4 * X ^ 4 * (μ * (-(1 / (c ^ 2 * X)))) = -(μ * c ^ 2) * X ^ 3 ∧ -(μ * c ^ 2) < 0 := by
  refine ⟨?_, ?_⟩
  · field_simp
  · have : 0 < μ * c ^ 2 := by positivity
    linarith

/-- **Only `w = -1` gives a simple zero.** For a late equation of state `w < -1/3` the conformal factor
`1/a` vanishes at future infinity as `x^p` with `p = 2/|1+3w|` (`x` the conformal time left); the zero
is simple, `p = 1`, only for `w = -1`. -/
theorem simple_zero_iff (w : ℝ) (hw : w < -1 / 3) : 2 / |1 + 3 * w| = 1 ↔ w = -1 := by
  have hneg : 1 + 3 * w < 0 := by linarith
  rw [abs_of_neg hneg]
  have hne : -(1 + 3 * w) ≠ 0 := by linarith
  constructor
  · intro h
    rw [div_eq_one_iff_eq hne] at h
    linarith
  · intro h
    subst h
    norm_num

/-- **The crossover needs only a positive limiting Hubble rate.** With `a' = a² H` in conformal time
the conformal factor `Ω = 1/a` has `Ω' = -H`, so it has a simple zero with nonzero (timelike) gradient
at future infinity exactly when `H` tends to a positive constant. -/
theorem conformal_factor_deriv (a : ℝ → ℝ) (H τ : ℝ) (ha : a τ ≠ 0)
    (hd : HasDerivAt a (a τ ^ 2 * H) τ) : HasDerivAt (fun s => 1 / a s) (-H) τ := by
  have h := hd.inv ha
  simp only [one_div]
  convert h using 1
  field_simp

/-- **Second-law floor on the dilation.** If the entropy reaching the crossover is at most the thermal
entropy of the radiation that carries it, `S_Σ ≤ C m_Σ^{3/4}` with `m_Σ = λ⁴ m_b`, and the next bang's
thermal entropy in the same own cell is `S_b = C m_b^{3/4}`, then `S_Σ / S_b ≤ λ³`. -/
theorem second_law_floor (lam mb SS C : ℝ) (hl : 0 < lam) (hmb : 0 < mb) (hC : 0 < C)
    (hS : SS ≤ C * (lam ^ 4 * mb) ^ ((3 : ℝ) / 4)) :
    SS / (C * mb ^ ((3 : ℝ) / 4)) ≤ lam ^ 3 := by
  rw [thermal_entropy_dilation lam mb hl hmb] at hS
  have hpos : 0 < C * mb ^ ((3 : ℝ) / 4) := by positivity
  rw [div_le_iff₀ hpos]
  calc SS ≤ C * (lam ^ 3 * mb ^ ((3 : ℝ) / 4)) := hS
    _ = lam ^ 3 * (C * mb ^ ((3 : ℝ) / 4)) := by ring

/-- **What a dilating chain may inherit.** If the stationary spectrum obeys `P(k) = t P(λk) + N`
with `N ≥ 0` and equals the observed power law `P(k) = A k^{n_s - 1}`, the inherited fraction per lap
is at most `t ≤ λ^{1 - n_s}`. -/
theorem inheritance_bound (A k lam ns t N : ℝ) (hA : 0 < A) (hk : 0 < k) (hl : 0 < lam)
    (hN : 0 ≤ N) (h : A * k ^ (ns - 1) = t * (A * (lam * k) ^ (ns - 1)) + N) :
    t ≤ lam ^ (1 - ns) := by
  have hP : 0 < A * (lam * k) ^ (ns - 1) := by positivity
  have h1 : t * (A * (lam * k) ^ (ns - 1)) ≤ A * k ^ (ns - 1) := by linarith
  have hone : lam ^ (1 - ns) * lam ^ (ns - 1) = 1 := by
    rw [← Real.rpow_add hl]; simp
  have hrat : A * k ^ (ns - 1) = lam ^ (1 - ns) * (A * (lam * k) ^ (ns - 1)) := by
    rw [Real.mul_rpow hl.le hk.le]
    calc A * k ^ (ns - 1) = (lam ^ (1 - ns) * lam ^ (ns - 1)) * (A * k ^ (ns - 1)) := by
          rw [hone, one_mul]
      _ = lam ^ (1 - ns) * (A * (lam ^ (ns - 1) * k ^ (ns - 1))) := by ring
  rw [hrat] at h1
  exact le_of_mul_le_mul_right h1 hP

/-- **A dilating chain spreads a blue source into a plateau.** With unit inheritance for the `J + 1`
laps below a sharp cut-off and a source `N(λʲk) = N(k) qʲ` (`q = λ^p`), the stationary spectrum is the
geometric sum `N(k) (q^{J+1} - 1)/(q - 1)`. -/
theorem blue_source_plateau (Nk q : ℝ) (hq : q ≠ 1) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), Nk * q ^ j = Nk * (q ^ (J + 1) - 1) / (q - 1) := by
  rw [← Finset.mul_sum, geom_sum_eq hq]
  ring

/-- Antiderivative used for the trace-anomaly push. -/
noncomputable def anomalyPrimitive (c t : ℝ) : ℝ := -1 / (2 * (c + t ^ 2)) + c / (4 * (c + t ^ 2) ^ 2)

/-- The primitive of `t³/(c + t²)³`. -/
theorem anomalyPrimitive_hasDerivAt (c t : ℝ) (hc : 0 < c) :
    HasDerivAt (anomalyPrimitive c) (t ^ 3 / (c + t ^ 2) ^ 3) t := by
  have hu : 0 < c + t ^ 2 := by positivity
  have hd : HasDerivAt (fun s : ℝ => c + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add c
  have h1 := ((hd.const_mul 2).inv (by positivity : (2 * (c + t ^ 2)) ≠ 0)).const_mul (-1)
  have h2 := ((hd.pow 2).const_mul 4).inv (by positivity : (4 * (c + t ^ 2) ^ 2) ≠ 0) |>.const_mul c
  have h := h1.add h2
  unfold anomalyPrimitive
  convert h using 1
  · ext s; simp [div_eq_mul_inv]
  · simp only [Pi.pow_apply]
    field_simp
    ring

/-- `∫₀^∞ t³/(c + t²)³ dt = 1/(4c)`. -/
theorem anomaly_integral (c : ℝ) (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t ^ 3 / (c + t ^ 2) ^ 3 = 1 / (4 * c) := by
  have hcont : ContinuousWithinAt (anomalyPrimitive c) (Ici 0) 0 :=
    (anomalyPrimitive_hasDerivAt c 0 hc).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (anomalyPrimitive c) (x ^ 3 / (c + x ^ 2) ^ 3) x :=
    fun x _ => anomalyPrimitive_hasDerivAt c x hc
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x ^ 3 / (c + x ^ 2) ^ 3 := by
    intro x hx
    have : 0 < x := hx
    positivity
  have hlim : Tendsto (anomalyPrimitive c) atTop (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => c + t ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num))
    have hinv : Tendsto (fun t : ℝ => (c + t ^ 2)⁻¹) atTop (𝓝 0) := hu.inv_tendsto_atTop
    have e : anomalyPrimitive c = fun t => -1 / 2 * (c + t ^ 2)⁻¹ + c / 4 * ((c + t ^ 2)⁻¹) ^ 2 := by
      ext t; unfold anomalyPrimitive; field_simp
    rw [e]
    have := (hinv.const_mul (-1 / 2)).add ((hinv.pow 2).const_mul (c / 4))
    simpa using this
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos hlim]
  unfold anomalyPrimitive
  field_simp
  ring


/-- **The loop-quantum bounce pushes a scalaron by a fixed amount.** On the radiation bounce
`H = t/(2(t_B² + t²))` (`Seam.HB`), `∫₀^∞ H³ dt = 1/(32 t_B²)`. -/
theorem bounce_hubble_cubed_integral (tB : ℝ) (htB : 0 < tB) :
    ∫ t in Ioi (0 : ℝ), CircularTime.Seam.HB tB t ^ 3 = 1 / (32 * tB ^ 2) := by
  have hc : 0 < tB ^ 2 := by positivity
  have e : (fun t => CircularTime.Seam.HB tB t ^ 3)
      = fun t => (1 / 8 : ℝ) * (t ^ 3 / (tB ^ 2 + t ^ 2) ^ 3) := by
    ext t
    unfold CircularTime.Seam.HB
    have : 0 < tB ^ 2 + t ^ 2 := by positivity
    field_simp
    ring
  rw [e, integral_const_mul, anomaly_integral _ hc]
  field_simp
  ring

/-- With `t_B² = 3/(4κρ_c)` the integral is `κρ_c/24`, so the trace anomaly `ρ - 3p = a E` drives
`a³φ̇ = 8 a ȧ³/(√6 M)` and a total push `Δφ = a κ ρ_c/(3√6 M)` (`35.2 a M_P` for `ρ_c = 0.41 ρ_Pl`). -/
theorem anomaly_push (aan M κ ρc tB : ℝ) (hκ : 0 < κ) (hρ : 0 < ρc)
    (htB : tB ^ 2 = 3 / (4 * κ * ρc)) :
    8 * aan / (Real.sqrt 6 * M) * (1 / (32 * tB ^ 2)) = aan * κ * ρc / (3 * Real.sqrt 6 * M) := by
  rw [htB]
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  rcases eq_or_ne M 0 with hM | hM
  · subst hM; simp
  · field_simp
    ring


/-- **An endless chain of stretched aeons, unrolled.** If aeon `n + 1` inherits `P (n+1) k =
t (λk) P n (λk) + N k`, then `J` laps back the spectrum is the sum of the fresh power of the last `J`
aeons, each carried by the transfers in between, plus the remnant of aeon `n - J`. -/
theorem dilated_eternal_iterate (P : ℤ → ℝ → ℝ) (t N : ℝ → ℝ) (lam : ℝ)
    (h : ∀ (n : ℤ) (k : ℝ), P (n + 1) k = t (lam * k) * P n (lam * k) + N k) (J : ℕ) (n : ℤ) (k : ℝ) :
    P n k = (∑ j ∈ Finset.range J, (∏ i ∈ Finset.range j, t (lam ^ (i + 1) * k)) * N (lam ^ j * k))
      + (∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)) * P (n - J) (lam ^ J * k) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hstep := h (n - (J + 1 : ℕ)) (lam ^ J * k)
    have e1 : n - (J + 1 : ℕ) + 1 = n - (J : ℕ) := by push_cast; ring
    rw [e1] at hstep
    rw [Finset.sum_range_succ, Finset.prod_range_succ, ih, hstep]
    have e : lam * (lam ^ J * k) = lam ^ (J + 1) * k := by ring
    rw [e]
    ring

/-- **Every bounded endless chain of stretched aeons is stationary.** With `n ∈ ℤ` (no first aeon),
spectra bounded on `k, λk, λ²k, …` uniformly in `n`, and transfers along those scales multiplying
to zero, every aeon carries the same
spectrum `∑ⱼ (∏_{i ≤ j} t(λⁱk)) N(λʲk)`, whatever any earlier aeon held. -/
theorem dilated_eternal_stationary (P : ℤ → ℝ → ℝ) (t N : ℝ → ℝ) (lam : ℝ)
    (h : ∀ (n : ℤ) (k : ℝ), P (n + 1) k = t (lam * k) * P n (lam * k) + N k)
    (k : ℝ) (hB : ∃ B, ∀ (n : ℤ) (J : ℕ), |P n (lam ^ J * k)| ≤ B)
    (hprod : Tendsto (fun J : ℕ => ∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)) atTop (𝓝 0))
    (hsum : Summable fun j : ℕ => (∏ i ∈ Finset.range j, t (lam ^ (i + 1) * k)) * N (lam ^ j * k))
    (n : ℤ) :
    P n k = ∑' j : ℕ, (∏ i ∈ Finset.range j, t (lam ^ (i + 1) * k)) * N (lam ^ j * k) := by
  obtain ⟨B, hB⟩ := hB
  set S : ℕ → ℝ := fun J => ∑ j ∈ Finset.range J, (∏ i ∈ Finset.range j, t (lam ^ (i + 1) * k)) * N (lam ^ j * k)
  have hS : Tendsto S atTop (𝓝 (∑' j : ℕ, (∏ i ∈ Finset.range j, t (lam ^ (i + 1) * k)) * N (lam ^ j * k))) :=
    hsum.hasSum.tendsto_sum_nat
  have hrem : Tendsto (fun J : ℕ => (∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)) * P (n - J) (lam ^ J * k))
      atTop (𝓝 0) := by
    have hb : ∀ J : ℕ, |(∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)) * P (n - J) (lam ^ J * k)|
        ≤ |∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)| * B := by
      intro J
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB _ _) (abs_nonneg _)
    have hlim : Tendsto (fun J : ℕ => |∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)| * B) atTop (𝓝 0) := by
      simpa using (hprod.abs).mul_const B
    exact squeeze_zero_norm (fun J => by rw [Real.norm_eq_abs]; exact hb J) hlim
  have hconst : Tendsto (fun J : ℕ => S J + (∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)) * P (n - J) (lam ^ J * k))
      atTop (𝓝 (P n k)) := by
    have : ∀ J : ℕ, S J + (∏ i ∈ Finset.range J, t (lam ^ (i + 1) * k)) * P (n - J) (lam ^ J * k) = P n k :=
      fun J => (dilated_eternal_iterate P t N lam h J n k).symm
    simp only [this]
    exact tendsto_const_nhds
  have hsum2 := hS.add hrem
  rw [add_zero] at hsum2
  exact tendsto_nhds_unique hconst hsum2


/-- **Toward the future the bundle's entropy grows without bound.** With `S (n+1) = g S n`, `g > 1`
and `S 0 > 0`, the entropy of a fixed bundle tends to infinity along the chain. -/
theorem ancestral_entropy_tendsto_atTop (S : ℤ → ℝ) (g : ℝ) (hg : 1 < g)
    (h : ∀ n : ℤ, S (n + 1) = g * S n) (h0 : 0 < S 0) :
    Tendsto (fun k : ℕ => S (k : ℤ)) atTop atTop := by
  have hform : ∀ k : ℕ, S (k : ℤ) = S 0 * g ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := h (k : ℤ)
      push_cast
      rw [this, ih]
      ring
  have hpow : Tendsto (fun k : ℕ => g ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hg
  have : Tendsto (fun k : ℕ => S 0 * g ^ k) atTop atTop := hpow.const_mul_atTop h0
  exact this.congr fun k => (hform k).symm

/-- **The Hubble rate of the radiation bounce is odd in time.** `H(-t) = -H(t)` for
`H = t/(2(t_B² + t²))` (`Seam.HB`), so `∫ H³ dt` over the whole bounce vanishes: a field at rest
before the bounce gets no net push from a source `∝ d(ȧ³)/dt`. -/
theorem bounce_hubble_odd (tB t : ℝ) : CircularTime.Seam.HB tB (-t) = -CircularTime.Seam.HB tB t := by
  unfold CircularTime.Seam.HB
  rw [neg_sq, neg_div]

end CircularTime.Dilation
