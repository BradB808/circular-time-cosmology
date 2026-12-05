import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Geometry of the S¹ identification (paper, Sec. 2)

The conformal period of a flat FLRW aeon is `P = ∫₀^∞ da / (a² H(a))` with
`H(a) = H₀ √(Ω_r a⁻⁴ + Ω_m a⁻³ + Ω_Λ)`, i.e. `a² H = H₀ √(Ω_r + Ω_m a + Ω_Λ a⁴)`.

* `a2H_eq`                 — the identity `a² H(a) = H₀ √(Ω_r + Ω_m a + Ω_Λ a⁴)` for `a > 0`.
* `conformal_period_tail_finite` — `Ω_Λ > 0` makes the late-time integral converge.
* `conformal_period_tail_infinite` — with `Ω_Λ = 0` (and matter) it diverges: no finite period.
* `conformal_period_head_finite` — radiation makes the early-time integral converge.
* `tail_integrable_iff`     — for `Ω_m > 0`, `Ω_Λ ≥ 0`: finite late-time conformal time iff `Ω_Λ > 0`.
  (A negative `Λ` recollapses and has no future infinity; it is outside this statement.)
* `deSitter_conformal`, `reciprocal_linear`, `linear_scale_is_radiation` — the de Sitter future
  `a = 1/(H(η∞ - η))` and its reciprocal, linear in conformal time, i.e. radiation (`ρ a⁴` constant).
* `proper_time_diverges`    — the proper time `∫ a dη` of a comoving worldline to the crossover
  diverges: no comoving observer traverses the loop in finite proper time.
-/

noncomputable section

open Real MeasureTheory Set Filter

namespace CircularTime.Geometry

/-- `a² H(a) = H₀ √(Ω_r + Ω_m a + Ω_Λ a⁴)` for `a > 0`. -/
theorem a2H_eq {H₀ Ωr Ωm ΩΛ a : ℝ} (ha : 0 < a) :
    a ^ 2 * (H₀ * √(Ωr * a⁻¹ ^ 4 + Ωm * a⁻¹ ^ 3 + ΩΛ)) = H₀ * √(Ωr + Ωm * a + ΩΛ * a ^ 4) := by
  have ha2 : 0 ≤ a ^ 2 := by positivity
  have e : Ωr + Ωm * a + ΩΛ * a ^ 4 = (a ^ 2) ^ 2 * (Ωr * a⁻¹ ^ 4 + Ωm * a⁻¹ ^ 3 + ΩΛ) := by
    field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq ha2]
  ring

/-- The integrand `1/√(Ω_r + Ω_m a + Ω_Λ a⁴)` is measurable. -/
theorem integrand_measurable (Ωr Ωm ΩΛ : ℝ) :
    Measurable fun a : ℝ => 1 / √(Ωr + Ωm * a + ΩΛ * a ^ 4) := by
  have h : Measurable fun a : ℝ => Ωr + Ωm * a + ΩΛ * a ^ 4 := by fun_prop
  exact measurable_const.div (Real.continuous_sqrt.measurable.comp h)

/-- **`Λ > 0` ⇒ finite conformal time to future infinity** (the late-time tail converges). -/
theorem conformal_period_tail_finite {Ωr Ωm ΩΛ : ℝ} (hr : 0 ≤ Ωr) (hm : 0 ≤ Ωm) (hΛ : 0 < ΩΛ) :
    IntegrableOn (fun a : ℝ => 1 / √(Ωr + Ωm * a + ΩΛ * a ^ 4)) (Ioi 1) := by
  have hint : IntegrableOn (fun a : ℝ => (1 / √ΩΛ) * a ^ (-2 : ℝ)) (Ioi 1) :=
    ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by norm_num)).const_mul _
  refine hint.mono' (integrand_measurable Ωr Ωm ΩΛ).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hsΛ : 0 < √ΩΛ := Real.sqrt_pos.mpr hΛ
  have hlow : √ΩΛ * a ^ 2 ≤ √(Ωr + Ωm * a + ΩΛ * a ^ 4) := by
    have e : √ΩΛ * a ^ 2 = √(ΩΛ * a ^ 4) := by
      rw [Real.sqrt_mul hΛ.le, show a ^ 4 = (a ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [e]
    apply Real.sqrt_le_sqrt
    have : 0 ≤ Ωm * a := by positivity
    linarith
  have hpos : 0 < √ΩΛ * a ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg ha0.le, Real.rpow_two]
  calc 1 / √(Ωr + Ωm * a + ΩΛ * a ^ 4) ≤ 1 / (√ΩΛ * a ^ 2) :=
        one_div_le_one_div_of_le hpos hlow
    _ = 1 / √ΩΛ * (a ^ 2)⁻¹ := by field_simp

/-- **Without `Λ` there is no finite period**: with `Ω_Λ = 0` and matter present the conformal time
to future infinity diverges (the integrand is bounded below by `c a^{-1/2}`). -/
theorem conformal_period_tail_infinite {Ωr Ωm : ℝ} (hr : 0 ≤ Ωr) (hm : 0 < Ωm) :
    ¬ IntegrableOn (fun a : ℝ => 1 / √(Ωr + Ωm * a + 0 * a ^ 4)) (Ioi 1) := by
  intro hf
  set c : ℝ := 1 / √(Ωr + Ωm) with hc
  have hsum : 0 < Ωr + Ωm := by linarith
  have hcpos : 0 < c := by positivity
  have hg : IntegrableOn (fun a : ℝ => c * a ^ (-(1 / 2 : ℝ))) (Ioi 1) := by
    refine hf.mono' ?_ ?_
    · exact (measurable_const.mul (measurable_id.pow_const _)).aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
      have ha0 : 0 < a := lt_trans zero_lt_one ha
      have ha1 : 1 ≤ a := le_of_lt ha
      have hrp : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha0 _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hup : Ωr + Ωm * a + 0 * a ^ 4 ≤ (Ωr + Ωm) * a := by nlinarith
      have hinner : 0 < Ωr + Ωm * a + 0 * a ^ 4 := by nlinarith
      have hsq : √(Ωr + Ωm * a + 0 * a ^ 4) ≤ √(Ωr + Ωm) * √a := by
        rw [← Real.sqrt_mul hsum.le]
        exact Real.sqrt_le_sqrt hup
      have hsqa : √a = a ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow a
      have hrpow : a ^ (-(1 / 2 : ℝ)) = (√a)⁻¹ := by
        rw [Real.rpow_neg ha0.le, hsqa]
      rw [hrpow, hc]
      have hsa : 0 < √a := Real.sqrt_pos.mpr ha0
      have hsr : 0 < √(Ωr + Ωm) := Real.sqrt_pos.mpr hsum
      have hlhs : 0 < √(Ωr + Ωm * a + 0 * a ^ 4) := Real.sqrt_pos.mpr hinner
      calc 1 / √(Ωr + Ωm) * (√a)⁻¹ = 1 / (√(Ωr + Ωm) * √a) := by field_simp
        _ ≤ 1 / √(Ωr + Ωm * a + 0 * a ^ 4) := one_div_le_one_div_of_le hlhs hsq
  have hg' : IntegrableOn (fun a : ℝ => a ^ (-(1 / 2 : ℝ))) (Ioi 1) := by
    have h3 : IntegrableOn (fun a : ℝ => c⁻¹ * (c * a ^ (-(1 / 2 : ℝ)))) (Ioi 1) :=
      hg.const_mul c⁻¹
    exact IntegrableOn.congr_fun h3 (fun a _ => inv_mul_cancel_left₀ hcpos.ne' _) measurableSet_Ioi
  have := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hg'
  norm_num at this

/-- **Radiation makes the bang end integrable**: on `(0, 1]` the integrand is bounded by `1/√Ω_r`. -/
theorem conformal_period_head_finite {Ωr Ωm ΩΛ : ℝ} (hr : 0 < Ωr) (hm : 0 ≤ Ωm) (hΛ : 0 ≤ ΩΛ) :
    IntegrableOn (fun a : ℝ => 1 / √(Ωr + Ωm * a + ΩΛ * a ^ 4)) (Ioc 0 1) := by
  have hint : IntegrableOn (fun _ : ℝ => 1 / √Ωr) (Ioc 0 1) := by
    exact integrableOn_const (by simp) (by simp)
  refine hint.mono' (integrand_measurable Ωr Ωm ΩΛ).aestronglyMeasurable ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with a ha
  have ha0 : 0 < a := ha.1
  have hsr : 0 < √Ωr := Real.sqrt_pos.mpr hr
  have hle : √Ωr ≤ √(Ωr + Ωm * a + ΩΛ * a ^ 4) := by
    apply Real.sqrt_le_sqrt
    have : 0 ≤ Ωm * a := by positivity
    have : 0 ≤ ΩΛ * a ^ 4 := by positivity
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hsr hle

/-- **The equivalence** on its physical domain (`Ω_m > 0`, `Ω_Λ ≥ 0`): the conformal time to future
infinity is finite iff `Ω_Λ > 0`. -/
theorem tail_integrable_iff {Ωr Ωm ΩΛ : ℝ} (hr : 0 ≤ Ωr) (hm : 0 < Ωm) (hΛ : 0 ≤ ΩΛ) :
    IntegrableOn (fun a : ℝ => 1 / √(Ωr + Ωm * a + ΩΛ * a ^ 4)) (Ioi 1) ↔ 0 < ΩΛ := by
  constructor
  · intro h
    rcases hΛ.lt_or_eq with h' | h'
    · exact h'
    · subst h'
      exact absurd h (conformal_period_tail_infinite hr hm)
  · intro h
    exact conformal_period_tail_finite hr hm.le h

/-! ## The de Sitter future and the reciprocal map -/

/-- The de Sitter future in conformal time, `â(η) = 1/(H(η∞ - η))`, obeys `â' = H â²`. -/
theorem deSitter_conformal {H ηinf η : ℝ} (hH : H ≠ 0) (hη : η ≠ ηinf) :
    HasDerivAt (fun η => 1 / (H * (ηinf - η))) (H * (1 / (H * (ηinf - η))) ^ 2) η := by
  have hd : HasDerivAt (fun η => H * (ηinf - η)) (H * (0 - 1)) η :=
    ((hasDerivAt_const η ηinf).sub (hasDerivAt_id η)).const_mul H
  have hne : H * (ηinf - η) ≠ 0 := mul_ne_zero hH (sub_ne_zero.mpr (Ne.symm hη))
  have h := (hasDerivAt_const η (1 : ℝ)).div hd hne
  convert h using 1
  field_simp
  ring

/-- The reciprocal map `ǎ = 1/â` turns the de Sitter future into a scale factor linear in
conformal time. -/
theorem reciprocal_linear (H ηinf η : ℝ) : 1 / (1 / (H * (ηinf - η))) = H * (ηinf - η) :=
  one_div_one_div _

/-- A scale factor linear in conformal time, `a = c (η∞ - η)`, has `a' = -c` and so, by the
conformal-time Friedmann equation `(a')² = (κ/3) ρ a⁴`, a density with `ρ a⁴` constant:
radiation. -/
theorem linear_scale_is_radiation {κ c : ℝ} (hκ : κ ≠ 0) (ρ a : ℝ)
    (hF : (-c) ^ 2 = (κ / 3) * ρ * a ^ 4) : ρ * a ^ 4 = 3 * c ^ 2 / κ := by
  field_simp
  linear_combination (-3) * hF

/-- **The proper time to the crossover diverges**: `∫ â dη` with `â = 1/(H(η∞ - η))` is not
integrable up to `η∞`. No observer traverses the loop in finite proper time. -/
theorem proper_time_diverges {H η₀ ηinf : ℝ} (hH : 0 < H) (h : η₀ < ηinf) :
    ¬ IntervalIntegrable (fun η => 1 / (H * (ηinf - η))) volume η₀ ηinf := by
  intro hint
  have e : (fun η => -H * (1 / (H * (ηinf - η)))) = fun η => (η - ηinf)⁻¹ := by
    funext η
    by_cases hη : η = ηinf
    · subst hη
      simp
    · have : ηinf - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
      have : η - ηinf ≠ 0 := sub_ne_zero.mpr hη
      field_simp
      ring
  have h2 : IntervalIntegrable (fun η => (η - ηinf)⁻¹) volume η₀ ηinf := by
    have := hint.const_mul (-H)
    rwa [e] at this
  rw [intervalIntegrable_sub_inv_iff] at h2
  rcases h2 with h2 | h2
  · linarith
  · exact h2 Set.right_mem_uIcc

end CircularTime.Geometry
