import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries

/-!
# The circular-time vacuum is a genuine state (paper, Theorem 1)

On Minkowski space with time identified, `(t, x) ∼ (t + T, x)`, the image-sum two-point
function is `W_T(f̄, f) = Σₙ ⟨ψ, U(nT) ψ⟩` with `ψ = φ(f)Ω` and `U` the time translation.
Writing the spectral measure of `ψ` as `dμ = (2π/T) r(ν) dν` in units of the fundamental
frequency (`ν = ωT/2π`), one has `⟨ψ, U(nT)ψ⟩ = (2π/T) 𝓕 r (n)` with Mathlib's convention
`𝓕 r (ξ) = ∫ e^{-2πixξ} r(x) dx`.

Formalized here:
* `image_sum_physical`, `image_sum_physical_nonneg` : in physical frequency units,
  `Σₙ ∫ ρ(ω) e^{-iωnT} dω = (2π/T) Σ_m ρ(2πm/T)`, real and non-negative (Eq. (shell) of the paper,
  for a spectral density `ρ` satisfying the stated regularity hypotheses).
* `image_sum_eq_shell_sum` / `image_sum_nonneg` : by Poisson summation the image sum equals
  `(2π/T) Σ_m r(m)` — the spectral density sampled on the frequency shells `ω_m = 2πm/T` —
  a sum of non-negative numbers. This is the analytic core of Theorem 1(a) (positivity).
* `image_strictly_timelike`, `self_image_timelike`, `null_images_at_most_two`,
  `image_gap`, `image_gap_far`, `wightman_images_summable`, `wightman_images_uniform_bound` : the causal geometry behind
  Theorem 1(b,c) — inside a small lifted region every nonzero image separation is strictly
  timelike, uniformly away from the light cone, so the image remainder is non-singular.
* `image_terms_vanish`, `image_sum_eq_local` : F-locality from Huygens' principle. Huygens'
  principle itself (the massless commutator vanishes at timelike separation in 4D) is a
  hypothesis `hD`, not proved here.

Not formalized (standard results cited in the paper): the identification of `ρ` with the spectral
density of `φ(f)Ω` and its regularity, lift independence, Huygens' principle, the smoothness of the
image remainder's derivatives and the comparison with the Hadamard parametrix, the wave-front set, and
the construction of a quasi-free state from a positive two-point function.
-/

noncomputable section

open Real Filter Asymptotics
open scoped FourierTransform

namespace CircularTime.State

/-- **Poisson summation for the image sum.** If `r` is continuous, decays like `|x|^(-b)` with
`b > 1`, and its Fourier transform is summable over `ℤ`, then `Σₙ 𝓕 r (n) = Σ_m r(m)`. -/
theorem image_sum_eq_shell_sum {r : ℝ → ℝ} (hc : Continuous r) {b : ℝ} (hb : 1 < b)
    (hr : (fun x => (r x : ℂ)) =O[cocompact ℝ] (fun x => |x| ^ (-b)))
    (hFr : Summable fun n : ℤ => 𝓕 (fun x => (r x : ℂ)) n) :
    ∑' n : ℤ, 𝓕 (fun x => (r x : ℂ)) n = ((∑' m : ℤ, r m : ℝ) : ℂ) := by
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (f := fun x => (r x : ℂ)) (Complex.continuous_ofReal.comp hc) hb hr hFr 0
  have h1 : ∀ n : ℤ, fourier n (((0 : ℝ)) : UnitAddCircle) = 1 := by
    intro n
    rw [QuotientAddGroup.mk_zero]
    exact fourier_eval_zero n
  simp only [zero_add, h1, mul_one] at h
  rw [Complex.ofReal_tsum]
  exact h.symm

/-- **Positivity (Theorem 1(a), analytic core).** For a non-negative spectral density the image
sum `Σₙ ⟨ψ, U(nT)ψ⟩ = (2π/T) Σₙ 𝓕 r (n)` is real and non-negative. -/
theorem image_sum_nonneg {r : ℝ → ℝ} (hc : Continuous r) (hpos : ∀ x, 0 ≤ r x) {b : ℝ}
    (hb : 1 < b) (hr : (fun x => (r x : ℂ)) =O[cocompact ℝ] (fun x => |x| ^ (-b)))
    (hFr : Summable fun n : ℤ => 𝓕 (fun x => (r x : ℂ)) n) :
    0 ≤ (∑' n : ℤ, 𝓕 (fun x => (r x : ℂ)) n).re ∧
      (∑' n : ℤ, 𝓕 (fun x => (r x : ℂ)) n).im = 0 := by
  rw [image_sum_eq_shell_sum hc hb hr hFr]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  exact tsum_nonneg fun m => hpos m

/-- The same statement with the physical prefactor `2π/T > 0`. -/
theorem image_sum_nonneg_scaled {T : ℝ} (hT : 0 < T) {r : ℝ → ℝ} (hc : Continuous r)
    (hpos : ∀ x, 0 ≤ r x) {b : ℝ} (hb : 1 < b)
    (hr : (fun x => (r x : ℂ)) =O[cocompact ℝ] (fun x => |x| ^ (-b)))
    (hFr : Summable fun n : ℤ => 𝓕 (fun x => (r x : ℂ)) n) :
    0 ≤ (((2 * π / T : ℝ) : ℂ) * ∑' n : ℤ, 𝓕 (fun x => (r x : ℂ)) n).re := by
  obtain ⟨hre, him⟩ := image_sum_nonneg hc hpos hb hr hFr
  rw [Complex.re_ofReal_mul]
  have : 0 ≤ 2 * π / T := by positivity
  exact mul_nonneg this hre

/-! ## Causal geometry of the images (Theorem 1(b), 1(c)) -/

/-- Inside a lifted region whose time extent and spatial diameter are below `T/2`, every nonzero
image separation `(Δt - nT, d)` is strictly timelike: `d² < (Δt - nT)²`. -/
theorem image_strictly_timelike {T Δt d : ℝ} (hT : 0 < T) (ht : |Δt| < T / 2) (hd : |d| < T / 2)
    {n : ℤ} (hn : n ≠ 0) : d ^ 2 < (Δt - n * T) ^ 2 := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have := Int.one_le_abs hn
    exact_mod_cast this
  have h2 : T ≤ |(n : ℝ) * T| := by
    rw [abs_mul, abs_of_pos hT]
    nlinarith
  have h3 : T / 2 < |Δt - n * T| := by
    have := abs_sub_abs_le_abs_sub ((n : ℝ) * T) Δt
    rw [abs_sub_comm ((n : ℝ) * T) Δt] at this
    linarith
  have h4 : |d| < |Δt - n * T| := lt_trans hd h3
  exact sq_lt_sq.mpr h4

/-- **Sharp form for double cones.** If `|Δt| + |d| < T` — which holds for any two points of a
double cone of time extent less than `T` — every nonzero image separation is strictly timelike. -/
theorem image_strictly_timelike_sharp {T Δt d : ℝ} (hT : 0 < T) (hsum : |Δt| + |d| < T)
    {n : ℤ} (hn : n ≠ 0) : d ^ 2 < (Δt - n * T) ^ 2 := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have := Int.one_le_abs hn
    exact_mod_cast this
  have h2 : T ≤ |(n : ℝ) * T| := by
    rw [abs_mul, abs_of_pos hT]
    nlinarith
  have h3 : T - |Δt| ≤ |Δt - n * T| := by
    have := abs_sub_abs_le_abs_sub ((n : ℝ) * T) Δt
    rw [abs_sub_comm ((n : ℝ) * T) Δt] at this
    linarith
  have h4 : |d| < |Δt - n * T| := by linarith
  exact sq_lt_sq.mpr h4

/-- No event is null-related to its own image: the separation `nT e_t`, `n ≠ 0`, is timelike. -/
theorem self_image_timelike {T : ℝ} (hT : T ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    0 < ((n : ℝ) * T) ^ 2 := by
  have : (n : ℝ) * T ≠ 0 := mul_ne_zero (by exact_mod_cast hn) hT
  positivity

/-- For any pair of events, at most two images are null-related: `|Δt - nT| = d` forces `n` to be
one of two values. -/
theorem null_images_at_most_two {T Δt d : ℝ} (hT : T ≠ 0) (n : ℤ) (h : |Δt - n * T| = d) :
    (n : ℝ) = (Δt - d) / T ∨ (n : ℝ) = (Δt + d) / T := by
  have hd : 0 ≤ d := h ▸ abs_nonneg _
  rcases (abs_eq hd).mp h with h' | h'
  · left
    field_simp
    linarith
  · right
    field_simp
    linarith

/-- **Uniform gap from the light cone.** On the compact sub-region `|Δt|, |d| ≤ T/2 - ε`
(`0 < ε`), every nonzero image satisfies `(Δt - nT)² - d² ≥ ε T |n|`. -/
theorem image_gap {T Δt d ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (ht : |Δt| ≤ T / 2 - ε)
    (hd : |d| ≤ T / 2 - ε) {n : ℤ} (hn : n ≠ 0) :
    ε * T * |(n : ℝ)| ≤ (Δt - n * T) ^ 2 - d ^ 2 := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have := Int.one_le_abs hn
    exact_mod_cast this
  set A := |Δt - n * T| with hA
  have hAlow : |(n : ℝ)| * T - |Δt| ≤ A := by
    have := abs_sub_abs_le_abs_sub ((n : ℝ) * T) Δt
    rw [abs_sub_comm ((n : ℝ) * T) Δt, abs_mul, abs_of_pos hT] at this
    linarith
  have hsq : (Δt - n * T) ^ 2 - d ^ 2 = (A - |d|) * (A + |d|) := by
    rw [hA]
    have e1 : (Δt - n * T) ^ 2 = |Δt - n * T| ^ 2 := (sq_abs _).symm
    have e2 : d ^ 2 = |d| ^ 2 := (sq_abs _).symm
    rw [e1, e2]
    ring
  rw [hsq]
  have hdn : 0 ≤ |d| := abs_nonneg d
  have hf1 : 2 * ε ≤ A - |d| := by nlinarith
  have hf2 : |(n : ℝ)| * T / 2 ≤ A + |d| := by nlinarith
  have hε2 : 0 ≤ 2 * ε := by linarith
  have hnT : 0 ≤ |(n : ℝ)| * T / 2 := by positivity
  calc ε * T * |(n : ℝ)| = (2 * ε) * (|(n : ℝ)| * T / 2) := by ring
    _ ≤ (A - |d|) * (A + |d|) := mul_le_mul hf1 hf2 hnT (by linarith)

/-- For `|n| ≥ 2` the gap grows quadratically: `(Δt - nT)² - d² ≥ n²T²/4`. -/
theorem image_gap_far {T Δt d ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (ht : |Δt| ≤ T / 2 - ε)
    (hd : |d| ≤ T / 2 - ε) {n : ℤ} (hn : 2 ≤ |n|) :
    (n : ℝ) ^ 2 * T ^ 2 / 4 ≤ (Δt - n * T) ^ 2 - d ^ 2 := by
  have h2 : (2 : ℝ) ≤ |(n : ℝ)| := by
    have : ((2 : ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast hn
    simpa using this
  set A := |Δt - n * T| with hA
  have hAlow : |(n : ℝ)| * T - |Δt| ≤ A := by
    have := abs_sub_abs_le_abs_sub ((n : ℝ) * T) Δt
    rw [abs_sub_comm ((n : ℝ) * T) Δt, abs_mul, abs_of_pos hT] at this
    linarith
  have hsq : (Δt - n * T) ^ 2 - d ^ 2 = (A - |d|) * (A + |d|) := by
    rw [hA]
    have e1 : (Δt - n * T) ^ 2 = |Δt - n * T| ^ 2 := (sq_abs _).symm
    have e2 : d ^ 2 = |d| ^ 2 := (sq_abs _).symm
    rw [e1, e2]
    ring
  rw [hsq]
  have hdn : 0 ≤ |d| := abs_nonneg d
  have hf1 : |(n : ℝ)| * T / 2 ≤ A - |d| := by nlinarith
  have hf2 : |(n : ℝ)| * T / 2 ≤ A + |d| := by nlinarith
  have hnT : 0 ≤ |(n : ℝ)| * T / 2 := by positivity
  calc (n : ℝ) ^ 2 * T ^ 2 / 4 = (|(n : ℝ)| * T / 2) * (|(n : ℝ)| * T / 2) := by
        rw [show (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 from (sq_abs _).symm]
        ring
    _ ≤ (A - |d|) * (A + |d|) := mul_le_mul hf1 hf2 hnT (by linarith)

/-- **The image remainder is absolutely summable, uniformly on the sub-region.** The image terms
of the massless Wightman function, `1/(4π²((Δt - nT)² - d²))` for `n ≠ 0`, are bounded by
`C/n²` with `C` independent of `(Δt, d)`; hence they are summable. -/
theorem wightman_images_summable {T Δt d ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (ht : |Δt| ≤ T / 2 - ε) (hd : |d| ≤ T / 2 - ε) :
    Summable fun n : ℤ =>
      if n = 0 then (0 : ℝ) else 1 / (4 * π ^ 2 * ((Δt - n * T) ^ 2 - d ^ 2)) := by
  set C : ℝ := max (1 / (ε * T)) (4 / T ^ 2) with hC
  have hεT : 0 < ε * T := by positivity
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hsum : Summable fun n : ℤ => C * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left C
  -- key inequality: n² ≤ C · ((Δt - nT)² - d²) for every n ≠ 0
  have hkey : ∀ n : ℤ, n ≠ 0 → (n : ℝ) ^ 2 ≤ C * ((Δt - n * T) ^ 2 - d ^ 2) := by
    intro n hn
    rcases lt_or_ge |n| 2 with hlt | hge
    · have hle : |n| ≤ 1 := by
        have := Int.lt_iff_add_one_le.mp hlt
        linarith
      have habs : |n| = 1 := le_antisymm hle (Int.one_le_abs hn)
      have habsR : |(n : ℝ)| = 1 := by exact_mod_cast habs
      have hn1 : (n : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, habsR]
        norm_num
      have hg := image_gap hT hε ht hd hn
      rw [habsR, mul_one] at hg
      have hCge : 1 / (ε * T) ≤ C := le_max_left _ _
      rw [hn1]
      calc (1 : ℝ) = 1 / (ε * T) * (ε * T) := by field_simp
        _ ≤ C * ((Δt - n * T) ^ 2 - d ^ 2) := mul_le_mul hCge hg hεT.le hCpos.le
    · have hg := image_gap_far hT hε ht hd hge
      have hCge : 4 / T ^ 2 ≤ C := le_max_right _ _
      have hT2 : 0 < T ^ 2 := by positivity
      calc (n : ℝ) ^ 2 = 4 / T ^ 2 * ((n : ℝ) ^ 2 * T ^ 2 / 4) := by field_simp
        _ ≤ C * ((Δt - n * T) ^ 2 - d ^ 2) := mul_le_mul hCge hg (by positivity) hCpos.le
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum
  · split_ifs with hn
    · exact le_refl 0
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hk := hkey n hn
      have hD : 0 < (Δt - n * T) ^ 2 - d ^ 2 := by
        by_contra hcon
        have : C * ((Δt - n * T) ^ 2 - d ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hCpos.le (not_lt.mp hcon)
        linarith
      positivity
  · split_ifs with hn
    · positivity
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hk := hkey n hn
      have hD : 0 < (Δt - n * T) ^ 2 - d ^ 2 := by
        by_contra hcon
        have : C * ((Δt - n * T) ^ 2 - d ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hCpos.le (not_lt.mp hcon)
        linarith
      have hpi : (1 : ℝ) ≤ 4 * π ^ 2 := by nlinarith [Real.two_le_pi]
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ C * ((Δt - n * T) ^ 2 - d ^ 2) / (n : ℝ) ^ 2 := by
        rw [le_div_iff₀ hn2]
        linarith
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (4 * π ^ 2) * (C * ((Δt - n * T) ^ 2 - d ^ 2) / (n : ℝ) ^ 2) :=
            mul_le_mul hpi h1 zero_le_one (by positivity)
        _ = C * (1 / (n : ℝ) ^ 2) * (4 * π ^ 2 * ((Δt - n * T) ^ 2 - d ^ 2)) := by
            field_simp

/-- **F-locality from Huygens' principle (Theorem 1(b)).** If a kernel `D(τ, d)` of the time
separation `τ` and spatial distance `d` vanishes at every strictly timelike separation — Huygens'
principle for the massless commutator in four dimensions, taken here as the hypothesis `hD` —
then inside a small lifted region every nonzero image term vanishes. -/
theorem image_terms_vanish (D : ℝ → ℝ → ℝ) (hD : ∀ τ d, d ^ 2 < τ ^ 2 → D τ d = 0)
    {T Δt d : ℝ} (hT : 0 < T) (ht : |Δt| < T / 2) (hd : |d| < T / 2) :
    ∀ n : ℤ, n ≠ 0 → D (Δt - n * T) d = 0 :=
  fun _ hn => hD _ _ (image_strictly_timelike hT ht hd hn)

/-- Consequently the image-summed commutator restricted to the region equals the local
(Minkowski) one: `Σₙ D(Δt - nT, d) = D(Δt, d)`. This is Kay's F-locality for the massless
field on the time-periodic cylinder. -/
theorem image_sum_eq_local (D : ℝ → ℝ → ℝ) (hD : ∀ τ d, d ^ 2 < τ ^ 2 → D τ d = 0)
    {T Δt d : ℝ} (hT : 0 < T) (ht : |Δt| < T / 2) (hd : |d| < T / 2) :
    ∑' n : ℤ, D (Δt - n * T) d = D Δt d := by
  rw [tsum_eq_single 0]
  · simp
  · exact image_terms_vanish D hD hT ht hd

/-! ## Theorem 1(a) in physical frequency units -/

section Physical
open MeasureTheory

/-- One image term in physical frequency units equals `2π/T` times the Fourier transform of the
rescaled spectral density `ν ↦ ρ(2πν/T)` at the integer `n`. -/
theorem image_term_rescale {T : ℝ} (hT : 0 < T) (ρ : ℝ → ℝ) (n : ℤ) :
    ∫ ω : ℝ, Complex.exp (-(↑(ω * (n * T)) * Complex.I)) * (ρ ω : ℂ)
      = ((2 * π / T : ℝ) : ℂ) * 𝓕 (fun ν : ℝ => (ρ (2 * π / T * ν) : ℂ)) n := by
  set a : ℝ := 2 * π / T with ha
  have ha0 : 0 < a := by positivity
  set g : ℝ → ℂ := fun ω => Complex.exp (-(↑(ω * (n * T)) * Complex.I)) * (ρ ω : ℂ) with hg
  have hsub := MeasureTheory.Measure.integral_comp_mul_left g a
  rw [abs_of_pos (inv_pos.mpr ha0)] at hsub
  -- ∫ g = a • ∫ g(a ν)
  have h1 : ∫ ω : ℝ, g ω = (a : ℂ) * ∫ ν : ℝ, g (a * ν) := by
    rw [hsub, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha0.ne',
      Complex.ofReal_one, one_mul]
  change ∫ ω : ℝ, g ω = _
  rw [h1, Real.fourier_real_eq]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with ν
  simp only [hg, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 1
  rw [ha]
  congr 1
  push_cast
  have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

/-- **Theorem 1(a) in physical units.** For a continuous non-negative spectral density `ρ(ω)` whose
rescaled form satisfies the hypotheses of Poisson summation,
`Σₙ ∫ ρ(ω) e^{-iωnT} dω = (2π/T) Σ_m ρ(2πm/T)` — real and non-negative. -/
theorem image_sum_physical {T : ℝ} (hT : 0 < T) {ρ : ℝ → ℝ} (hc : Continuous ρ) {b : ℝ}
    (hb : 1 < b)
    (hdecay : (fun ν : ℝ => (ρ (2 * π / T * ν) : ℂ)) =O[cocompact ℝ] (fun x => |x| ^ (-b)))
    (hsum : Summable fun n : ℤ => 𝓕 (fun ν : ℝ => (ρ (2 * π / T * ν) : ℂ)) n) :
    ∑' n : ℤ, ∫ ω : ℝ, Complex.exp (-(↑(ω * (n * T)) * Complex.I)) * (ρ ω : ℂ)
      = ((2 * π / T * ∑' m : ℤ, ρ (2 * π * m / T) : ℝ) : ℂ) := by
  have hr : Continuous fun ν : ℝ => ρ (2 * π / T * ν) := hc.comp (continuous_const.mul continuous_id)
  simp_rw [image_term_rescale hT ρ]
  rw [tsum_mul_left, image_sum_eq_shell_sum hr hb hdecay hsum]
  push_cast
  congr 2
  funext m
  congr 2
  field_simp

theorem image_sum_physical_nonneg {T : ℝ} (hT : 0 < T) {ρ : ℝ → ℝ} (hc : Continuous ρ)
    (hpos : ∀ ω, 0 ≤ ρ ω) {b : ℝ} (hb : 1 < b)
    (hdecay : (fun ν : ℝ => (ρ (2 * π / T * ν) : ℂ)) =O[cocompact ℝ] (fun x => |x| ^ (-b)))
    (hsum : Summable fun n : ℤ => 𝓕 (fun ν : ℝ => (ρ (2 * π / T * ν) : ℂ)) n) :
    0 ≤ (∑' n : ℤ, ∫ ω : ℝ, Complex.exp (-(↑(ω * (n * T)) * Complex.I)) * (ρ ω : ℂ)).re ∧
      (∑' n : ℤ, ∫ ω : ℝ, Complex.exp (-(↑(ω * (n * T)) * Complex.I)) * (ρ ω : ℂ)).im = 0 := by
  rw [image_sum_physical hT hc hb hdecay hsum, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  exact mul_nonneg (by positivity) (tsum_nonneg fun m => hpos _)

end Physical

/-- **Uniform bound** behind Theorem 1(b): on the compact sub-region `|Δt|, |d| ≤ T/2 - ε` every
nonzero image term of the massless Wightman function is bounded by `C/n²`, with `C` independent of
`(Δt, d)`; the image remainder therefore converges absolutely and uniformly. -/
theorem wightman_images_uniform_bound {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Δt d : ℝ, |Δt| ≤ T / 2 - ε → |d| ≤ T / 2 - ε → ∀ n : ℤ, n ≠ 0 →
      |1 / (4 * π ^ 2 * ((Δt - n * T) ^ 2 - d ^ 2))| ≤ C / (n : ℝ) ^ 2 := by
  refine ⟨max (1 / (ε * T)) (4 / T ^ 2), lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro Δt d ht hd n hn
  set C : ℝ := max (1 / (ε * T)) (4 / T ^ 2) with hC
  have hεT : 0 < ε * T := by positivity
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hkey : (n : ℝ) ^ 2 ≤ C * ((Δt - n * T) ^ 2 - d ^ 2) := by
    rcases lt_or_ge |n| 2 with hlt | hge
    · have hle : |n| ≤ 1 := by
        have := Int.lt_iff_add_one_le.mp hlt
        linarith
      have habs : |n| = 1 := le_antisymm hle (Int.one_le_abs hn)
      have habsR : |(n : ℝ)| = 1 := by exact_mod_cast habs
      have hn1 : (n : ℝ) ^ 2 = 1 := by
        rw [← sq_abs, habsR]
        norm_num
      have hg := image_gap hT hε ht hd hn
      rw [habsR, mul_one] at hg
      have hCge : 1 / (ε * T) ≤ C := le_max_left _ _
      rw [hn1]
      calc (1 : ℝ) = 1 / (ε * T) * (ε * T) := by field_simp
        _ ≤ C * ((Δt - n * T) ^ 2 - d ^ 2) := mul_le_mul hCge hg hεT.le hCpos.le
    · have hg := image_gap_far hT hε ht hd hge
      have hCge : 4 / T ^ 2 ≤ C := le_max_right _ _
      calc (n : ℝ) ^ 2 = 4 / T ^ 2 * ((n : ℝ) ^ 2 * T ^ 2 / 4) := by field_simp
        _ ≤ C * ((Δt - n * T) ^ 2 - d ^ 2) := mul_le_mul hCge hg (by positivity) hCpos.le
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hD : 0 < (Δt - n * T) ^ 2 - d ^ 2 := by
    by_contra hcon
    have : C * ((Δt - n * T) ^ 2 - d ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hCpos.le (not_lt.mp hcon)
    linarith
  have hpi : (1 : ℝ) ≤ 4 * π ^ 2 := by nlinarith [Real.two_le_pi]
  rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) hn2, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hpi (le_of_lt hD)]


/-- **F-locality on double cones** (Theorem 1(b) as stated in the paper): if `|Δt| + |d| < T`, every
nonzero image term of a kernel vanishing at strictly timelike separations (Huygens) vanishes. -/
theorem image_terms_vanish_sharp (D : ℝ → ℝ → ℝ) (hD : ∀ τ d, d ^ 2 < τ ^ 2 → D τ d = 0)
    {T Δt d : ℝ} (hT : 0 < T) (hsum : |Δt| + |d| < T) :
    ∀ n : ℤ, n ≠ 0 → D (Δt - n * T) d = 0 :=
  fun _ hn => hD _ _ (image_strictly_timelike_sharp hT hsum hn)

/-- Consequently, on a double cone of time extent below `T` the image-summed commutator equals the
local one: `Σₙ D(Δt - nT, d) = D(Δt, d)`. -/
theorem image_sum_eq_local_sharp (D : ℝ → ℝ → ℝ) (hD : ∀ τ d, d ^ 2 < τ ^ 2 → D τ d = 0)
    {T Δt d : ℝ} (hT : 0 < T) (hsum : |Δt| + |d| < T) :
    ∑' n : ℤ, D (Δt - n * T) d = D Δt d := by
  rw [tsum_eq_single 0]
  · simp
  · exact image_terms_vanish_sharp D hD hT hsum

end CircularTime.State
