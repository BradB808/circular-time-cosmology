import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The CCC–LQC seam (paper, Sec. 4 and Appendix A)

Effective loop quantum cosmology (LQC) for a flat radiation universe, `ρ = A/a⁴`:
`H² = (κ/3) ρ (1 - ρ/ρ_c)`.

Formalized here:
* `deviation_identity`        — Eq. (deviation): LQC minus classical `(a')²` is `-(κ/3)a⁴ρ²/ρ_c`.
* `bounce_density`, `bounce_friedmann`, `hasDerivAt_bounce_scale` — Eq. (bounce): the exact
  solution `a⁴ = a_B⁴(1 + (t/t_B)²)` with `a_B⁴ = A/ρ_c`, `t_B² = 3/(4κρ_c)` solves the LQC equation.
* `velocity_law`              — `(a')² = (κA/3)(1 - (a_B/a)⁴)` in conformal time.
* `bounce_Hdot`, `superinflation_iff`, `seam_potential` — `Ḣ`, the super-inflation band
  `|t| < t_B ⇔ ρ > ρ_c/2 ⇔ Ḣ > 0`, and the tensor seam potential `a''/a = (2κ/3)a²ρ²/ρ_c`.
* `Hdot_general`              — the same `Ḣ` and `a''/a` for any LQC radiation solution.
* `seam_halfwidth`            — the proper-time half-width `t_B √(1/6ε - 1)`.
* `aeonMap_*`                 — Tod's aeon map, the invariant `mΛ` and the fixed point `c₁ = (Λ/m)^{1/4}`.
* `alpha_eq_one`, `dilation_free_without_A3`, `aeonMap_drift` — the final algebraic step of `α = 1`
  when the radiation constant is the same at the bang and at the crossover, and the drifting tower an
  open chain admits. In general the stretch is `λ⁴ = m_Σ/m_b` (`Dilation.dilation_law`).
* `late_time_rate_pos_iff`    — the LQC inequality `ρ_Λ < ρ_c` for a de Sitter future.
* `poch_ratio`, `primitive_coeff`, `hasDerivAt_primitive` — the ₂F₁(-1/4, 1/2; 3/4; x) primitive of the
  conformal-time integral reduces to a Pochhammer identity.
* `F_coeff_one`, `F_coeff_two`, `inverse_series`, `deviation_law_classical` — the deviation-law
  coefficients `1/6`, `41/504` and `-5/168`.
* `C4_eq_neg_quarter_beta`    — `C₄ = √π Γ(3/4)/Γ(1/4) = -(1/4) B(-1/4, 1/2)` (sign corrected).
-/

noncomputable section

open Real

namespace CircularTime.Seam

/-! ## Effective LQC and the exact bounce -/

/-- **Exact deviation identity** (paper, Eq. (deviation)), for any curvature `k` and density `ρ`. -/
theorem deviation_identity (κ a ρ ρc k : ℝ) (hρc : ρc ≠ 0) :
    ((κ / 3) * a ^ 4 * ρ * (1 - ρ / ρc) - k * a ^ 2) - ((κ / 3) * a ^ 4 * ρ - k * a ^ 2)
      = -(κ / 3) * a ^ 4 * ρ ^ 2 / ρc := by
  field_simp
  ring

/-- `y = a⁴` along the bounce: `y(t) = a_B⁴ (1 + (t/t_B)²)`. -/
def yB (aB tB t : ℝ) : ℝ := aB ^ 4 * (1 + (t / tB) ^ 2)

theorem yB_pos {aB tB : ℝ} (haB : aB ≠ 0) (t : ℝ) : 0 < yB aB tB t := by
  unfold yB
  positivity

theorem hasDerivAt_yB (aB tB t : ℝ) (htB : tB ≠ 0) :
    HasDerivAt (yB aB tB) (2 * aB ^ 4 * t / tB ^ 2) t := by
  have h : HasDerivAt (fun t : ℝ => aB ^ 4 + aB ^ 4 / tB ^ 2 * t ^ 2)
      (aB ^ 4 / tB ^ 2 * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (aB ^ 4 / tB ^ 2)).const_add (aB ^ 4)
    simpa using this
  have heq : yB aB tB = fun t : ℝ => aB ^ 4 + aB ^ 4 / tB ^ 2 * t ^ 2 := by
    funext t
    unfold yB
    field_simp
  rw [heq]
  convert h using 1
  field_simp

/-- Along the bounce, `ρ = A/a⁴ = ρ_c / (1 + (t/t_B)²)`. -/
theorem bounce_density {A ρc aB tB : ℝ} (hρc : 0 < ρc) (haB : aB ^ 4 = A / ρc)
    (haB0 : aB ≠ 0) (t : ℝ) : A / yB aB tB t = ρc / (1 + (t / tB) ^ 2) := by
  have hA : A = aB ^ 4 * ρc := by
    rw [haB]
    field_simp
  rw [hA]
  unfold yB
  have : (0 : ℝ) < 1 + (t / tB) ^ 2 := by positivity
  field_simp

/-- **The exact bounce solves effective LQC** (paper, Eq. (bounce)). With `a_B⁴ = A/ρ_c` and
`t_B² = 3/(4κρ_c)`, the Hubble rate `H = ẏ/(4y)` of `y = a⁴ = a_B⁴(1+(t/t_B)²)` obeys
`H² = (κ/3) ρ (1 - ρ/ρ_c)` with `ρ = A/y`. -/
theorem bounce_friedmann {A ρc κ aB tB : ℝ} (hρc : 0 < ρc) (hκ : 0 < κ) (htB : 0 < tB)
    (haB : aB ^ 4 = A / ρc) (haB0 : aB ≠ 0) (htBdef : tB ^ 2 = 3 / (4 * κ * ρc)) (t : ℝ) :
    (2 * aB ^ 4 * t / tB ^ 2 / (4 * yB aB tB t)) ^ 2
      = (κ / 3) * (A / yB aB tB t) * (1 - (A / yB aB tB t) / ρc) := by
  rw [bounce_density hρc haB haB0 t]
  have hκ' : κ = 3 / (4 * tB ^ 2 * ρc) := by
    rw [htBdef]
    field_simp
  rw [hκ']
  unfold yB
  have h1 : (0 : ℝ) < 1 + (t / tB) ^ 2 := by positivity
  field_simp
  ring

/-- The scale factor `a = y^{1/4}` has `ȧ = a · ẏ/(4y)`, so `ȧ/a` is the `H` of `bounce_friedmann`. -/
theorem hasDerivAt_bounce_scale (aB tB t : ℝ) (haB : aB ≠ 0) (htB : tB ≠ 0) :
    HasDerivAt (fun t => (yB aB tB t) ^ ((1 : ℝ) / 4))
      ((yB aB tB t) ^ ((1 : ℝ) / 4) * (2 * aB ^ 4 * t / tB ^ 2 / (4 * yB aB tB t))) t := by
  have hy : 0 < yB aB tB t := yB_pos haB t
  have h := (hasDerivAt_yB aB tB t htB).rpow_const (p := (1 : ℝ) / 4) (Or.inl hy.ne')
  convert h using 1
  rw [Real.rpow_sub hy, Real.rpow_one]
  field_simp

/-- **Velocity law** in conformal time: with `ρ = A/a⁴` and `a_B⁴ = A/ρ_c`,
`(κ/3) a⁴ ρ (1 - ρ/ρ_c) = (κA/3)(1 - (a_B/a)⁴)`. -/
theorem velocity_law {A ρc κ aB a : ℝ} (hρc : 0 < ρc) (ha : a ≠ 0) (haB : aB ^ 4 = A / ρc) :
    (κ / 3) * a ^ 4 * (A / a ^ 4) * (1 - (A / a ^ 4) / ρc) = (κ * A / 3) * (1 - (aB / a) ^ 4) := by
  rw [div_pow, haB]
  field_simp

/-! ### Super-inflation band and the tensor seam potential -/

/-- `H(t) = t / (2(t_B² + t²))`, equal to `ẏ/(4y)` on the bounce. -/
def HB (tB t : ℝ) : ℝ := t / (2 * (tB ^ 2 + t ^ 2))

theorem HB_eq {aB tB : ℝ} (haB : aB ≠ 0) (htB : tB ≠ 0) (t : ℝ) :
    2 * aB ^ 4 * t / tB ^ 2 / (4 * yB aB tB t) = HB tB t := by
  unfold yB HB
  have : (0 : ℝ) < tB ^ 2 + t ^ 2 := by positivity
  field_simp
  ring

/-- `Ḣ = (t_B² - t²) / (2 (t_B² + t²)²)`. -/
theorem bounce_Hdot (tB t : ℝ) (htB : tB ≠ 0) :
    HasDerivAt (HB tB) ((tB ^ 2 - t ^ 2) / (2 * (tB ^ 2 + t ^ 2) ^ 2)) t := by
  have hg : (2 * (tB ^ 2 + t ^ 2)) ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
  have hden : HasDerivAt (fun t : ℝ => 2 * (tB ^ 2 + t ^ 2)) (2 * (2 * t)) t := by
    have := ((hasDerivAt_id t).pow 2).const_add (tB ^ 2)
    have := this.const_mul 2
    simpa using this
  have h := hnum.div hden hg
  unfold HB
  convert h using 1
  field_simp
  ring

/-- **Super-inflation band**: on the bounce `Ḣ > 0 ⇔ |t| < t_B ⇔ ρ > ρ_c/2 ⇔ a⁴ < 2 a_B⁴`. -/
theorem superinflation_iff {ρc aB tB : ℝ} (hρc : 0 < ρc) (haB : aB ≠ 0) (htB : 0 < tB) (t : ℝ) :
    (0 < (tB ^ 2 - t ^ 2) / (2 * (tB ^ 2 + t ^ 2) ^ 2) ↔ |t| < tB) ∧
    (ρc / 2 < ρc / (1 + (t / tB) ^ 2) ↔ |t| < tB) ∧
    (yB aB tB t < 2 * aB ^ 4 ↔ |t| < tB) := by
  have hpos : (0 : ℝ) < 2 * (tB ^ 2 + t ^ 2) ^ 2 := by positivity
  have habs : |t| < tB ↔ t ^ 2 < tB ^ 2 := by
    rw [sq_lt_sq, abs_of_pos htB]
  have hu : (t / tB) ^ 2 < 1 ↔ t ^ 2 < tB ^ 2 := by
    rw [div_pow, div_lt_one (by positivity)]
  have hD : (0 : ℝ) < 1 + (t / tB) ^ 2 := by positivity
  have ha4 : (0 : ℝ) < aB ^ 4 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pos_iff_of_pos_right hpos, sub_pos, habs]
  · rw [div_lt_div_iff_of_pos_left hρc (by norm_num) hD, habs, ← hu]
    constructor <;> intro h <;> linarith
  · unfold yB
    rw [habs, ← hu]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith

/-- For any LQC radiation solution: differentiating `H² = (κ/3)ρ(1-ρ/ρ_c)` with `ρ̇ = -4Hρ`
gives `Ḣ = -(2κ/3)ρ(1 - 2ρ/ρ_c)` (when `H ≠ 0`), and then `2H² + Ḣ = (2κ/3)ρ²/ρ_c`,
so the conformal-time tensor potential is `a''/a = a²(2H² + Ḣ) = (2κ/3)a²ρ²/ρ_c`. -/
theorem Hdot_general {κ ρc H Hdot ρ ρdot : ℝ} (hρc : ρc ≠ 0) (hH : H ≠ 0)
    (hF : H ^ 2 = (κ / 3) * ρ * (1 - ρ / ρc)) (hρdot : ρdot = -4 * H * ρ)
    (hdiff : 2 * H * Hdot = (κ / 3) * ρdot * (1 - 2 * ρ / ρc)) :
    Hdot = -(2 * κ / 3) * ρ * (1 - 2 * ρ / ρc) ∧ 2 * H ^ 2 + Hdot = (2 * κ / 3) * ρ ^ 2 / ρc := by
  have h1 : Hdot = -(2 * κ / 3) * ρ * (1 - 2 * ρ / ρc) := by
    rw [hρdot] at hdiff
    have h2H : 2 * H ≠ 0 := mul_ne_zero two_ne_zero hH
    apply mul_left_cancel₀ h2H
    rw [hdiff]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, hF]
  field_simp
  ring

/-- On the exact bounce, `2H² + Ḣ = (2κ/3)ρ²/ρ_c`, i.e. the tensor seam potential. -/
theorem seam_potential {ρc κ tB : ℝ} (hρc : 0 < ρc) (htB : 0 < tB)
    (htBdef : tB ^ 2 = 3 / (4 * κ * ρc)) (hκ : 0 < κ) (t : ℝ) :
    2 * HB tB t ^ 2 + (tB ^ 2 - t ^ 2) / (2 * (tB ^ 2 + t ^ 2) ^ 2)
      = (2 * κ / 3) * (ρc / (1 + (t / tB) ^ 2)) ^ 2 / ρc := by
  have hκ' : κ = 3 / (4 * tB ^ 2 * ρc) := by
    rw [htBdef]
    field_simp
  rw [hκ']
  unfold HB
  have : (0 : ℝ) < tB ^ 2 + t ^ 2 := by positivity
  field_simp
  ring

/-- **Seam half-width**: the deviation `Δa/a ≈ ρ/(6ρ_c)` equals `ε` where `ρ/ρ_c = 6ε`, i.e. at
`t² = t_B² (1/(6ε) - 1)`. -/
theorem seam_halfwidth {ε tB t : ℝ} (hε : 0 < ε) (hε' : 6 * ε < 1) (htB : 0 < tB)
    (ht : t ^ 2 = tB ^ 2 * (1 / (6 * ε) - 1)) :
    1 / (1 + (t / tB) ^ 2) = 6 * ε := by
  rw [div_pow, ht]
  field_simp
  ring

/-! ## Tod's aeon map and the derivation of `α` -/

/-- Tod's general-`c₁` aeon map (paper, Eq. (aeonmap)): `(m̂, Λ̂) ↦ (Λ̂ c₁⁻⁴, m̂ c₁⁴)`. -/
def aeonMap (c m Λ : ℝ) : ℝ × ℝ := (Λ / c ^ 4, m * c ^ 4)

/-- The aeon map preserves the invariant `mΛ`. -/
theorem aeonMap_invariant (c m Λ : ℝ) (hc : c ≠ 0) :
    (aeonMap c m Λ).1 * (aeonMap c m Λ).2 = m * Λ := by
  simp only [aeonMap]
  field_simp

/-- The fixed point: `aeonMap c m Λ = (m, Λ) ⇔ c⁴ = Λ/m` (for `m, Λ, c > 0`). -/
theorem aeonMap_fixed_iff {c m Λ : ℝ} (hc : 0 < c) (hm : 0 < m) (hΛ : 0 < Λ) :
    aeonMap c m Λ = (m, Λ) ↔ c ^ 4 = Λ / m := by
  simp only [aeonMap, Prod.mk.injEq]
  have hc4 : 0 < c ^ 4 := by positivity
  constructor
  · rintro ⟨_, h2⟩
    rw [eq_div_iff hm.ne']
    linarith [h2]
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h]
      field_simp
    · rw [h]
      field_simp

/-- Equivalently `c₁ = (Λ/m)^{1/4}`. -/
theorem aeonMap_fixed_iff_rpow {c m Λ : ℝ} (hc : 0 < c) (hm : 0 < m) (hΛ : 0 < Λ) :
    aeonMap c m Λ = (m, Λ) ↔ c = (Λ / m) ^ ((1 : ℝ) / 4) := by
  rw [aeonMap_fixed_iff hc hm hΛ]
  constructor
  · intro h
    rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    norm_num
  · intro h
    rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num

/-- **The aeon map from the reciprocal substitution** (paper, Eq. (aeonmap)): if the hat aeon obeys
Tod's flat Friedmann equation `(R')² = m/3 + (Λ/3)R⁴` and `Ř = -c⁻²/R` (so `Ř' = c⁻²R'/R²`), then the
check aeon obeys the same equation with `(m̌, Λ̌) = aeonMap c m Λ`. -/
theorem aeonMap_from_reciprocal {c m Λ R R' : ℝ} (hc : c ≠ 0) (hR : R ≠ 0)
    (hF : R' ^ 2 = m / 3 + (Λ / 3) * R ^ 4) :
    (c⁻¹ ^ 2 * R' / R ^ 2) ^ 2
      = (aeonMap c m Λ).1 / 3 + ((aeonMap c m Λ).2 / 3) * (-(c⁻¹ ^ 2) / R) ^ 4 := by
  simp only [aeonMap]
  have : (c⁻¹ ^ 2 * R' / R ^ 2) ^ 2 = c⁻¹ ^ 4 * R' ^ 2 / R ^ 4 := by ring
  rw [this, hF]
  field_simp
  ring

/-- **The drifting tower**: for `m, Λ, λ > 0`, choosing `c₁ = (Λλ⁴/m)^{1/4}` in Tod's map gives
`(m̌, Λ̌) = (m/λ⁴, Λλ⁴)` — a lap-to-lap drift that preserves only the invariant `mΛ`. -/
theorem aeonMap_drift {m Λ lam : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (hlam : 0 < lam) :
    aeonMap ((Λ * lam ^ 4 / m) ^ ((1 : ℝ) / 4)) m Λ = (m / lam ^ 4, Λ * lam ^ 4) := by
  have hx : 0 ≤ Λ * lam ^ 4 / m := by positivity
  have hc4 : ((Λ * lam ^ 4 / m) ^ ((1 : ℝ) / 4)) ^ 4 = Λ * lam ^ 4 / m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  simp only [aeonMap, hc4, Prod.mk.injEq]
  constructor
  · field_simp
  · field_simp

/-- **The special case `α = 1`.** Under a dilation twist `x ↦ λx`, `a ↦ a/λ` the radiation constant
scales as `m ↦ m/λ⁴`. If one and the same `m` holds at the bang and at the crossover, the hypothesis
is `m/λ⁴ = m`, which forces `λ = 1`. When matter turns into radiation, or particle species annihilate,
the crossover value `m_Σ` differs from the bang value `m_b` and the stretch is `λ⁴ = m_Σ/m_b`
(`Dilation.dilation_law`); the paper's earlier claim that `α = 1` always holds used one `m` for both. -/
theorem alpha_eq_one {m lam : ℝ} (hm : m ≠ 0) (hlam : 0 < lam) (h : m / lam ^ 4 = m) :
    lam = 1 := by
  have hl4 : lam ^ 4 ≠ 0 := by positivity
  rw [div_eq_iff hl4] at h
  have h4 : lam ^ 4 = 1 := by
    have : m * (lam ^ 4 - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hm
    · linarith
  exact (pow_eq_one_iff_of_nonneg hlam.le (by norm_num)).mp h4

/-- **Without A3 a drifting tower preserves the invariant**: if `m ↦ m/λ⁴` and `Λ ↦ Λλ⁴` lap to lap,
the product `mΛ` recurs for every `λ ≠ 0`. `aeonMap_drift` shows Tod's map produces exactly this
tower for a suitable `c₁`, so without A3 the comoving rescaling is not fixed. -/
theorem dilation_free_without_A3 (m Λ lam : ℝ) (hlam : lam ≠ 0) :
    (m / lam ^ 4) * (Λ * lam ^ 4) = m * Λ := by
  field_simp

/-- **The LQC inequality** (paper, Sec. 4.2). The late-time rate of an LQC aeon,
`H∞² = (κ/3) ρ_Λ (1 - ρ_Λ/ρ_c)`, is positive — the aeon has a de Sitter future to cross —
iff `ρ_Λ < ρ_c`; this is `Λ̌ < κρ_c`. -/
theorem late_time_rate_pos_iff {κ ρΛ ρc : ℝ} (hκ : 0 < κ) (hρc : 0 < ρc) (hρΛ : 0 < ρΛ) :
    0 < (κ / 3) * ρΛ * (1 - ρΛ / ρc) ↔ ρΛ < ρc := by
  have hk : 0 < (κ / 3) * ρΛ := by positivity
  constructor
  · intro h
    have : 0 < 1 - ρΛ / ρc := by
      by_contra hcon
      have : (κ / 3) * ρΛ * (1 - ρΛ / ρc) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hk.le (not_lt.mp hcon)
      linarith
    have : ρΛ / ρc < 1 := by linarith
    rwa [div_lt_one hρc] at this
  · intro h
    have : ρΛ / ρc < 1 := by rwa [div_lt_one hρc]
    have : 0 < 1 - ρΛ / ρc := by linarith
    positivity

/-! ## The conformal-time integral: ₂F₁(-1/4, 1/2; 3/4; x) -/

/-- Pochhammer symbol `(x)ₙ`. -/
def poch (x : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval x

/-- `(-1/4)ₙ (1 - 4n) = (3/4)ₙ`. -/
theorem poch_ratio (n : ℕ) : poch (-1 / 4) n * (1 - 4 * n) = poch (3 / 4) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    simp only [poch, ascPochhammer_succ_eval] at ih ⊢
    rw [← ih]
    push_cast
    ring

/-- Coefficients of `F(x) = ₂F₁(-1/4, 1/2; 3/4; x) = Σ cₙ xⁿ`. -/
def cF (n : ℕ) : ℝ := poch (-1 / 4) n * poch (1 / 2) n / (poch (3 / 4) n * n.factorial)

/-- **Primitive identity, coefficientwise**: `cₙ (1 - 4n) = (1/2)ₙ / n!`, i.e.
`F(x) - 4x F'(x) = Σ (1/2)ₙ/n! xⁿ = (1 - x)^{-1/2}` (binomial series). -/
theorem primitive_coeff (n : ℕ) : cF n * (1 - 4 * n) = poch (1 / 2) n / n.factorial := by
  have h34 : 0 < poch (3 / 4) n := ascPochhammer_pos n (3 / 4) (by norm_num)
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hr := poch_ratio n
  unfold cF
  calc poch (-1 / 4) n * poch (1 / 2) n / (poch (3 / 4) n * n.factorial) * (1 - 4 * n)
      = poch (1 / 2) n * (poch (-1 / 4) n * (1 - 4 * n)) / (poch (3 / 4) n * n.factorial) := by
        ring
    _ = poch (1 / 2) n * poch (3 / 4) n / (poch (3 / 4) n * n.factorial) := by rw [hr]
    _ = poch (1 / 2) n / n.factorial := by
        rw [mul_comm (poch (3 / 4) n) (n.factorial : ℝ), mul_div_mul_right _ _ h34.ne']

/-- **Chain rule step**: for differentiable `F`, `d/da [a F((a_B/a)⁴)] = F(x) - 4x F'(x)` with
`x = (a_B/a)⁴`. Combined with `primitive_coeff` (the coefficient identity) and the standard facts —
not formalized here — that the series converge for `|x| < 1`, may be differentiated termwise, and
that `Σ (1/2)ₙ/n! xⁿ = (1 - x)^{-1/2}`, this gives the primitive of paper Eq. (conformal). -/
theorem hasDerivAt_primitive {F : ℝ → ℝ} {F' aB a : ℝ} (ha : a ≠ 0)
    (hF : HasDerivAt F F' ((aB / a) ^ 4)) :
    HasDerivAt (fun a => a * F ((aB / a) ^ 4))
      (F ((aB / a) ^ 4) - 4 * (aB / a) ^ 4 * F') a := by
  have h1 : HasDerivAt (fun a : ℝ => aB / a) (-(aB / a ^ 2)) a := by
    have h0 := (hasDerivAt_inv ha).const_mul aB
    have e : (fun y : ℝ => aB * y⁻¹) = fun y : ℝ => aB / y := by
      funext y
      rw [div_eq_mul_inv]
    rw [e] at h0
    convert h0 using 1
    rw [div_eq_mul_inv]
    ring
  have hx : HasDerivAt (fun a : ℝ => (aB / a) ^ 4) (4 * (aB / a) ^ 3 * (-(aB / a ^ 2))) a := by
    convert h1.pow 4 using 1
  have hcomp : HasDerivAt (fun a : ℝ => F ((aB / a) ^ 4))
      (F' * (4 * (aB / a) ^ 3 * (-(aB / a ^ 2)))) a := hF.comp a hx
  have h := (hasDerivAt_id' a).mul hcomp
  have key : a * (4 * (aB / a) ^ 3 * -(aB / a ^ 2)) = -4 * (aB / a) ^ 4 := by
    field_simp
  convert h using 1
  linear_combination (-F') * key

/-- First two coefficients: `c₁ = -1/6`, `c₂ = -3/56`
(so `a F(x) = a - a_B⁴/(6a³) - 3a_B⁸/(56a⁷) + …`, paper Appendix A). -/
theorem F_coeff_one : cF 1 = -1 / 6 := by
  simp [cF, poch]
  norm_num

theorem F_coeff_two : cF 2 = -3 / 56 := by
  simp [cF, poch, ascPochhammer_succ_eval, Nat.factorial]
  norm_num

/-- **Inverse series** (deviation law in the loop-quantum density `y = (a_B/a_LQC)⁴`):
`1/F(y) = 1 + y/6 + (41/504) y² + O(y³)`, stated as an exact polynomial identity with remainder. -/
theorem inverse_series (y : ℝ) :
    (1 + (-1 / 6) * y + (-3 / 56) * y ^ 2) * (1 + y / 6 + (41 / 504) * y ^ 2)
      = 1 + y ^ 3 * ((-1 / 6) * (41 / 504) + (-3 / 56) * (1 / 6) + (-3 / 56) * (41 / 504) * y) := by
  ring

/-- **Deviation law in the classical density** `x = (a_B/a_cl)⁴`: with `a/a_cl = 1 + αx + βx²`,
`y = x (a_cl/a)⁴ = x - 4αx² + O(x³)`, and `a/a_cl = 1 + y/6 + (41/504)y² + O(y³)`, matching
coefficients gives `α = 1/6`, `β = -4α/6 + 41/504 = -5/168` (paper, Appendix A). -/
theorem deviation_law_classical : -4 * (1 / 6 : ℝ) / 6 + 41 / 504 = -5 / 168 := by
  norm_num

/-- **The constant `C₄`** (sign corrected): `(1/4) B(-1/4, 1/2) = -√π Γ(3/4)/Γ(1/4)`, so
`C₄ = √π Γ(3/4)/Γ(1/4) = -(1/4) B(-1/4, 1/2)`, using `Γ(x+1) = xΓ(x)` and `Γ(1/2) = √π`. -/
theorem C4_eq_neg_quarter_beta :
    (1 / 4 : ℝ) * (Real.Gamma (-1 / 4) * Real.Gamma (1 / 2) / Real.Gamma (1 / 4))
      = -(Real.sqrt π * Real.Gamma (3 / 4) / Real.Gamma (1 / 4)) := by
  have h := Real.Gamma_add_one (s := -1 / 4) (by norm_num)
  have h34 : Real.Gamma (3 / 4) = (-1 / 4) * Real.Gamma (-1 / 4) := by
    rw [show (3 / 4 : ℝ) = -1 / 4 + 1 by norm_num, h]
  rw [h34, Real.Gamma_one_half_eq]
  ring

end CircularTime.Seam
