import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recurrence without repetition (paper, Sec. 7, Theorem 2 and Corollary 2)

The version of circular time that survives the data: every aeon inherits the previous aeon's
perturbations through the loop transfer `T(k)` and the crossover adds fresh power `N(k) ≥ 0`, so a
mode obeys `R_{n+1} = T R_n + ξ_n` and its power `P_{n+1} = t P_n + N` with `t = |T(k)|²`. Laps are
indexed by `n ∈ ℤ` (no first and no last aeon). The physical inputs — the Markov model of fresh
noise, the boundedness of the spectrum in every aeon, the Holevo–Werner condition — enter as explicit
hypotheses; Lean checks that the conclusions follow.

Scalar affine recursion (`t N : ℝ`):

* `fixed_point_iff`        — for `t ≠ 1`, `P = tP + N ↔ P = N/(1-t)`.
* `iterate_closed_form`    — `P n = tⁿ (P₀ - N/(1-t)) + N/(1-t)`.
* `iterate_tendsto`        — for `0 ≤ t < 1`, `P n → N/(1-t)`.
* `eternal_contracting`    — an endless bounded chain with `0 ≤ t < 1` sits at `N/(1-t)` in every aeon.
* `eternal_unit`           — with `t = 1` an endless bounded chain has `N = 0` and constant `P`.
* `eternal_amplifying`     — with `t > 1`, `N ≥ 0`, `P ≥ 0` an endless bounded chain has `N = 0`, `P = 0`.
* `eternal_deterministic_trivial` — with `N = 0`, `0 ≤ t ≠ 1` an endless bounded chain is `P = 0`.
* `periodic_loop`, `periodic_loop_unit` — a circle of `L ≥ 1` aeons with state-level periodicity has the same fixed point;
  with `t = 1` it forces `N = 0`.
* `stationary_ge_fresh`, `fresh_fraction`, `attenuator_fixed_point`, `required_noise` — the
  stationary spectrum against the fresh noise and the data.
* `quantum_excludes_exact` — `t = 1` with `N > 0` admits no bounded endless chain.

Realizations in a real inner-product space `E` (e.g. `L²` of centred random variables):

* `lap_variance`, `lap_covariance`, `lap_correlation`, `imprint_correlation`.
* `single_valued_circle`   — a field single-valued on a one-aeon circle, `R = T R + ξ`, is
  `R = (1-T)⁻¹ ξ`, with `‖R‖² = ‖ξ‖²/(1-T)²`.
* `periodic_classical_variance` — a literal circle of `L` aeons with single-valued classical
  noise (`ξ` indexed by `ZMod L`, pairwise orthogonal, `‖ξ j‖² = N`) has
  `‖R n‖² = N (1 + Tᴸ)/((1 - T²)(1 - Tᴸ))` in every aeon.

Quantum covariance with a rank-one loop map `K = u wᵀ`, `λ = w ⬝ᵥ u`:

* `outer_mul_outer`, `rank_one_fixed_point`, `rank_one_fixed_point_unique`, `rank_one_eternal`.

Fixed state of the Gaussian channel `V ↦ K V Kᵀ + Y` in characteristic-function form
(`χ z = χ (Kᵀ z) · exp(-zᵀ Y z / 2)`, `χ 0 = 1`, `χ` continuous):

* `fixed_state_unique`     — for `|λ| < 1` the only invariant state is the Gaussian with covariance
  `V* = Y + (1-λ²)⁻¹ K Y Kᵀ`.
* `fixed_state_exists`     — for `|λ| < 1` that Gaussian is invariant (so it is the only one).
* `no_fixed_state`         — for `|λ| ≥ 1`, `Y` positive definite and `‖χ‖ ≤ 1`, there is none.

Holevo–Werner consequences for one mode (`2 × 2`):

* `hw_projection`          — `|1 - det K|/2 ≤ √(det Y)` with `det K = 0` gives `det Y ≥ 1/4`.
* `noise_every_quadrature` — such a `Y` adds strictly positive noise in every quadrature.

Helper lemmas: `shift_mul`, `shift_add`, `bounded_sub`, `eternal_zero_of_abs_lt_one`,
`eternal_zero_of_one_lt_abs`, `eternal_eq_fixed`, `nat_mul_bounded`, `conj_conj`, `field_iterate`,
`norm_sq_sum_orthogonal`, `periodic_field_closed_form`, `outer_transpose_mulVec`,
`conj_quadratic`, `line_fixed`, `gaussian_char_continuous`, `gaussian_char_fixed`.
-/

open Filter Topology Matrix
open scoped InnerProductSpace

namespace CircularTime.Recurrence

/-! ## Scalar affine recursion -/

/-- **Fixed point of the lap map.** For `t ≠ 1`, `P = tP + N` iff `P = N/(1-t)`. -/
theorem fixed_point_iff (t N P : ℝ) (ht : t ≠ 1) : P = t * P + N ↔ P = N / (1 - t) := by
  have h1 : (1 - t) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  rw [eq_div_iff h1]
  constructor <;> intro h <;> linarith

/-- **Closed form of the forward iteration.** `P n = tⁿ (P 0 - N/(1-t)) + N/(1-t)`. -/
theorem iterate_closed_form (P : ℕ → ℝ) (t N : ℝ) (h : ∀ n : ℕ, P (n + 1) = t * P n + N)
    (ht : t ≠ 1) (n : ℕ) : P n = t ^ n * (P 0 - N / (1 - t)) + N / (1 - t) := by
  have hfix : N / (1 - t) = t * (N / (1 - t)) + N := (fixed_point_iff t N _ ht).mpr rfl
  induction n with
  | zero => ring
  | succ k ih =>
    rw [h k, ih, pow_succ]
    linear_combination -hfix

/-- **Relaxation.** For `0 ≤ t < 1` the forward iteration converges to `N/(1-t)` from any start. -/
theorem iterate_tendsto (P : ℕ → ℝ) (t N : ℝ) (h : ∀ n : ℕ, P (n + 1) = t * P n + N)
    (ht0 : 0 ≤ t) (ht1 : t < 1) : Tendsto P atTop (𝓝 (N / (1 - t))) := by
  have hP : P = fun n => t ^ n * (P 0 - N / (1 - t)) + N / (1 - t) :=
    funext (iterate_closed_form P t N h (ne_of_lt ht1))
  rw [hP]
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1).mul_const
    (P 0 - N / (1 - t))).add_const (N / (1 - t))
  simpa using hl

/-- Helper: a geometric chain on `ℤ`, `Q (n+1) = c Q n`, satisfies `Q (m + k) = cᵏ Q m`. -/
theorem shift_mul {Q : ℤ → ℝ} {c : ℝ} (hQ : ∀ n : ℤ, Q (n + 1) = c * Q n) (m : ℤ) (k : ℕ) :
    Q (m + k) = c ^ k * Q m := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← add_assoc, hQ, ih, pow_succ]
    ring

/-- Helper: an arithmetic chain on `ℤ`, `P (n+1) = P n + N`, satisfies `P (m + k) = P m + k N`. -/
theorem shift_add {P : ℤ → ℝ} {N : ℝ} (hP : ∀ n : ℤ, P (n + 1) = P n + N) (m : ℤ) (k : ℕ) :
    P (m + k) = P m + k * N := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← add_assoc, hP, ih]
    ring

/-- Helper: shifting a bounded sequence by a constant keeps it bounded. -/
theorem bounded_sub (P : ℤ → ℝ) (a : ℝ) (hB : ∃ B, ∀ n, |P n| ≤ B) :
    ∃ B, ∀ n, |P n - a| ≤ B := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B + |a|, fun n => ?_⟩
  have h1 := abs_le.mp (hB n)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self a, h1.1, h1.2]

/-- Helper: an endless bounded geometric chain with ratio `|c| < 1` vanishes identically
(run the chain back to `-∞`). -/
theorem eternal_zero_of_abs_lt_one {Q : ℤ → ℝ} {c : ℝ} (hQ : ∀ n : ℤ, Q (n + 1) = c * Q n)
    (hc : |c| < 1) (hB : ∃ B, ∀ n, |Q n| ≤ B) (n : ℤ) : Q n = 0 := by
  obtain ⟨B, hB⟩ := hB
  have key : ∀ k : ℕ, |Q n| ≤ |c| ^ k * B := by
    intro k
    have hs := shift_mul hQ (n - k) k
    rw [sub_add_cancel] at hs
    rw [hs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg (abs_nonneg c) k)
  have lim : Tendsto (fun k : ℕ => |c| ^ k * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg c) hc).mul_const B
  exact abs_nonpos_iff.mp (ge_of_tendsto' lim key)

/-- Helper: an endless bounded geometric chain with ratio `|c| > 1` vanishes identically
(run the chain forward to `+∞`). -/
theorem eternal_zero_of_one_lt_abs {Q : ℤ → ℝ} {c : ℝ} (hQ : ∀ n : ℤ, Q (n + 1) = c * Q n)
    (hc : 1 < |c|) (hB : ∃ B, ∀ n, |Q n| ≤ B) (n : ℤ) : Q n = 0 := by
  obtain ⟨B, hB⟩ := hB
  by_contra hn
  have hpos : 0 < |Q n| := abs_pos.mpr hn
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / |Q n|) hc
  have h1 : |Q (n + k)| = |c| ^ k * |Q n| := by rw [shift_mul hQ n k, abs_mul, abs_pow]
  have h2 : B < |c| ^ k * |Q n| := (div_lt_iff₀ hpos).mp hk
  linarith [hB (n + k)]

/-- Helper: an endless bounded affine chain with `|t| ≠ 1` sits at the fixed point `N/(1-t)`. -/
theorem eternal_eq_fixed (P : ℤ → ℝ) (t N : ℝ) (h : ∀ n : ℤ, P (n + 1) = t * P n + N)
    (hB : ∃ B, ∀ n, |P n| ≤ B) (ht : |t| ≠ 1) (n : ℤ) : P n = N / (1 - t) := by
  have ht1 : t ≠ 1 := fun h1 => ht (by rw [h1, abs_one])
  have hfix : N / (1 - t) = t * (N / (1 - t)) + N := (fixed_point_iff t N _ ht1).mpr rfl
  have hQ : ∀ m : ℤ, P (m + 1) - N / (1 - t) = t * (P m - N / (1 - t)) := fun m => by
    linear_combination h m - hfix
  have hBQ := bounded_sub P (N / (1 - t)) hB
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact sub_eq_zero.mp (eternal_zero_of_abs_lt_one (Q := fun m => P m - N / (1 - t)) hQ hlt hBQ n)
  · exact sub_eq_zero.mp (eternal_zero_of_one_lt_abs (Q := fun m => P m - N / (1 - t)) hQ hgt hBQ n)

/-- **Endless contracting chain.** With `0 ≤ t < 1`, an endless chain (`n ∈ ℤ`) whose power stays
bounded has the stationary value `N/(1-t)` in every aeon. -/
theorem eternal_contracting (P : ℤ → ℝ) (t N : ℝ) (h : ∀ n : ℤ, P (n + 1) = t * P n + N)
    (hB : ∃ B, ∀ n, |P n| ≤ B) (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℤ) : P n = N / (1 - t) :=
  eternal_eq_fixed P t N h hB (by rw [abs_of_nonneg ht0]; exact ne_of_lt ht1) n

/-- Helper: if `k N` stays bounded for all `k : ℕ`, then `N = 0`. -/
theorem nat_mul_bounded {N C : ℝ} (h : ∀ k : ℕ, |(k : ℝ) * N| ≤ C) : N = 0 := by
  by_contra hN
  have hpos : 0 < |N| := abs_pos.mpr hN
  obtain ⟨k, hk⟩ := exists_nat_gt (C / |N|)
  have h1 : C < (k : ℝ) * |N| := (div_lt_iff₀ hpos).mp hk
  have h2 := h k
  rw [abs_mul, Nat.abs_cast] at h2
  linarith

/-- **Endless chain at unit transfer.** With `t = 1`, an endless bounded chain has no fresh power,
`N = 0`, and the same power in every aeon. -/
theorem eternal_unit (P : ℤ → ℝ) (t N : ℝ) (h : ∀ n : ℤ, P (n + 1) = t * P n + N)
    (hB : ∃ B, ∀ n, |P n| ≤ B) (ht : t = 1) : N = 0 ∧ ∀ n, P n = P 0 := by
  subst ht
  have h' : ∀ n : ℤ, P (n + 1) = P n + N := fun n => by rw [h n, one_mul]
  obtain ⟨B, hB⟩ := hB
  have hN : N = 0 := by
    refine nat_mul_bounded (C := B + |P 0|) (fun k => ?_)
    have hs := shift_add h' 0 k
    rw [zero_add] at hs
    have e : (k : ℝ) * N = P k - P 0 := by rw [hs]; ring
    rw [e, abs_le]
    have h1 := abs_le.mp (hB k)
    constructor <;> linarith [neg_abs_le (P 0), le_abs_self (P 0), h1.1, h1.2]
  refine ⟨hN, fun n => ?_⟩
  have hc : ∀ n : ℤ, P (n + 1) = 1 * P n := fun n => by rw [h' n, hN, add_zero, one_mul]
  have hs := shift_mul hc 0
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using hs k
  · have := hs (k : ℕ)
    have h2 := shift_mul hc (-(k : ℤ)) k
    simp only [one_pow, one_mul, neg_add_cancel] at h2 this
    exact h2.symm

/-- **Endless amplifying chain.** With `t > 1`, `N ≥ 0` and nonnegative power, an endless bounded
chain has `N = 0` and no perturbations at all. -/
theorem eternal_amplifying (P : ℤ → ℝ) (t N : ℝ) (h : ∀ n : ℤ, P (n + 1) = t * P n + N)
    (hB : ∃ B, ∀ n, |P n| ≤ B) (ht : 1 < t) (hN : 0 ≤ N) (hP : ∀ n, 0 ≤ P n) :
    N = 0 ∧ ∀ n, P n = 0 := by
  have habs : |t| ≠ 1 := by rw [abs_of_pos (by linarith)]; exact ne_of_gt ht
  have hfix := eternal_eq_fixed P t N h hB habs
  have h1t : (1 - t) ≠ 0 := sub_ne_zero.mpr (ne_of_lt ht)
  have hmul : N / (1 - t) * (1 - t) = N := div_mul_cancel₀ N h1t
  have h0 : 0 ≤ N / (1 - t) := hfix 0 ▸ hP 0
  have hz : N / (1 - t) = 0 := by nlinarith
  refine ⟨by rw [← hmul, hz, zero_mul], fun n => by rw [hfix n, hz]⟩

/-- **A deterministic endless chain carries no perturbations.** With no fresh power (`N = 0`) and
`0 ≤ t ≠ 1`, an endless bounded chain has `P = 0` in every aeon. -/
theorem eternal_deterministic_trivial (P : ℤ → ℝ) (t N : ℝ) (h : ∀ n : ℤ, P (n + 1) = t * P n + N)
    (hB : ∃ B, ∀ n, |P n| ≤ B) (hN : N = 0) (ht0 : 0 ≤ t) (ht1 : t ≠ 1) (n : ℤ) : P n = 0 := by
  have habs : |t| ≠ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  rw [eternal_eq_fixed P t N h hB habs n, hN, zero_div]

/-- **A circle of `L` aeons, state-level.** If the variance recursion (fresh noise every lap) closes
after `L ≥ 1` laps, `P (n + L) = P n`, and `0 ≤ t ≠ 1`, the power is the same fixed point `N/(1-t)` in
every aeon (no boundedness needed). For single-valued classical noise see
`periodic_classical_variance`. -/
theorem periodic_loop (P : ℤ → ℝ) (t N : ℝ) (L : ℕ) (hL : 1 ≤ L)
    (hper : ∀ n : ℤ, P (n + L) = P n) (h : ∀ n : ℤ, P (n + 1) = t * P n + N)
    (ht0 : 0 ≤ t) (ht1 : t ≠ 1) (n : ℤ) : P n = N / (1 - t) := by
  have hfix : N / (1 - t) = t * (N / (1 - t)) + N := (fixed_point_iff t N _ ht1).mpr rfl
  have hQ : ∀ m : ℤ, P (m + 1) - N / (1 - t) = t * (P m - N / (1 - t)) := fun m => by
    linear_combination h m - hfix
  have hs := shift_mul (Q := fun m => P m - N / (1 - t)) hQ n L
  simp only [hper] at hs
  have htL : t ^ L ≠ 1 := fun e => ht1 ((pow_eq_one_iff_of_nonneg ht0 (by omega)).mp e)
  have h0 : (t ^ L - 1) * (P n - N / (1 - t)) = 0 := by linear_combination -hs
  rcases mul_eq_zero.mp h0 with e | e
  · exact absurd (sub_eq_zero.mp e) htL
  · exact sub_eq_zero.mp e

/-- **A circle at unit transfer.** If the chain closes after `L ≥ 1` laps and `t = 1`, there is no
fresh power: `N = 0`. -/
theorem periodic_loop_unit (P : ℤ → ℝ) (t N : ℝ) (L : ℕ) (hL : 1 ≤ L)
    (hper : ∀ n : ℤ, P (n + L) = P n) (h : ∀ n : ℤ, P (n + 1) = t * P n + N) (ht : t = 1) :
    N = 0 := by
  subst ht
  have h' : ∀ n : ℤ, P (n + 1) = P n + N := fun n => by rw [h n, one_mul]
  have hs := shift_add h' 0 L
  rw [hper] at hs
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have : (L : ℝ) * N = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hL'

/-- **The stationary spectrum exceeds the fresh power.** For `0 ≤ t < 1`, `0 ≤ N`:
`N ≤ N/(1-t)`. -/
theorem stationary_ge_fresh (t N : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (hN : 0 ≤ N) :
    N ≤ N / (1 - t) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **Fresh fraction.** The share of the stationary power that is new in each aeon is `1 - t`. -/
theorem fresh_fraction (t N : ℝ) (ht1 : t < 1) (hN : 0 < N) : N / (N / (1 - t)) = 1 - t := by
  have h1 : (1 - t) ≠ 0 := by linarith
  field_simp

/-- **Attenuator form.** If the crossover adds `N = (1-t) E`, the stationary spectrum is `E`. -/
theorem attenuator_fixed_point (t N E : ℝ) (ht : t ≠ 1) (hN : N = (1 - t) * E) :
    N / (1 - t) = E := by
  have h1 : (1 - t) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  rw [hN, mul_div_cancel_left₀ E h1]

/-- **Noise required by the data.** The observed spectrum `P_obs` is stationary iff
`N = (1-t) P_obs`; for `0 ≤ t ≤ 1` and `0 ≤ P_obs` this noise lies in `[0, P_obs]`. -/
theorem required_noise (t N P_obs : ℝ) :
    (P_obs = t * P_obs + N ↔ N = (1 - t) * P_obs) ∧
      (0 ≤ t → t ≤ 1 → 0 ≤ P_obs → P_obs = t * P_obs + N → 0 ≤ N ∧ N ≤ P_obs) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, fun ht0 ht1 hP h => ⟨?_, ?_⟩⟩
  · nlinarith
  · nlinarith

/-- **Quantum noise excludes exact recurrence.** With `t = 1` and strictly positive fresh power
`N > 0`, no endless chain has bounded power. -/
theorem quantum_excludes_exact (P : ℤ → ℝ) (t N : ℝ) (h : ∀ n : ℤ, P (n + 1) = t * P n + N)
    (ht : t = 1) (hN : 0 < N) : ¬ ∃ B, ∀ n, |P n| ≤ B := fun hB =>
  absurd (eternal_unit P t N h hB ht).1 (ne_of_gt hN)

/-! ## Realizations in a real inner-product space -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lap variance.** Fresh noise orthogonal to the inherited field adds in quadrature:
`‖T x + ξ‖² = T² ‖x‖² + ‖ξ‖²`. -/
theorem lap_variance (T : ℝ) (x ξ : E) (h : ⟪ξ, x⟫_ℝ = 0) :
    ‖T • x + ξ‖ ^ 2 = T ^ 2 * ‖x‖ ^ 2 + ‖ξ‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm, h, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

/-- **Lap covariance.** If every lap's noise is orthogonal to the initial field,
`⟪R m, R 0⟫ = Tᵐ ‖R 0‖²`. -/
theorem lap_covariance (T : ℝ) (R ξ : ℕ → E) (hR : ∀ j, R (j + 1) = T • R j + ξ j)
    (hξ : ∀ j, ⟪ξ j, R 0⟫_ℝ = 0) (m : ℕ) : ⟪R m, R 0⟫_ℝ = T ^ m * ‖R 0‖ ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [hR k, inner_add_left, real_inner_smul_left, ih, hξ k, pow_succ]
    ring

/-- **Lap-to-lap correlation.** For a stationary lap (`‖T x + ξ‖ = ‖x‖`, `x ≠ 0`) with orthogonal
noise, the correlation of consecutive aeons is `T`. -/
theorem lap_correlation (T : ℝ) (x ξ : E) (h : ⟪ξ, x⟫_ℝ = 0) (hs : ‖T • x + ξ‖ = ‖x‖)
    (hx : x ≠ 0) : ⟪T • x + ξ, x⟫_ℝ / (‖T • x + ξ‖ * ‖x‖) = T := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [hs, inner_add_left, real_inner_smul_left, h, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- **Imprint correlation.** Under the same hypotheses and `T ≠ 0`, our bang field correlates with
the previous aeon's late-time field `T x` with coefficient `|T|`. -/
theorem imprint_correlation (T : ℝ) (x ξ : E) (h : ⟪ξ, x⟫_ℝ = 0) (hs : ‖T • x + ξ‖ = ‖x‖)
    (hx : x ≠ 0) (hT : T ≠ 0) :
    ⟪T • x + ξ, T • x⟫_ℝ / (‖T • x + ξ‖ * ‖T • x‖) = |T| := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hTa : |T| ≠ 0 := abs_ne_zero.mpr hT
  rw [hs, inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, h,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs]
  have hT2 : T * T = |T| * |T| := by rw [← sq, ← sq, sq_abs]
  field_simp
  linear_combination ‖x‖ ^ 2 * hT2

/-- **A field single-valued on a one-aeon circle.** If the field returns to itself after one lap,
`R = T R + ξ` with `T ≠ 1` (`ξ` the source the crossover adds), then `R = (1-T)⁻¹ ξ` and
`‖R‖² = ‖ξ‖²/(1-T)²`. -/
theorem single_valued_circle (T : ℝ) (R ξ : E) (hT : T ≠ 1) (h : R = T • R + ξ) :
    R = (1 - T)⁻¹ • ξ ∧ ‖R‖ ^ 2 = ‖ξ‖ ^ 2 / (1 - T) ^ 2 := by
  have h1 : (1 - T) ≠ 0 := sub_ne_zero.mpr (Ne.symm hT)
  have e : (1 - T) • R = ξ := by
    rw [sub_smul, one_smul]
    nth_rewrite 1 [h]
    abel
  have hR : R = (1 - T)⁻¹ • ξ := by rw [← e, smul_smul, inv_mul_cancel₀ h1, one_smul]
  refine ⟨hR, ?_⟩
  rw [hR, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
  field_simp

/-- Helper: `k` laps of `R (n+1) = T R n + ζ n` give
`R (n + k) = Tᵏ R n + ∑_{r<k} Tʳ ζ (n + k - 1 - r)`. -/
theorem field_iterate (T : ℝ) (R ζ : ℤ → E) (hR : ∀ n : ℤ, R (n + 1) = T • R n + ζ n)
    (n : ℤ) (k : ℕ) :
    R (n + k) = T ^ k • R n + ∑ r ∈ Finset.range k, T ^ r • ζ (n + k - 1 - r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Nat.cast_succ, ← add_assoc, hR, ih, smul_add, smul_smul,
      Finset.smul_sum, ← pow_succ']
    simp only [smul_smul, ← pow_succ', pow_zero, one_smul, Nat.cast_succ, Nat.cast_zero]
    rw [add_assoc]
    congr 2
    · refine Finset.sum_congr rfl (fun r _ => ?_)
      congr 2
      ring
    · congr 1
      ring

/-- Helper (Pythagoras for finite sums): pairwise orthogonal vectors add in quadrature. -/
theorem norm_sq_sum_orthogonal (v : ℕ → E) (s : Finset ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℝ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [inner_sum, Finset.sum_eq_single i (fun j hj hji => h i hi j hj (Ne.symm hji))
    (fun hi' => absurd hi hi'), real_inner_self_eq_norm_sq]

/-- Helper: **the periodic solution is the explicit one.** On a circle of `L` aeons
(`R (n + L) = R n`) with noise single-valued on the circle (`ξ` indexed by `ZMod L`) and
`Tᴸ ≠ 1`, `R n = (1 - Tᴸ)⁻¹ ∑_{r<L} Tʳ ξ (n - 1 - r)`. -/
theorem periodic_field_closed_form (T : ℝ) (L : ℕ) (ξ : ZMod L → E) (R : ℤ → E)
    (hR : ∀ n : ℤ, R (n + 1) = T • R n + ξ (n : ZMod L)) (hper : ∀ n : ℤ, R (n + L) = R n)
    (hTL : T ^ L ≠ 1) (n : ℤ) :
    R n = (1 - T ^ L)⁻¹ • ∑ r ∈ Finset.range L, T ^ r • ξ ((n - 1 - r : ℤ) : ZMod L) := by
  have hs := field_iterate T R (fun m => ξ (m : ZMod L)) hR n L
  rw [hper] at hs
  have e : ∀ r : ℕ, (((n + L - 1 - r : ℤ)) : ZMod L) = ((n - 1 - r : ℤ) : ZMod L) := fun r => by
    push_cast
    rw [ZMod.natCast_self]
    ring
  simp only [e] at hs
  have hc : (1 - T ^ L) • R n = ∑ r ∈ Finset.range L, T ^ r • ξ ((n - 1 - r : ℤ) : ZMod L) := by
    rw [sub_smul, one_smul]
    nth_rewrite 1 [hs]
    abel
  have h1 : 1 - T ^ L ≠ 0 := sub_ne_zero.mpr (Ne.symm hTL)
  rw [← hc, smul_smul, inv_mul_cancel₀ h1, one_smul]

/-- **Variance on a literal circle of `L` aeons.** With classical noise single-valued on the
circle (`ξ : ZMod L → E` pairwise orthogonal, `‖ξ j‖² = N`), `R (n+1) = T R n + ξ n`,
`R (n + L) = R n`, `T² ≠ 1` and `Tᴸ ≠ 1` (so `L ≥ 1`), every aeon has
`‖R n‖² = N (1 + Tᴸ)/((1 - T²)(1 - Tᴸ))`. -/
theorem periodic_classical_variance (T N : ℝ) (L : ℕ) (ξ : ZMod L → E) (R : ℤ → E)
    (hξ : ∀ i j, i ≠ j → ⟪ξ i, ξ j⟫_ℝ = 0) (hN : ∀ j, ‖ξ j‖ ^ 2 = N)
    (hR : ∀ n : ℤ, R (n + 1) = T • R n + ξ (n : ZMod L)) (hper : ∀ n : ℤ, R (n + L) = R n)
    (hT2 : T ^ 2 ≠ 1) (hTL : T ^ L ≠ 1) (n : ℤ) :
    ‖R n‖ ^ 2 = N * (1 + T ^ L) / ((1 - T ^ 2) * (1 - T ^ L)) := by
  have hc := periodic_field_closed_form T L ξ R hR hper hTL n
  have hdist : ∀ i ∈ Finset.range L, ∀ j ∈ Finset.range L, i ≠ j →
      ⟪T ^ i • ξ ((n - 1 - i : ℤ) : ZMod L), T ^ j • ξ ((n - 1 - j : ℤ) : ZMod L)⟫_ℝ = 0 := by
    intro i hi j hj hij
    rw [real_inner_smul_left, real_inner_smul_right, hξ, mul_zero, mul_zero]
    intro e
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have h0 := Int.eq_zero_of_abs_lt_dvd e (by rw [abs_lt]; constructor <;> omega)
    omega
  have hS := norm_sq_sum_orthogonal _ _ hdist
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hN, ← pow_mul] at hS
  have hgeom : ∑ r ∈ Finset.range L, T ^ (r * 2) * N = N * ((T ^ L) ^ 2 - 1) / (T ^ 2 - 1) := by
    have := geom_sum_eq hT2 L
    simp only [← pow_mul] at this
    rw [← Finset.sum_mul, show (fun r => T ^ (r * 2)) = fun r => T ^ (2 * r) from
      funext fun r => by rw [mul_comm], this, ← pow_mul, mul_comm L 2]
    ring
  rw [hgeom] at hS
  have h1 : 1 - T ^ L ≠ 0 := sub_ne_zero.mpr (Ne.symm hTL)
  have h2 : T ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hT2
  have h3 : 1 - T ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hT2)
  rw [hc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hS, inv_pow,
    eq_div_iff (mul_ne_zero h3 h1)]
  field_simp
  ring

end InnerProduct

/-! ## Quantum covariance with a rank-one loop map -/

section RankOne

variable {n : ℕ}

/-- **Rank-one loop map.** `K = u wᵀ` satisfies `K K = λ K` with `λ = w ⬝ᵥ u`. -/
theorem outer_mul_outer (u w : Fin n → ℝ) :
    vecMulVec u w * vecMulVec u w = (w ⬝ᵥ u) • vecMulVec u w := by
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  simp [vecMulVec_apply]
  ring

/-- Helper: conjugating twice by a rank-one `K` multiplies a conjugate by `λ²`:
`K (K A Kᵀ) Kᵀ = λ² (K A Kᵀ)`. -/
theorem conj_conj (u w : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    vecMulVec u w * (vecMulVec u w * A * (vecMulVec u w)ᵀ) * (vecMulVec u w)ᵀ =
      (w ⬝ᵥ u) ^ 2 • (vecMulVec u w * A * (vecMulVec u w)ᵀ) := by
  set K := vecMulVec u w
  have hKK : K * K = (w ⬝ᵥ u) • K := outer_mul_outer u w
  have hKtKt : Kᵀ * Kᵀ = (w ⬝ᵥ u) • Kᵀ := by
    rw [← transpose_mul, hKK, transpose_smul]
  calc K * (K * A * Kᵀ) * Kᵀ = (K * K) * A * (Kᵀ * Kᵀ) := by simp only [Matrix.mul_assoc]
    _ = (w ⬝ᵥ u) ^ 2 • (K * A * Kᵀ) := by
      rw [hKK, hKtKt, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]

/-- **Stationary covariance.** For `λ² ≠ 1`, `V* = Y + (1-λ²)⁻¹ K Y Kᵀ` solves
`K V* Kᵀ + Y = V*`. -/
theorem rank_one_fixed_point (u w : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (hl : (w ⬝ᵥ u) ^ 2 ≠ 1) :
    vecMulVec u w * (Y + (1 / (1 - (w ⬝ᵥ u) ^ 2)) • (vecMulVec u w * Y * (vecMulVec u w)ᵀ)) *
        (vecMulVec u w)ᵀ + Y =
      Y + (1 / (1 - (w ⬝ᵥ u) ^ 2)) • (vecMulVec u w * Y * (vecMulVec u w)ᵀ) := by
  set K := vecMulVec u w
  set l := w ⬝ᵥ u
  have h1 : 1 - l ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
  have hc : K * ((1 / (1 - l ^ 2)) • (K * Y * Kᵀ)) * Kᵀ =
      ((1 / (1 - l ^ 2)) * l ^ 2) • (K * Y * Kᵀ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, conj_conj u w Y, smul_smul]
  have hcoef : 1 + (1 / (1 - l ^ 2)) * l ^ 2 = 1 / (1 - l ^ 2) := by
    field_simp
    ring
  have e : (1 / (1 - l ^ 2)) • (K * Y * Kᵀ) =
      K * Y * Kᵀ + ((1 / (1 - l ^ 2)) * l ^ 2) • (K * Y * Kᵀ) := by
    conv_lhs => rw [← hcoef]
    rw [add_smul, one_smul]
  rw [Matrix.mul_add, Matrix.add_mul, hc, e]
  abel

/-- **Uniqueness of the stationary covariance.** For `λ² ≠ 1` the fixed point of
`V ↦ K V Kᵀ + Y` is unique. -/
theorem rank_one_fixed_point_unique (u w : Fin n → ℝ) (Y V₁ V₂ : Matrix (Fin n) (Fin n) ℝ)
    (hl : (w ⬝ᵥ u) ^ 2 ≠ 1)
    (h₁ : vecMulVec u w * V₁ * (vecMulVec u w)ᵀ + Y = V₁)
    (h₂ : vecMulVec u w * V₂ * (vecMulVec u w)ᵀ + Y = V₂) : V₁ = V₂ := by
  set K := vecMulVec u w
  set l := w ⬝ᵥ u
  set D := V₁ - V₂
  have hD : K * D * Kᵀ = D := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul]
    rw [eq_sub_of_add_eq h₁, eq_sub_of_add_eq h₂]
    abel
  have hD2 : D = l ^ 2 • D := by
    calc D = K * (K * D * Kᵀ) * Kᵀ := by rw [hD, hD]
      _ = l ^ 2 • (K * D * Kᵀ) := conj_conj u w D
      _ = l ^ 2 • D := by rw [hD]
  have h0 : (1 - l ^ 2) • D = 0 := by rw [sub_smul, one_smul, ← hD2, sub_self]
  have h1 : 1 - l ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left h1)

/-- **Endless covariance chain.** If `V (n+1) = K V n Kᵀ + Y` for all `n ∈ ℤ`, `|λ| < 1`, and the
covariance stays entrywise bounded, then `V n = V*` in every aeon. -/
theorem rank_one_eternal (u w : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (V : ℤ → Matrix (Fin n) (Fin n) ℝ)
    (hV : ∀ m : ℤ, V (m + 1) = vecMulVec u w * V m * (vecMulVec u w)ᵀ + Y)
    (hl : |w ⬝ᵥ u| < 1) (hB : ∃ B, ∀ m i j, |V m i j| ≤ B) (m : ℤ) :
    V m = Y + (1 / (1 - (w ⬝ᵥ u) ^ 2)) • (vecMulVec u w * Y * (vecMulVec u w)ᵀ) := by
  set K := vecMulVec u w
  set l := w ⬝ᵥ u
  set Vs := Y + (1 / (1 - l ^ 2)) • (K * Y * Kᵀ)
  have hl2 : l ^ 2 ≠ 1 := by
    intro e
    have : |l| ^ 2 = 1 := by rw [sq_abs, e]
    nlinarith [abs_nonneg l]
  have hfix : K * Vs * Kᵀ + Y = Vs := rank_one_fixed_point u w Y hl2
  -- `D m = V m - V*` obeys `D (m+1) = K (D m) Kᵀ`.
  have hD1 : ∀ k : ℤ, V (k + 1) - Vs = K * (V k - Vs) * Kᵀ := fun k => by
    rw [hV k, Matrix.mul_sub, Matrix.sub_mul, eq_sub_of_add_eq hfix]
    abel
  -- Every `D` is itself a conjugate, so `D (m+1) = λ² D m`.
  have hD2 : ∀ k : ℤ, V (k + 1) - Vs = l ^ 2 • (V k - Vs) := fun k => by
    have e := hD1 (k - 1)
    rw [sub_add_cancel] at e
    rw [hD1 k, e, conj_conj u w]
  have hc : |l ^ 2| < 1 := by
    rw [abs_pow]
    have := abs_nonneg l
    nlinarith
  obtain ⟨B, hB⟩ := hB
  ext i j
  have hQ : ∀ k : ℤ, (V (k + 1) - Vs) i j = l ^ 2 * (V k - Vs) i j := fun k => by
    rw [hD2 k, Matrix.smul_apply, smul_eq_mul]
  have hBQ := bounded_sub (fun k => V k i j) (Vs i j) ⟨B, fun k => hB k i j⟩
  have := eternal_zero_of_abs_lt_one (Q := fun k => (V k - Vs) i j) hQ hc
    (by simpa [Matrix.sub_apply] using hBQ) m
  rw [Matrix.sub_apply] at this
  exact sub_eq_zero.mp this

end RankOne

/-! ## Fixed state of the Gaussian loop channel (characteristic-function form)

A state left invariant by the Gaussian channel `V ↦ K V Kᵀ + Y` has a characteristic function
`χ` with `χ z = χ (Kᵀ z) · exp(-zᵀ Y z / 2)`; this physical identification enters only as the
hypothesis `hfix`. With `K = u wᵀ`, `Kᵀ z = (u ⬝ᵥ z) w`, so the equation lives on the line through
`w`, where it reads `χ (s w) = χ (λ s w) · exp(-s² (wᵀ Y w)/2)`. -/

section FixedState

variable {n : ℕ}

/-- Helper: the transposed rank-one map sends every vector onto the line through `w`:
`(u wᵀ)ᵀ z = (u ⬝ᵥ z) w`. -/
theorem outer_transpose_mulVec (u w z : Fin n → ℝ) :
    (vecMulVec u w)ᵀ *ᵥ z = (u ⬝ᵥ z) • w := by
  ext j
  simp only [mulVec, dotProduct, transpose_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Helper: the quadratic form of `K Y Kᵀ` is `zᵀ K Y Kᵀ z = (u ⬝ᵥ z)² (wᵀ Y w)`. -/
theorem conj_quadratic (u w z : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    z ⬝ᵥ ((vecMulVec u w * Y * (vecMulVec u w)ᵀ) *ᵥ z) = (u ⬝ᵥ z) ^ 2 * (w ⬝ᵥ (Y *ᵥ w)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    outer_transpose_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Helper: on the line through `w` the fixed-point equation reads
`χ (s w) = χ (s λ w) · exp(-s² (wᵀ Y w)/2)`. -/
theorem line_fixed (u w : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) (χ : (Fin n → ℝ) → ℂ)
    (hfix : ∀ z, χ z = χ ((vecMulVec u w)ᵀ *ᵥ z) * Complex.exp (-((z ⬝ᵥ (Y *ᵥ z) : ℝ) : ℂ) / 2))
    (s : ℝ) :
    χ (s • w) = χ ((s * (w ⬝ᵥ u)) • w) *
      Complex.exp ((-(s ^ 2 * (w ⬝ᵥ (Y *ᵥ w))) / 2 : ℝ) : ℂ) := by
  rw [hfix (s • w), outer_transpose_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm u w,
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- **The invariant state is unique and Gaussian.** If `χ` is continuous, `χ 0 = 1`, satisfies
`χ z = χ (Kᵀ z) · exp(-zᵀ Y z / 2)` with `K = u wᵀ`, and `|λ| < 1` (`λ = w ⬝ᵥ u`), then `χ` is the
Gaussian characteristic function with covariance `V* = Y + (1-λ²)⁻¹ K Y Kᵀ`. (Neither positivity of
`Y` nor `‖χ‖ ≤ 1` is needed here.) -/
theorem fixed_state_unique (u w : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (χ : (Fin n → ℝ) → ℂ) (hcont : Continuous χ) (h0 : χ 0 = 1)
    (hfix : ∀ z, χ z = χ ((vecMulVec u w)ᵀ *ᵥ z) * Complex.exp (-((z ⬝ᵥ (Y *ᵥ z) : ℝ) : ℂ) / 2))
    (hl : |w ⬝ᵥ u| < 1) (z : Fin n → ℝ) :
    χ z = Complex.exp (-((z ⬝ᵥ ((Y + (1 / (1 - (w ⬝ᵥ u) ^ 2)) •
      (vecMulVec u w * Y * (vecMulVec u w)ᵀ)) *ᵥ z) : ℝ) : ℂ) / 2) := by
  set l := w ⬝ᵥ u with hl_def
  set c := w ⬝ᵥ (Y *ᵥ w) with hc_def
  have hl2 : 1 - l ^ 2 ≠ 0 := by
    have : l ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg l]
    linarith
  have hl2C : (1 - (l : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hl2
  -- `g = χ / (candidate Gaussian)` on the line through `w` is invariant under `s ↦ λ s`.
  set g : ℝ → ℂ := fun s => χ (s • w) * Complex.exp ((s ^ 2 * c / (2 * (1 - l ^ 2)) : ℝ) : ℂ)
    with hg_def
  have hg : ∀ s, g s = g (l * s) := fun s => by
    simp only [g]
    rw [line_fixed u w Y χ hfix s, mul_assoc, ← Complex.exp_add, mul_comm s l, ← hc_def]
    congr 2
    push_cast
    field_simp
    ring
  have hgm : ∀ s : ℝ, ∀ m : ℕ, g s = g (l ^ m * s) := fun s m => by
    induction m with
    | zero => simp
    | succ m ih => rw [ih, hg, pow_succ, mul_comm (l ^ m) l, mul_assoc]
  have hgc : Continuous g := by
    simp only [g]
    fun_prop
  have g0 : g 0 = 1 := by simp [g, h0]
  -- Iterating, `λᵐ s → 0`, so `g s = g 0 = 1`.
  have hline : ∀ s, g s = 1 := fun s => by
    have lim : Tendsto (fun m : ℕ => g (l ^ m * s)) atTop (𝓝 (g 0)) :=
      (hgc.tendsto 0).comp (by
        simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hl).mul_const s)
    simp_rw [← hgm s] at lim
    rw [g0] at lim
    exact tendsto_nhds_unique tendsto_const_nhds lim
  have hquad : z ⬝ᵥ ((Y + (1 / (1 - l ^ 2)) • (vecMulVec u w * Y * (vecMulVec u w)ᵀ)) *ᵥ z) =
      z ⬝ᵥ (Y *ᵥ z) + (1 / (1 - l ^ 2)) * ((u ⬝ᵥ z) ^ 2 * c) := by
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, conj_quadratic,
      smul_eq_mul]
  have hχ : χ ((u ⬝ᵥ z) • w) =
      Complex.exp (((-((u ⬝ᵥ z) ^ 2 * c / (2 * (1 - l ^ 2)))) : ℝ) : ℂ) := by
    have e := hline (u ⬝ᵥ z)
    simp only [g] at e
    rw [← mul_one (χ _), ← Complex.exp_zero,
      ← sub_self (((u ⬝ᵥ z) ^ 2 * c / (2 * (1 - l ^ 2)) : ℝ) : ℂ), sub_eq_add_neg,
      Complex.exp_add, ← mul_assoc, e, one_mul]
    push_cast
    ring_nf
  rw [hfix z, outer_transpose_mulVec, hχ, ← Complex.exp_add, hquad]
  congr 1
  push_cast
  field_simp
  ring

/-- **No invariant state when the loop does not contract.** If `|λ| ≥ 1`, `Y` is positive definite,
and `χ` is continuous with `χ 0 = 1`, `‖χ‖ ≤ 1` and `χ z = χ (Kᵀ z) · exp(-zᵀ Y z / 2)`, we reach a
contradiction: on the line through `w` the Gaussian factors pile up, forcing `χ (s w) = 0` for
`s ≠ 0`, which is incompatible with continuity at `0`. -/
theorem no_fixed_state (u w : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (hY : ∀ z, z ≠ 0 → 0 < z ⬝ᵥ (Y *ᵥ z))
    (χ : (Fin n → ℝ) → ℂ) (hbound : ∀ z, ‖χ z‖ ≤ 1) (hcont : Continuous χ) (h0 : χ 0 = 1)
    (hfix : ∀ z, χ z = χ ((vecMulVec u w)ᵀ *ᵥ z) * Complex.exp (-((z ⬝ᵥ (Y *ᵥ z) : ℝ) : ℂ) / 2))
    (hl : 1 ≤ |w ⬝ᵥ u|) : False := by
  set l := w ⬝ᵥ u with hl_def
  set c := w ⬝ᵥ (Y *ᵥ w) with hc_def
  have hw : w ≠ 0 := by
    intro hw0
    rw [hl_def, hw0, zero_dotProduct, abs_zero] at hl
    linarith
  have hc : 0 < c := hY w hw
  have hl2 : 1 ≤ l ^ 2 := by rw [← sq_abs]; nlinarith
  -- After `M` laps along the line, `‖χ (s w)‖ ≤ exp(-s² c/2)ᴹ`.
  have hdecay : ∀ M : ℕ, ∀ s : ℝ, ‖χ (s • w)‖ ≤ Real.exp (-(s ^ 2 * c) / 2) ^ M := by
    intro M
    induction M with
    | zero => intro s; simpa using hbound _
    | succ M ih =>
      intro s
      rw [line_fixed u w Y χ hfix s, norm_mul, Complex.norm_exp_ofReal, pow_succ]
      have hle : Real.exp (-((s * l) ^ 2 * c) / 2) ≤ Real.exp (-(s ^ 2 * c) / 2) := by
        rw [Real.exp_le_exp]
        have : s ^ 2 * c ≤ (s * l) ^ 2 * c := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg s) hl2) hc.le
        linarith
      exact mul_le_mul_of_nonneg_right ((ih (s * l)).trans
        (pow_le_pow_left₀ (Real.exp_pos _).le hle M)) (Real.exp_pos _).le
  have hzero : ∀ s : ℝ, s ≠ 0 → χ (s • w) = 0 := fun s hs => by
    have hlt : Real.exp (-(s ^ 2 * c) / 2) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < s ^ 2 * c := mul_pos (by positivity) hc
      linarith
    have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt
    exact norm_le_zero_iff.mp (ge_of_tendsto' lim (fun M => hdecay M s))
  -- Continuity at `0` along `s = 1/(k+1)` then gives `1 = χ 0 = 0`.
  have hcl : Continuous (fun s : ℝ => χ (s • w)) := by fun_prop
  have hseq := (hcl.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [Function.comp_def, zero_smul, h0] at hseq
  have hz : (fun k : ℕ => χ ((1 / ((k : ℝ) + 1)) • w)) = fun _ => 0 :=
    funext fun k => hzero _ (by positivity)
  rw [hz] at hseq
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hseq)

/-- The Gaussian characteristic function `z ↦ exp(-zᵀ V z / 2)` is continuous. -/
theorem gaussian_char_continuous (V : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun z : Fin n → ℝ => Complex.exp (-((z ⬝ᵥ (V *ᵥ z) : ℝ) : ℂ) / 2)) := by
  have : Continuous (fun z : Fin n → ℝ => z ⬝ᵥ (V *ᵥ z)) := by
    simp only [dotProduct, mulVec]
    fun_prop
  fun_prop

/-- Any covariance fixed by `V ↦ K V Kᵀ + Y` gives a Gaussian characteristic function that satisfies
the channel's fixed-point equation `χ z = χ (Kᵀ z) · exp(-zᵀ Y z / 2)`. -/
theorem gaussian_char_fixed (K Y V : Matrix (Fin n) (Fin n) ℝ) (hfp : K * V * Kᵀ + Y = V)
    (z : Fin n → ℝ) :
    Complex.exp (-((z ⬝ᵥ (V *ᵥ z) : ℝ) : ℂ) / 2) =
      Complex.exp (-(((Kᵀ *ᵥ z) ⬝ᵥ (V *ᵥ (Kᵀ *ᵥ z)) : ℝ) : ℂ) / 2) *
        Complex.exp (-((z ⬝ᵥ (Y *ᵥ z) : ℝ) : ℂ) / 2) := by
  rw [← Complex.exp_add]
  congr 1
  have h1 : z ⬝ᵥ ((K * V * Kᵀ) *ᵥ z) = (Kᵀ *ᵥ z) ⬝ᵥ (V *ᵥ (Kᵀ *ᵥ z)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have key : z ⬝ᵥ (V *ᵥ z) = (Kᵀ *ᵥ z) ⬝ᵥ (V *ᵥ (Kᵀ *ᵥ z)) + z ⬝ᵥ (Y *ᵥ z) := by
    conv_lhs => rw [← hfp]
    rw [add_mulVec, dotProduct_add, h1]
  rw [key]; push_cast; ring

/-- **Existence of the invariant state.** For `|λ| < 1` the Gaussian characteristic function with
covariance `V* = Y + (1-λ²)⁻¹ K Y Kᵀ` is continuous, equals `1` at `0` and satisfies the fixed-point
equation; with `fixed_state_unique` it is the one and only invariant state. -/
theorem fixed_state_exists (u w : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) (hl : |w ⬝ᵥ u| < 1) :
    let V := Y + (1 / (1 - (w ⬝ᵥ u) ^ 2)) • (vecMulVec u w * Y * (vecMulVec u w)ᵀ)
    let χ : (Fin n → ℝ) → ℂ := fun z => Complex.exp (-((z ⬝ᵥ (V *ᵥ z) : ℝ) : ℂ) / 2)
    Continuous χ ∧ χ 0 = 1 ∧
      ∀ z, χ z = χ ((vecMulVec u w)ᵀ *ᵥ z) * Complex.exp (-((z ⬝ᵥ (Y *ᵥ z) : ℝ) : ℂ) / 2) := by
  intro V χ
  have hl2 : (w ⬝ᵥ u) ^ 2 ≠ 1 := by
    intro e
    have : |w ⬝ᵥ u| ^ 2 = 1 := by rw [sq_abs, e]
    nlinarith [abs_nonneg (w ⬝ᵥ u)]
  exact ⟨gaussian_char_continuous V, by simp [χ],
    fun z => gaussian_char_fixed _ Y V (rank_one_fixed_point u w Y hl2) z⟩

end FixedState

/-! ## Holevo–Werner consequences for one mode -/

/-- **Projection crossover needs noise.** If the crossover map is a projection (`det K = 0`), the
Holevo–Werner condition `|1 - det K|/2 ≤ √(det Y)` forces `det Y ≥ 1/4`. -/
theorem hw_projection (K Y : Matrix (Fin 2) (Fin 2) ℝ)
    (hHW : |1 - K.det| / 2 ≤ Real.sqrt Y.det) (hK : K.det = 0) : 1 / 4 ≤ Y.det := by
  rw [hK, sub_zero, abs_one] at hHW
  have := (Real.le_sqrt' (by norm_num : (0 : ℝ) < 1 / 2)).mp hHW
  linarith

/-- **Noise in every quadrature.** If `Y = [[a, c], [c, b]]` has `a ≥ 0` and `ab - c² ≥ 1/4`, its
quadratic form is strictly positive on every nonzero `(x, y)`. -/
theorem noise_every_quadrature (a b c x y : ℝ) (ha : 0 ≤ a) (hdet : 1 / 4 ≤ a * b - c ^ 2)
    (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < a * x ^ 2 + 2 * c * x * y + b * y ^ 2 := by
  have hapos : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · subst h; nlinarith [sq_nonneg c]
  have key : a * (a * x ^ 2 + 2 * c * x * y + b * y ^ 2) =
      (a * x + c * y) ^ 2 + (a * b - c ^ 2) * y ^ 2 := by ring
  rcases hxy with hx | hy
  · by_cases hy : y = 0
    · subst hy
      have : 0 < x ^ 2 := by positivity
      nlinarith
    · have : 0 < y ^ 2 := by positivity
      have h2 : 0 < a * (a * x ^ 2 + 2 * c * x * y + b * y ^ 2) := by
        rw [key]; nlinarith [sq_nonneg (a * x + c * y)]
      exact pos_of_mul_pos_right h2 ha
  · have : 0 < y ^ 2 := by positivity
    have h2 : 0 < a * (a * x ^ 2 + 2 * c * x * y + b * y ^ 2) := by
      rw [key]; nlinarith [sq_nonneg (a * x + c * y)]
    exact pos_of_mul_pos_right h2 ha

end CircularTime.Recurrence
