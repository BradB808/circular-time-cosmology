import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Confrontation with data (paper, Sec. 6)

The logical skeleton of the falsification. The physical inputs — that Planck measures a nonzero
primordial spectrum `P(k)` on scales where the intra-aeon ΛCDM transfer satisfies `|T(k)| < 1` —
enter as explicit hypotheses; Lean checks that the conclusions follow.

* `GA_condition_alpha_one`   — Gould–Afshordi's condition `P(k/α) = P(k)|T(k)|²` at `α = 1`.
* `unit_transfer_on_support` — exact self-similarity forces `|T(k)|² = 1` wherever `P(k) ≠ 0`.
* `exact_selfSimilarity_excluded` — one measured mode with `P ≠ 0`, `|T|² ≠ 1` refutes it.
* `crossover_cannot_rescue`  — with the derived crossover transfer `T_cross = 1` the loop transfer is `T`.
* `inherited_spectrum_fades` — without regeneration, `P_N = P₀ |T|^{2N} → 0` where `|T| < 1`.
* `tensor_corollary`         — `|T_h| < 1` on re-entering modes forces `P_h = 0` (hence `r = 0`).

Here `T k ^ 2` stands for `|T(k)|²` (apply the statements to `|T|`).
-/

open Filter Topology

namespace CircularTime.Data

/-- Gould–Afshordi's consistency condition `P(α⁻¹k) = P(k)|T(k)|²` at `α = 1` is
`P(k)(1 - |T(k)|²) = 0`. -/
theorem GA_condition_alpha_one (P T : ℝ → ℝ) (k : ℝ) (h : P (k / 1) = P k * T k ^ 2) :
    P k * (1 - T k ^ 2) = 0 := by
  rw [div_one] at h
  linear_combination h

/-- Exact self-similarity forces `|T|² = 1` on the support of `P`. -/
theorem unit_transfer_on_support {P T : ℝ} (h : P * (1 - T ^ 2) = 0) (hP : P ≠ 0) : T ^ 2 = 1 := by
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 hP
  · linarith

/-- **Structural exclusion.** If the primordial spectrum is nonzero at a single wavenumber where
the intra-aeon transfer has `|T(k)|² ≠ 1`, the exact self-similarity condition fails. -/
theorem exact_selfSimilarity_excluded (P T : ℝ → ℝ) (k : ℝ) (hP : P k ≠ 0) (hT : T k ^ 2 ≠ 1) :
    ¬ ∀ k, P k * (1 - T k ^ 2) = 0 :=
  fun h => hT (unit_transfer_on_support (h k) hP)

/-- The derived crossover transfer is exactly `1`, so it multiplies the loop transfer trivially
and cannot compensate an intra-aeon deficit. -/
theorem crossover_cannot_rescue (T : ℝ) : (T * 1) ^ 2 = T ^ 2 := by ring

/-- Compensation would require `|T_cross|² = |T|⁻²`, which differs from `1` whenever `|T|² ≠ 1`. -/
theorem compensation_requires_amplification {T : ℝ} (hT0 : T ≠ 0) (hT : T ^ 2 ≠ 1) :
    (T ^ 2)⁻¹ ≠ 1 := by
  intro h
  apply hT
  have h2 : T ^ 2 ≠ 0 := pow_ne_zero 2 hT0
  calc T ^ 2 = ((T ^ 2)⁻¹)⁻¹ := (inv_inv _).symm
    _ = 1 := by rw [h, inv_one]

/-- **Fading.** Without closure an inherited spectrum fades lap over lap where `|T| < 1`. -/
theorem inherited_spectrum_fades (P₀ T : ℝ) (hT : |T| < 1) :
    Tendsto (fun N : ℕ => P₀ * (T ^ 2) ^ N) atTop (𝓝 0) := by
  have h0 : 0 ≤ T ^ 2 := sq_nonneg T
  have h1 : T ^ 2 < 1 := by
    have : |T| ^ 2 < 1 := by
      have ha : 0 ≤ |T| := abs_nonneg T
      nlinarith
    rwa [sq_abs] at this
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul P₀
  simpa using this

/-- **Tensor corollary.** If a re-entering tensor mode has `|T_h|² < 1`, exact self-similarity
forces the primordial tensor power there to vanish, `P_h = 0` (so `r = 0`). -/
theorem tensor_corollary {P_h T_h : ℝ} (hTh : T_h ^ 2 < 1) (h : P_h * (1 - T_h ^ 2) = 0) :
    P_h = 0 := by
  have hne : 1 - T_h ^ 2 ≠ 0 := by linarith
  rcases mul_eq_zero.mp h with h0 | h0
  · exact h0
  · exact absurd h0 hne

end CircularTime.Data
