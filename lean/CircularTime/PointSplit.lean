import CircularTime.VacuumStress
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The per-image point-split tensor (paper, Eq. (perimage) and Appendix A)

The Hadamard (symmetrized two-point) function of the massless field is `G = 1/(4π² Q(u))`,
`Q(u) = η_{αβ}uᵅuᵝ`, `u = x - x' - s`. Along a two-parameter coordinate slice
`u ↦ u + a e_μ + b e_ν`,
`Q = Q₀ + 2a u_μ + 2b u_ν + a² η_μμ + b² η_νν + 2ab η_μν` (lowered components `u_μ`).
We compute the mixed second partial `∂_μ∂_ν (1/Q)` at `a = b = 0` as two one-variable derivatives,
show `□(1/Q) = 0` off the light cone, and show that the point-split stress
`T_μν = -∂_μ∂_ν G` is exactly the per-image tensor `Vacuum.theta`, for every curvature coupling ξ.
-/

noncomputable section
open Real

namespace CircularTime.PointSplit

/-- `Q(u + a e_μ + b e_ν)` written out. -/
def Qs (Q0 uμ uν eμμ eνν eμν a b : ℝ) : ℝ :=
  Q0 + 2 * a * uμ + 2 * b * uν + a ^ 2 * eμμ + b ^ 2 * eνν + 2 * a * b * eμν

/-- Inner derivative: `∂_b (1/Q)` at `b = 0` is `-(2u_ν + 2a η_μν)/Q(a,0)²`. -/
theorem inner_deriv (Q0 uμ uν eμμ eνν eμν a : ℝ) (hQ : Qs Q0 uμ uν eμμ eνν eμν a 0 ≠ 0) :
    HasDerivAt (fun b => 1 / Qs Q0 uμ uν eμμ eνν eμν a b)
      (-(2 * uν + 2 * a * eμν) / (Qs Q0 uμ uν eμμ eνν eμν a 0) ^ 2) 0 := by
  have hpoly : HasDerivAt (fun b => Qs Q0 uμ uν eμμ eνν eμν a b) (2 * uν + 2 * a * eμν) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * uν + 2 * a * eμν)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul eνν)).const_add (Q0 + 2 * a * uμ + a ^ 2 * eμμ)
    refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Qs, Pi.add_apply]
    ring
  have h := hpoly.inv hQ
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp only [Pi.inv_apply, one_div]

/-- Outer derivative: `∂_a` of the inner result at `a = 0` is `-2η_μν/Q₀² + 8u_μu_ν/Q₀³`. -/
theorem outer_deriv (Q0 uμ uν eμμ eνν eμν : ℝ) (hQ : Q0 ≠ 0) :
    HasDerivAt (fun a => -(2 * uν + 2 * a * eμν) / (Qs Q0 uμ uν eμμ eνν eμν a 0) ^ 2)
      (-2 * eμν / Q0 ^ 2 + 8 * uμ * uν / Q0 ^ 3) 0 := by
  have hD : HasDerivAt (fun a => Qs Q0 uμ uν eμμ eνν eμν a 0) (2 * uμ) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * uμ)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul eμμ)).const_add Q0
    refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Qs, Pi.add_apply]
    ring
  have hD2 : HasDerivAt (fun a => (Qs Q0 uμ uν eμμ eνν eμν a 0) ^ 2) (2 * Q0 * (2 * uμ)) 0 := by
    have h := hD.pow 2
    have hQ0 : Qs Q0 uμ uν eμμ eνν eμν 0 0 = Q0 := by simp [Qs]
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · rw [hQ0]
      push_cast
      ring
    · simp only [Pi.pow_apply]
  have hN : HasDerivAt (fun a : ℝ => -(2 * uν + 2 * a * eμν)) (-(2 * eμν)) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * eμν)).const_add (2 * uν)).neg
    refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.neg_apply]
    ring
  have hQ0 : Qs Q0 uμ uν eμμ eνν eμν 0 0 = Q0 := by simp [Qs]
  have hne : (Qs Q0 uμ uν eμμ eνν eμν 0 0) ^ 2 ≠ 0 := by rw [hQ0]; exact pow_ne_zero 2 hQ
  have h := hN.div hD2 hne
  refine h.congr_deriv ?_
  rw [hQ0]
  field_simp
  ring

/-- **Per-image point-split tensor.** With `G = 1/(4π²Q)` the point-split stress `-∂_μ∂_ν G`
evaluated with the mixed partial of `outer_deriv` is exactly `Vacuum.theta Q₀ η_μν (u_μ u_ν)`,
the per-image tensor of paper Eq. (perimage) (at coincidence `u = -s`, so `u_μu_ν = s_μs_ν`). -/
theorem pointsplit_eq_theta (Q0 uμ uν eμν : ℝ) (hQ : Q0 ≠ 0) :
    -(1 / (4 * π ^ 2)) * (-2 * eμν / Q0 ^ 2 + 8 * uμ * uν / Q0 ^ 3)
      = Vacuum.theta Q0 eμν (uμ * uν) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  simp only [Vacuum.theta]
  field_simp
  ring

/-- **Each image term solves the wave equation off its light cone**: with lowered components
`u₀,…,u₃`, `Q₀ = -u₀² + u₁² + u₂² + u₃²` and `η^{μμ}η_μμ = 1`,
`□(1/Q) = Σ_μ η^{μμ}(-2η_μμ/Q₀² + 8u_μ²/Q₀³) = 0`. -/
theorem box_inv_Q_eq_zero (u0 u1 u2 u3 Q0 : ℝ) (hQdef : Q0 = -u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2)
    (hQ : Q0 ≠ 0) :
    (-1) * (-2 * (-1) / Q0 ^ 2 + 8 * u0 * u0 / Q0 ^ 3)
      + (-2 * 1 / Q0 ^ 2 + 8 * u1 * u1 / Q0 ^ 3)
      + (-2 * 1 / Q0 ^ 2 + 8 * u2 * u2 / Q0 ^ 3)
      + (-2 * 1 / Q0 ^ 2 + 8 * u3 * u3 / Q0 ^ 3) = 0 := by
  field_simp
  rw [hQdef]
  ring

/-- **Independence of the curvature coupling.** For `G(x - x')`, `∂_μ∂'_ν G = -G_μν` and
`∂'_μ∂'_ν G = G_μν`; the point-split improved stress
`(1-2ξ)∂_μ∂'_νG + (2ξ-1/2)η_μν η^{ρσ}∂_ρ∂'_σG - ξ(∂_μ∂_ν + ∂'_μ∂'_ν)G`
equals `-G_μν` for every `ξ` once `□G = 0` (which `box_inv_Q_eq_zero` supplies). -/
theorem stress_xi_independent (ξ Gμν ημν boxG : ℝ) (hbox : boxG = 0) :
    (1 - 2 * ξ) * (-Gμν) + (2 * ξ - 1 / 2) * ημν * (-boxG) - ξ * (Gμν + Gμν) = -Gμν := by
  rw [hbox]
  ring

end CircularTime.PointSplit
