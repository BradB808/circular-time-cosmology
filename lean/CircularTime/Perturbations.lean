import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Perturbations across the crossover (paper, Sec. 5)

Tensor modes `h(η)` obey `h'' + 2(a'/a) h' + k² h = 0` in conformal time.
* de Sitter side, `a ∝ -1/η̃`: `h'' - (2/η) h' + k² h = 0`, with the frozen branch
  `h_f = cos kη + kη sin kη` and the decaying branch `h_d = sin kη - kη cos kη`.
* radiation side, `a ∝ η`: `h'' + (2/η) h' + k² h = 0`, with the regular branch
  `j₀(kη) = sin kη / kη`.

Formalized here:
* `frozen_solves`, `decaying_solves`, `j0_solves` — the three mode functions solve their equations.
* `frozen_data_at_zero`, `decaying_data_at_zero`, `j0_tendsto_one` — Cauchy data at the crossover:
  the frozen branch arrives with `(h, h') = (1, 0)`, the decaying branch with `(0, 0)` (derivatives as
  `HasDerivAt`), and the regular radiation branch leaves with `h → 1`. These are the ingredients of the
  unit transfer `T_h = 1` (Eq. (Th)); the matching argument itself (regular-singular-point theory and
  the selection of the regular branch) is not formalized.
* `frozen_solves_deriv` — the frozen-branch equation stated with `deriv`.
* `frobenius_*` — indicial roots `{0, 3}` (de Sitter), `{0, -1}` (radiation), the exponent
  difference `√33` of Meissner–Penrose Eq. (87) against `3` for the planar TT problem, and the
  fact that no power rescaling relates them.
-/

noncomputable section

open Real Filter Topology

namespace CircularTime.Perturbations

/-- Frozen de Sitter branch `h_f(η) = cos(kη) + kη sin(kη)`. -/
def hf (k η : ℝ) : ℝ := cos (k * η) + k * η * sin (k * η)

/-- Decaying de Sitter branch `h_d(η) = sin(kη) - kη cos(kη)`. -/
def hd (k η : ℝ) : ℝ := sin (k * η) - k * η * cos (k * η)

theorem hasDerivAt_hf (k η : ℝ) : HasDerivAt (hf k) (k ^ 2 * η * cos (k * η)) η := by
  have h1 : HasDerivAt (fun η => k * η) k η := by simpa using (hasDerivAt_id η).const_mul k
  have h := h1.cos.add (h1.mul h1.sin)
  unfold hf
  exact h.congr_deriv (by ring)

theorem hasDerivAt_hf' (k η : ℝ) :
    HasDerivAt (fun η => k ^ 2 * η * cos (k * η))
      (k ^ 2 * cos (k * η) - k ^ 3 * η * sin (k * η)) η := by
  have h1 : HasDerivAt (fun η => k * η) k η := by simpa using (hasDerivAt_id η).const_mul k
  have h2 : HasDerivAt (fun η => k ^ 2 * η) (k ^ 2) η := by
    simpa using (hasDerivAt_id η).const_mul (k ^ 2)
  exact (h2.mul h1.cos).congr_deriv (by ring)

/-- **The frozen branch solves the de Sitter tensor equation** `h'' - (2/η)h' + k²h = 0`. -/
theorem frozen_solves (k η : ℝ) (hη : η ≠ 0) :
    (k ^ 2 * cos (k * η) - k ^ 3 * η * sin (k * η)) - (2 / η) * (k ^ 2 * η * cos (k * η))
      + k ^ 2 * hf k η = 0 := by
  unfold hf
  field_simp
  ring

theorem hasDerivAt_hd (k η : ℝ) : HasDerivAt (hd k) (k ^ 2 * η * sin (k * η)) η := by
  have h1 : HasDerivAt (fun η => k * η) k η := by simpa using (hasDerivAt_id η).const_mul k
  have h := h1.sin.sub (h1.mul h1.cos)
  unfold hd
  exact h.congr_deriv (by ring)

theorem hasDerivAt_hd' (k η : ℝ) :
    HasDerivAt (fun η => k ^ 2 * η * sin (k * η))
      (k ^ 2 * sin (k * η) + k ^ 3 * η * cos (k * η)) η := by
  have h1 : HasDerivAt (fun η => k * η) k η := by simpa using (hasDerivAt_id η).const_mul k
  have h2 : HasDerivAt (fun η => k ^ 2 * η) (k ^ 2) η := by
    simpa using (hasDerivAt_id η).const_mul (k ^ 2)
  exact (h2.mul h1.sin).congr_deriv (by ring)

/-- **The decaying branch solves the de Sitter tensor equation.** -/
theorem decaying_solves (k η : ℝ) (hη : η ≠ 0) :
    (k ^ 2 * sin (k * η) + k ^ 3 * η * cos (k * η)) - (2 / η) * (k ^ 2 * η * sin (k * η))
      + k ^ 2 * hd k η = 0 := by
  unfold hd
  field_simp
  ring

/-- **The frozen branch solves the de Sitter equation**, stated with `deriv`. -/
theorem frozen_solves_deriv (k η : ℝ) (hη : η ≠ 0) :
    deriv (deriv (hf k)) η - (2 / η) * deriv (hf k) η
      + k ^ 2 * hf k η = 0 := by
  have h1 : deriv (hf k) = fun x => k ^ 2 * x * cos (k * x) :=
    funext fun x => (hasDerivAt_hf k x).deriv
  rw [h1, (hasDerivAt_hf' k η).deriv]
  exact frozen_solves k η hη

/-- Crossover data of the frozen branch: `h_f(0) = 1` and `h_f'(0) = 0`. -/
theorem frozen_data_at_zero (k : ℝ) : hf k 0 = 1 ∧ HasDerivAt (hf k) 0 0 := by
  refine ⟨by simp [hf], ?_⟩
  simpa using hasDerivAt_hf k 0

/-- Crossover data of the decaying branch: `h_d(0) = 0` and `h_d'(0) = 0` — it is erased. -/
theorem decaying_data_at_zero (k : ℝ) : hd k 0 = 0 ∧ HasDerivAt (hd k) 0 0 := by
  refine ⟨by simp [hd], ?_⟩
  simpa using hasDerivAt_hd k 0

/-- The frozen branch is continuous, so `h_f → 1` as `η → 0`. -/
theorem frozen_tendsto_one (k : ℝ) : Tendsto (hf k) (𝓝 0) (𝓝 1) := by
  have hc : Continuous (hf k) := by unfold hf; fun_prop
  simpa [hf] using hc.tendsto 0

/-! ### The radiation side -/

/-- `u(η) = η h(η) = sin(kη)/k` solves `u'' + k² u = 0`; with `h = u/η`,
`h'' + (2/η) h' + k² h = (u'' + k² u)/η`. We verify the regular branch directly. -/
def j0k (k η : ℝ) : ℝ := sin (k * η) / (k * η)

theorem hasDerivAt_j0k (k η : ℝ) (hk : k ≠ 0) (hη : η ≠ 0) :
    HasDerivAt (j0k k) ((k * η * (k * cos (k * η)) - sin (k * η) * k) / (k * η) ^ 2) η := by
  have h1 : HasDerivAt (fun η => k * η) k η := by simpa using (hasDerivAt_id η).const_mul k
  have h := h1.sin.div h1 (mul_ne_zero hk hη)
  unfold j0k
  exact h.congr_deriv (by ring)

/-- The first derivative simplified: `j₀' = (kη cos kη - sin kη)/(k η²)`. -/
theorem j0k_deriv_eq (k η : ℝ) (hk : k ≠ 0) (hη : η ≠ 0) :
    (k * η * (k * cos (k * η)) - sin (k * η) * k) / (k * η) ^ 2
      = (k * η * cos (k * η) - sin (k * η)) / (k * η ^ 2) := by
  field_simp

theorem hasDerivAt_j0k' (k η : ℝ) (hk : k ≠ 0) (hη : η ≠ 0) :
    HasDerivAt (fun η => (k * η * cos (k * η) - sin (k * η)) / (k * η ^ 2))
      (((k * cos (k * η) + k * η * (-(sin (k * η)) * k) - cos (k * η) * k) * (k * η ^ 2)
        - (k * η * cos (k * η) - sin (k * η)) * (k * (2 * η))) / (k * η ^ 2) ^ 2) η := by
  have h1 : HasDerivAt (fun η => k * η) k η := by simpa using (hasDerivAt_id η).const_mul k
  have hnum := (h1.mul h1.cos).sub h1.sin
  have hden : HasDerivAt (fun η => k * η ^ 2) (k * (2 * η)) η :=
    ((hasDerivAt_pow 2 η).const_mul k).congr_deriv (by push_cast; ring)
  have h := hnum.div hden (by positivity)
  exact h.congr_deriv (by simp only [Pi.sub_apply, Pi.mul_apply])

/-- **The regular radiation branch solves** `h'' + (2/η)h' + k²h = 0`. -/
theorem j0_solves (k η : ℝ) (hk : k ≠ 0) (hη : η ≠ 0) :
    ((k * cos (k * η) + k * η * (-(sin (k * η)) * k) - cos (k * η) * k) * (k * η ^ 2)
        - (k * η * cos (k * η) - sin (k * η)) * (k * (2 * η))) / (k * η ^ 2) ^ 2
      + (2 / η) * ((k * η * cos (k * η) - sin (k * η)) / (k * η ^ 2))
      + k ^ 2 * j0k k η = 0 := by
  unfold j0k
  field_simp
  ring

/-- The regular branch leaves the crossover with `h → 1` (it is `sinc(kη)`). -/
theorem j0_tendsto_one (k : ℝ) : Tendsto (fun η => sinc (k * η)) (𝓝 0) (𝓝 1) := by
  have hc : Continuous fun η => sinc (k * η) := continuous_sinc.comp (continuous_const.mul continuous_id)
  simpa using hc.tendsto 0

theorem j0k_eq_sinc (k η : ℝ) (hk : k ≠ 0) (hη : η ≠ 0) : j0k k η = sinc (k * η) := by
  rw [j0k, sinc_of_ne_zero (mul_ne_zero hk hη)]

/-! ### Frobenius exponents -/

/-- de Sitter tensor equation `h'' - (2/η)h' + k²h = 0`: indicial polynomial `r(r-1) - 2r`,
roots `{0, 3}`. -/
theorem frobenius_deSitter (r : ℝ) : r * (r - 1) - 2 * r = 0 ↔ r = 0 ∨ r = 3 := by
  constructor
  · intro h
    have : r * (r - 3) = 0 := by linarith [h]
    rcases mul_eq_zero.mp this with h0 | h0
    · left; exact h0
    · right; linarith
  · rintro (h | h) <;> subst h <;> ring

/-- Radiation tensor equation `h'' + (2/η)h' + k²h = 0`: roots `{0, -1}`. -/
theorem frobenius_radiation (r : ℝ) : r * (r - 1) + 2 * r = 0 ↔ r = 0 ∨ r = -1 := by
  constructor
  · intro h
    have : r * (r + 1) = 0 := by linarith [h]
    rcases mul_eq_zero.mp this with h0 | h0
    · left; exact h0
    · right; linarith
  · rintro (h | h) <;> subst h <;> ring

/-- Meissner–Penrose Eq. (87), `F'' + (k² - 8/η²)F = 0`: indicial `r(r-1) - 8 = 0`, roots
`(1 ± √33)/2`, exponent difference `√33`. -/
theorem frobenius_MP (r : ℝ) :
    r * (r - 1) - 8 = 0 ↔ r = (1 + √33) / 2 ∨ r = (1 - √33) / 2 := by
  have h33 : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have : (r - (1 + √33) / 2) * (r - (1 - √33) / 2) = 0 := by nlinarith [h33]
    rcases mul_eq_zero.mp this with h0 | h0
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> subst h <;> nlinarith [h33]

/-- Planar TT problem in the canonical variable `v = a h`, `v'' + (k² - 2/η²)v = 0`:
roots `{2, -1}`, exponent difference `3`. -/
theorem frobenius_TT (r : ℝ) : r * (r - 1) - 2 = 0 ↔ r = 2 ∨ r = -1 := by
  constructor
  · intro h
    have : (r - 2) * (r + 1) = 0 := by linarith [h]
    rcases mul_eq_zero.mp this with h0 | h0
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> subst h <;> ring

/-- A rescaling `F = η^p × (solution)` shifts both indicial roots by `p` and so preserves their
difference; since `√33 ≠ 3`, no such rescaling relates the two equations. -/
theorem exponent_difference_invariant (r₁ r₂ p : ℝ) : (r₁ + p) - (r₂ + p) = r₁ - r₂ := by ring

theorem sqrt33_ne_three : √33 ≠ 3 := by
  intro h
  have := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by norm_num)] at this
  norm_num at this

theorem MP_difference : (1 + √33) / 2 - (1 - √33) / 2 = √33 := by ring

end CircularTime.Perturbations
