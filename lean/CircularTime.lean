import CircularTime.Geometry
import CircularTime.VacuumStress
import CircularTime.PointSplit
import CircularTime.StateTheorem
import CircularTime.Seam
import CircularTime.Perturbations
import CircularTime.Data
import CircularTime.Recurrence
import CircularTime.Dilation
import CircularTime.InflationStart

/-!
# Circular time — machine-checked mathematics

Lean 4 / Mathlib formalization accompanying the paper
"Circular time: the quantum vacuum of a conformal-cyclic cosmology, and its confrontation with data".

Every module states which displayed results of the paper it checks and what it leaves out. Physical
inputs that are not mathematics (Huygens' principle, the point-split renormalization prescription,
measured data, effective loop quantum cosmology as a model) enter as explicit hypotheses or as
definitions taken from the paper, never as axioms. No `sorry` is used.
-/
