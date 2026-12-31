import QubitMeasurements.Seven.InterpolationRows
import QubitMeasurements.Seven.MatrixInterpolation
import QubitMeasurements.Seven.LinearTest

/-!
# Interpolation on all eleven chamber tables

Maley, Appendix I. The integer identities determine the real matrix,
both for quadratic sign functions and for the squared slacks of tuples.
-/

namespace QubitSettings.Seven.Census.Interpolation

open Matrix
open Slack (deficit)

local notation "W" => Fin 64
local notation "V3" => EuclideanSpace ℝ (Fin 3)

theorem invertible_chamber (a : Fin 11) : IsUnit (chamber (tope a)) :=
  chamber_unit (table a) (tope a) (integer_rows a)

theorem interpolation_matrix (a : Fin 11) :
    coefficients (table a) = V * (chamber (tope a))⁻¹ :=
  matrix_formula (table a) (tope a) (integer_rows a)

noncomputable def extend (a : Fin 11) (v : Fin 22 → ℝ) (t : W) : ℝ :=
  ∑ k, (table a t k : ℝ) * v k

theorem extend_eq (a : Fin 11) (v : Fin 22 → ℝ) :
    extend a v = V *ᵥ ((chamber (tope a))⁻¹ *ᵥ v) := by
  change coefficients (table a) *ᵥ v = _
  rw [interpolation_matrix, Matrix.mulVec_mulVec]

/-- Every set of 22 real samples extends to a quadratic sign function. -/
theorem extend_form (a : Fin 11) (v : Fin 22 → ℝ) :
    ∃ G, extend a v = form 0 G := by
  let y := (chamber (tope a))⁻¹ *ᵥ v
  let P : Fin 22 → Fin 7 → Fin 7 → ℝ := fun k i j =>
    if i = (pairs k).1 then (if j = (pairs k).2 then -1 else 0) else 0
  have hp (k : Fin 22) (t : W) : form 0 (P k) t = V t k := by
    simp [form, P, V, mul_ite]
  refine ⟨fun i j => ∑ k, P k i j * y k, ?_⟩
  rw [extend_eq]
  funext t
  have h := form_combination (fun _ => 0) P y t
  simp only [zero_mul, Finset.sum_const_zero, hp] at h
  exact h.symm

theorem on_chamber (a : Fin 11) (i k : Fin 22) :
    (table a (tope a i) k : ℝ) = if i = k then 1 else 0 := by
  have h : chamber (tope a) * (chamber (tope a))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_left_inverse
      (left_inverse (table a) (tope a) (integer_rows a)))
  change coefficients (table a) (tope a i) k = _
  rw [interpolation_matrix]
  change (chamber (tope a) * (chamber (tope a))⁻¹) i k = _
  rw [h, Matrix.one_apply]

theorem recover (a : Fin 11) (v : Fin 22 → ℝ) (k : Fin 22) :
    extend a v (tope a k) = v k := by
  simp [extend, on_chamber, ite_mul]

theorem mass_one (a : Fin 11) (t : W) : ∑ k, (table a t k : ℝ) = 1 := by
  have hh : ∀ t : W, feature t 0 0 = 1 := by decide +kernel
  have h := integer_rows a t 0 0
  simp only [hh, mul_one] at h
  exact_mod_cast h

/-- No cap, positivity or rank condition is needed. -/
theorem form_interpolation (a : Fin 11) (c : ℝ) (G : Fin 7 → Fin 7 → ℝ) :
    form c G = extend a (fun k => form c G (tope a k)) := by
  funext t
  have hr (i j : Fin 7) : ∑ k, (table a t k : ℝ) * (feature (tope a k) i j : ℝ) =
      (feature t i j : ℝ) := by exact_mod_cast integer_rows a t i j
  unfold extend form
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [← Finset.sum_mul, mass_one, one_mul]
  congr 1
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, hr]

theorem interpolate_deficit (a : Fin 11) (x : Fin 7 → V3) (t : W) :
    deficit x t = ∑ k, (table a t k : ℝ) * deficit x (tope a k) := by
  rw [deficit_form]
  exact congrFun (form_interpolation a 1 (fun i j => inner ℝ (x i) (x j))) t

end QubitSettings.Seven.Census.Interpolation
