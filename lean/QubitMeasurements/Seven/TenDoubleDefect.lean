import QubitMeasurements.Seven.TenDoubleMatrix

/-! The complete signed-triangle defect, with six nonnegative payments.
The ten retained caps suffice for the identity. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

open Thirteen.A4 (Directions frame_square trace_free budget errorSq)
open Thirteen.Twin (image corr)

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Fin 6
set_option maxHeartbeats 1400000

variable {T : MatrixTest} {S : Finset (Fin 64)} {x : Fin 7 → V} {u : I → V}

theorem diagonal (h : Calibrated T S) (hx : Transport.Exact x S) :
    (∑ i, corr T.tri (charge T x) i i) = 3 * ((1 - ∑ i, ‖merged x i‖^2)/2) := by
  have hd : (∑ i, charge T x i) = (1 - ∑ i, ‖merged x i‖^2)/2 := by
    simpa using interpolation h hx 0 0
  have ht (k : I) : ∑ i, (T.tri k i : ℝ)*(T.tri k i : ℝ) = 3 := by
    simp only [← sq]
    exact_mod_cast (h.2.1 k)
  rw [← hd,mul_comm,Finset.sum_mul]
  unfold corr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum,ht]

theorem contract (h : Calibrated T S) (hx : Transport.Exact x S)
    (hu : Directions (merged x) u) :
    (∑ i, ∑ j, ⟪merged x i,merged x j⟫ * ⟪u i,u j⟫) +
    (∑ i, ∑ j, corr T.tri (charge T x) i j * ⟪u i,u j⟫) =
    (∑ i, ‖merged x i‖^2) + ∑ i, corr T.tri (charge T x) i i := by
  have off (i j : I) (hij : i ≠ j) :
      corr T.tri (charge T x) i j = -⟪merged x i,merged x j⟫ := by
    simpa [corr,hij] using interpolation h hx i j
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · simp only [real_inner_self_eq_norm_sq,hu.unit,one_pow,mul_one]
  · intro j _ hj
    simp [off _ _ hj.symm]
  · simp

theorem correction (T : MatrixTest) (x : Fin 7 → V) (u : I → V) :
    (∑ i, ∑ j, corr T.tri (charge T x) i j * ⟪u i,u j⟫) =
      ∑ k, charge T x k * ‖image (T.tri k) u‖^2 := by
  calc
    _ = ∑ i, ∑ k, ∑ j, charge T x k *
        ((T.tri k i : ℝ) * T.tri k j) * ⟪u i,u j⟫ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [corr,Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← real_inner_self_eq_norm_sq,image,sum_inner]
      simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,
        Finset.mul_sum,mul_assoc,mul_left_comm]

theorem defect (h : Calibrated T S) (hx : Transport.Exact x S)
    (hu : Directions (merged x) u) :
    budget (merged x) = 2 * errorSq (merged x) u +
      2 * ∑ k, charge T x k * ‖image (T.tri k) u‖^2 := by
  have he := contract h hx hu
  rw [frame_square hu,correction,diagonal h hx] at he
  rw [budget,trace_free hu]
  linarith only [he]

theorem defect1794 (hx : Transport.Exact x S1794) (hu : Directions (merged x) u) :
    budget (merged x) = 2 * errorSq (merged x) u +
      2 * ∑ k, charge test1794 x k * ‖image (test1794.tri k) u‖^2 :=
  defect checked1794 hx hu

theorem defect2170 (hx : Transport.Exact x S2170) (hu : Directions (merged x) u) :
    budget (merged x) = 2 * errorSq (merged x) u +
      2 * ∑ k, charge test2170 x k * ‖image (test2170.tri k) u‖^2 :=
  defect checked2170 hx hu

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
