import QubitMeasurements.Seven.CubeWinnerShape

/-! An isometry of the three axes determines the entire tuple. The final symmetry statement uses proper rotations. The orientation is fixed in the retained order. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def axisIndex : Fin 3 → Fin 7 := ![1,3,5]
def unitIndex : Fin 3 → Fin 7 := ![0,1,2]

theorem three_gram (h : Expansion x w) (l : Lengths x w) (i j : Fin 3) :
    inner ℝ (x (axisIndex i)) (x (axisIndex j)) =
    inner ℝ (witness (unitIndex i)) (witness (unitIndex j)) := by
  have e := h.entries
  obtain ⟨h1,h6,h7⟩ := h.zero
  by_cases he : i=j
  · subst j
    have hx : ‖x (axisIndex i)‖^2 = 1/27 := by
      fin_cases i
      · exact l.a
      · exact l.b
      · exact l.c
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,witness_norm,
      if_pos (show (unitIndex i).val < 3 by fin_cases i <;> decide),div_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 27)]
    norm_num
  have hx : inner ℝ (x (axisIndex i)) (x (axisIndex j)) = 0 := by
    have h13 : inner ℝ (x 1) (x 3) = 0 := by rw [e.g13,h1,neg_zero]
    have h15 : inner ℝ (x 1) (x 5) = 0 := e.g15.trans h6
    have h35 : inner ℝ (x 3) (x 5) = 0 := e.g35.trans h7
    fin_cases i <;> fin_cases j
    · exact (he rfl).elim
    · exact h13
    · exact h15
    · exact (real_inner_comm _ _).trans h13
    · exact (he rfl).elim
    · exact h35
    · exact (real_inner_comm _ _).trans h15
    · exact (real_inner_comm _ _).trans h35
    · exact (he rfl).elim
  rw [hx]
  fin_cases i <;> fin_cases j <;> first | exact (he rfl).elim | simp [unitIndex,PiLp.inner_apply,Fin.sum_univ_three,witness,cube]

theorem axes (h : Expansion x w) (l : Lengths x w) :
    ∃ O : V3 ≃ₗᵢ[ℝ] V3, O (x 1) = witness 0 ∧ O (x 3) = witness 1 ∧ O (x 5) = witness 2 := by
  obtain ⟨O,hO⟩ := isometry_of_gram (x := fun i => x (axisIndex i))
    (y := fun i => witness (unitIndex i)) (three_gram h l)
  exact ⟨O,hO 0,hO 1,hO 2⟩

theorem witness_shape :
    witness 5 = -witness 0 + witness 1 - witness 2 ∧
    witness 3 = witness 0 + witness 1 + witness 2 ∧
    -witness 4 = -witness 0 + witness 1 + witness 2 ∧
    witness 6 = -witness 0 - witness 1 + witness 2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i <;> fin_cases i <;> simp [witness,cube]

end

end QubitSettings.Seven.Census.CubeWinner
