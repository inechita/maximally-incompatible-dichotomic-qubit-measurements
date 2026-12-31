import QubitMeasurements.Seven.TenthFrameMove

/-! The projections at the four moving contacts, in the native orientation. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

structure Projections (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  g0_1 : inner ℝ (row x 0) (x 1) = ‖x 1‖^2 + 2 * w 0 + 2 * w 9
  g0_3 : inner ℝ (row x 0) (x 3) = ‖x 3‖^2 + 2 * w 3 + 2 * w 4 + 2 * w 9
  g0_6 : inner ℝ (row x 0) (x 6) = ‖x 6‖^2
  g1_1 : inner ℝ (row x 1) (x 1) = ‖x 1‖^2
  g1_3 : inner ℝ (row x 1) (x 3) = ‖x 3‖^2 + 2 * w 3 + 2 * w 4 + 2 * w 9
  g1_6 : inner ℝ (row x 1) (x 6) = -‖x 6‖^2
  g7_1 : inner ℝ (row x 7) (x 1) = ‖x 1‖^2
  g7_3 : inner ℝ (row x 7) (x 3) = ‖x 3‖^2
  g7_6 : inner ℝ (row x 7) (x 6) = -‖x 6‖^2 - 2 * w 5 - 2 * w 7 - 2 * w 9
  g15_1 : inner ℝ (row x 15) (x 1) = ‖x 1‖^2 + 2 * w 1 + 2 * w 9
  g15_3 : inner ℝ (row x 15) (x 3) = -‖x 3‖^2
  g15_6 : inner ℝ (row x 15) (x 6) = -‖x 6‖^2 - 2 * w 5 - 2 * w 7 - 2 * w 9

set_option maxHeartbeats 2200000 in
theorem Expansion.projections (h : Expansion x w) : Projections x w := by
  have e := h.entries
  have r0 : row x 0 = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 := by
    have hs : Slack.word 0 = ![1,1,1,1,1,1,1 ] := by decide +kernel
    rw [row,hs]
    simp [Fin.sum_univ_succ,Units.smul_def]
    all_goals abel
  have r1 : row x 1 = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + -x 6 := by
    have hs : Slack.word 1 = ![1,1,1,1,1,1,-1 ] := by decide +kernel
    rw [row,hs]
    simp [Fin.sum_univ_succ,Units.smul_def]
    all_goals abel
  have r7 : row x 7 = x 0 + x 1 + x 2 + x 3 + -x 4 + -x 5 + -x 6 := by
    have hs : Slack.word 7 = ![1,1,1,1,-1,-1,-1 ] := by decide +kernel
    rw [row,hs]
    simp [Fin.sum_univ_succ,Units.smul_def]
    all_goals abel
  have r15 : row x 15 = x 0 + x 1 + x 2 + -x 3 + -x 4 + -x 5 + -x 6 := by
    have hs : Slack.word 15 = ![1,1,1,-1,-1,-1,-1 ] := by decide +kernel
    rw [row,hs]
    simp [Fin.sum_univ_succ,Units.smul_def]
    all_goals abel
  constructor
  · rw [r0]
    simp only [inner_add_left]
    rw [real_inner_comm (x 1) (x 2),real_inner_comm (x 1) (x 3),real_inner_comm (x 1) (x 4),real_inner_comm (x 1) (x 5),real_inner_comm (x 1) (x 6),
      e.g01,real_inner_self_eq_norm_sq,e.g12,e.g13,e.g14,e.g15,e.g16]
    all_goals ring
  · rw [r0]
    simp only [inner_add_left]
    rw [real_inner_comm (x 3) (x 4),real_inner_comm (x 3) (x 5),real_inner_comm (x 3) (x 6),
      e.g03,e.g13,e.g23,real_inner_self_eq_norm_sq,e.g34,e.g35,e.g36]
    all_goals ring
  · rw [r0]
    simp only [inner_add_left,
      e.g06,e.g16,e.g26,e.g36,e.g46,e.g56,real_inner_self_eq_norm_sq]
    all_goals ring
  · rw [r1]
    simp only [inner_add_left,inner_neg_left]
    rw [real_inner_comm (x 1) (x 2),real_inner_comm (x 1) (x 3),real_inner_comm (x 1) (x 4),real_inner_comm (x 1) (x 5),real_inner_comm (x 1) (x 6),
      e.g01,real_inner_self_eq_norm_sq,e.g12,e.g13,e.g14,e.g15,e.g16]
    all_goals ring
  · rw [r1]
    simp only [inner_add_left,inner_neg_left]
    rw [real_inner_comm (x 3) (x 4),real_inner_comm (x 3) (x 5),real_inner_comm (x 3) (x 6),
      e.g03,e.g13,e.g23,real_inner_self_eq_norm_sq,e.g34,e.g35,e.g36]
    all_goals ring
  · rw [r1]
    simp only [inner_add_left,inner_neg_left,
      e.g06,e.g16,e.g26,e.g36,e.g46,e.g56,real_inner_self_eq_norm_sq]
    all_goals ring
  · rw [r7]
    simp only [inner_add_left,inner_neg_left]
    rw [real_inner_comm (x 1) (x 2),real_inner_comm (x 1) (x 3),real_inner_comm (x 1) (x 4),real_inner_comm (x 1) (x 5),real_inner_comm (x 1) (x 6),
      e.g01,real_inner_self_eq_norm_sq,e.g12,e.g13,e.g14,e.g15,e.g16]
    all_goals ring
  · rw [r7]
    simp only [inner_add_left,inner_neg_left]
    rw [real_inner_comm (x 3) (x 4),real_inner_comm (x 3) (x 5),real_inner_comm (x 3) (x 6),
      e.g03,e.g13,e.g23,real_inner_self_eq_norm_sq,e.g34,e.g35,e.g36]
    all_goals ring
  · rw [r7]
    simp only [inner_add_left,inner_neg_left,
      e.g06,e.g16,e.g26,e.g36,e.g46,e.g56,real_inner_self_eq_norm_sq]
    all_goals ring
  · rw [r15]
    simp only [inner_add_left,inner_neg_left]
    rw [real_inner_comm (x 1) (x 2),real_inner_comm (x 1) (x 3),real_inner_comm (x 1) (x 4),real_inner_comm (x 1) (x 5),real_inner_comm (x 1) (x 6),
      e.g01,real_inner_self_eq_norm_sq,e.g12,e.g13,e.g14,e.g15,e.g16]
    all_goals ring
  · rw [r15]
    simp only [inner_add_left,inner_neg_left]
    rw [real_inner_comm (x 3) (x 4),real_inner_comm (x 3) (x 5),real_inner_comm (x 3) (x 6),
      e.g03,e.g13,e.g23,real_inner_self_eq_norm_sq,e.g34,e.g35,e.g36]
    all_goals ring
  · rw [r15]
    simp only [inner_add_left,inner_neg_left,
      e.g06,e.g16,e.g26,e.g36,e.g46,e.g56,real_inner_self_eq_norm_sq]
    all_goals ring

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
