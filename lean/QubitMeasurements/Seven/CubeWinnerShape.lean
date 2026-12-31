import QubitMeasurements.Seven.CubeWinnerLength

/-! Four nonnegative residuals with zero sum determine every body column. The orientation is fixed in the retained order. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

open MarkedPair (base bodySq)

structure Shape (x : Fin 7 → V3) : Prop where
  d0 : x 0 = -x 1 + x 3 - x 5
  d2 : x 2 = x 1 + x 3 + x 5
  d4 : x 4 = -x 1 + x 3 + x 5
  d6 : x 6 = -x 1 - x 3 + x 5

set_option maxHeartbeats 900000 in
theorem Expansion.zero_sum (h : Expansion x w) (l : Lengths x w) :
    ‖x 0 - (-x 1 + x 3 - x 5)‖^2 +
    ‖x 2 - (x 1 + x 3 + x 5)‖^2 +
    ‖x 4 - (-x 1 + x 3 + x 5)‖^2 +
    ‖x 6 - (-x 1 - x 3 + x 5)‖^2 = 0 := by
  have e := h.entries
  obtain ⟨h1,h6,h7⟩ := h.zero
  have hd := l.bodies
  have hs := l.sum
  unfold bodySq at hd
  unfold base at hs
  simp only [norm_sub_sq_real,norm_add_sq_real,norm_neg,
    inner_add_left,inner_sub_left,inner_neg_left,inner_add_right,inner_sub_right,inner_neg_right]
  linarith only [l.a,l.b,l.c,hd,hs,h1,h6,h7,
    real_inner_comm (x 1) (x 2),real_inner_comm (x 1) (x 4),real_inner_comm (x 1) (x 6),
    real_inner_comm (x 3) (x 4),real_inner_comm (x 3) (x 6),real_inner_comm (x 5) (x 6),
    e.g01,e.g03,e.g05,e.g12,e.g13,e.g14,e.g15,e.g16,e.g23,e.g25,e.g34,e.g35,e.g36,e.g45,e.g56]

theorem Expansion.shape (h : Expansion x w) (he : normSum x = benchmark) : Shape x := by
  have hs := h.zero_sum (h.lengths he)
  have aux (a b : V3) (h : ‖a-b‖^2 = 0) : a=b :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  have e0 := sq_nonneg ‖x 0 - (-x 1 + x 3 - x 5)‖
  have e1 := sq_nonneg ‖x 2 - (x 1 + x 3 + x 5)‖
  have e2 := sq_nonneg ‖x 4 - (-x 1 + x 3 + x 5)‖
  have e3 := sq_nonneg ‖x 6 - (-x 1 - x 3 + x 5)‖
  constructor <;> apply aux <;> linarith only [hs,e0,e1,e2,e3]

end

end QubitSettings.Seven.Census.CubeWinner
