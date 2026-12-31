import QubitMeasurements.Seven.OppositePriceC

/-! Weighted frame identity for the opposite corner. The third error involves N, whereas the first two use K. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def sixBill (x y : Fin 7 → V3) :=
  twoCost (pA x) (qA x) (y 0) (y 3) (y 4) (y 5) (y 6) +
  twoCost (pB x) (qB x) (y 1) (y 3) (y 5) (y 6) (y 4) +
  twoCost (pC x) (qC x) (y 2) (y 3) (y 6) (y 4) (y 5)

def threeBill (x y : Fin 7 → V3) :=
  debt0 x*‖y 1+y 2-y 3‖^2 + debt1 x*‖y 2+y 0-y 3‖^2 + debt2 x*‖y 0+y 1-y 6‖^2

variable {x y : Fin 7 → V3}

set_option maxHeartbeats 2500000 in
theorem gram_account (hi : Relations x) (hy : Scaled y) :
    3*gramPair x y + 3*sixBill x y + 3*threeBill x y =
      4*S x + 3*Tb x + 10*weights x + 11*D x := by
  simp [gramPair,Fin.sum_univ_succ]
  unfold sixBill twoCost threeBill S Tb weights
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,
    hy.a,hy.b,hy.c,hy.k,hy.l,hy.m,hy.n,
    real_inner_comm (x 0) (x 1),
    real_inner_comm (x 0) (x 2),
    real_inner_comm (x 0) (x 3),
    real_inner_comm (x 0) (x 4),
    real_inner_comm (x 0) (x 5),
    real_inner_comm (x 0) (x 6),
    real_inner_comm (x 1) (x 2),
    real_inner_comm (x 1) (x 3),
    real_inner_comm (x 1) (x 4),
    real_inner_comm (x 1) (x 5),
    real_inner_comm (x 1) (x 6),
    real_inner_comm (x 2) (x 3),
    real_inner_comm (x 2) (x 4),
    real_inner_comm (x 2) (x 5),
    real_inner_comm (x 2) (x 6),
    real_inner_comm (x 3) (x 4),
    real_inner_comm (x 3) (x 5),
    real_inner_comm (x 3) (x 6),
    real_inner_comm (x 4) (x 5),
    real_inner_comm (x 4) (x 6),
    real_inner_comm (x 5) (x 6)]
  simp only [real_inner_comm (y 0) (y 1),
    real_inner_comm (y 0) (y 2),
    real_inner_comm (y 0) (y 3),
    real_inner_comm (y 0) (y 4),
    real_inner_comm (y 0) (y 5),
    real_inner_comm (y 0) (y 6),
    real_inner_comm (y 1) (y 2),
    real_inner_comm (y 1) (y 3),
    real_inner_comm (y 1) (y 4),
    real_inner_comm (y 1) (y 5),
    real_inner_comm (y 1) (y 6),
    real_inner_comm (y 2) (y 3),
    real_inner_comm (y 2) (y 4),
    real_inner_comm (y 2) (y 5),
    real_inner_comm (y 2) (y 6),
    real_inner_comm (y 3) (y 4),
    real_inner_comm (y 3) (y 5),
    real_inner_comm (y 3) (y 6),
    real_inner_comm (y 4) (y 5),
    real_inner_comm (y 4) (y 6),
    real_inner_comm (y 5) (y 6)]
  simp only [hi.off.1,hi.off.2.1,hi.off.2.2,
    hi.h03,hi.h04,hi.h05,hi.h06,hi.h13,hi.h14,hi.h15,hi.h16,hi.h23,hi.h24,hi.h25,hi.h26,debts_add]
  unfold pA qA pB qB pC qC
  ring

theorem scaled_account (hi : Relations x) :
    ∃ y, Scaled y ∧ (tiltedScore x)^2 + 3*(sixBill x y+threeBill x y) ≤
      4+3*D x-‖common x‖^2 := by
  obtain ⟨y,hy,ht⟩ := scaled_frame x
  exact ⟨y,hy,by linarith only [ht,gram_account hi hy,hi.trace,hi.common_sq]⟩

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
