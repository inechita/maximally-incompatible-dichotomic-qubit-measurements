import QubitMeasurements.Seven.OppositeRelations

/-! A seven-variable quadratic form gives all the positive semidefinite tests used below. It is the squared norm of an actual linear combination. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

theorem Relations.off (_h : Relations x) :
    inner ℝ (x 0) (x 1) = -debt2 x ∧ inner ℝ (x 0) (x 2) = -debt1 x ∧
    inner ℝ (x 1) (x 2) = -debt0 x := by
  simp [debt0,debt1,debt2,real_inner_comm (x 0) (x 2)]

theorem Relations.common_sq (_h : Relations x) : ‖common x‖^2 = Tb x-2*weights x := by
  simp only [common,norm_sub_sq_real,inner_sub_left,Tb,weights,pA,qA,pB,qB,pC,qC]
  ring

theorem Relations.paid (h : Relations x) : 0 < D x := by
  rw [debts_add]
  exact add_pos (add_pos h.d h.e) h.f

set_option maxHeartbeats 1000000 in
theorem Relations.psd (h : Relations x) (a b c k l m n : ℝ) :
    0 ≤ ‖x 0‖^2*a^2+‖x 1‖^2*b^2+‖x 2‖^2*c^2+‖x 3‖^2*k^2+
      ‖x 4‖^2*l^2+‖x 5‖^2*m^2+‖x 6‖^2*n^2+
      2*(pA x*(a*k-a*l+k*l)+qA x*(a*m+a*n-m*n)+
         pB x*(b*k-b*m+k*m)+qB x*(b*n+b*l-n*l)+
         pC x*(c*k-c*n+k*n)+qC x*(c*l+c*m-l*m)+
         debt0 x*(b*k+c*k-b*c)+debt1 x*(c*k+a*k-c*a)+debt2 x*(a*n+b*n-a*b)) := by
  have hh := (sq_nonneg _).trans_eq (combination_sq x a b c k l m n)
  rw [quad,h.off.1,h.off.2.1,h.off.2.2,
    h.h03,h.h04,h.h05,h.h06,h.h13,h.h14,h.h15,h.h16,h.h23,h.h24,h.h25,h.h26] at hh
  unfold pA qA pB qB pC qC at hh ⊢
  linarith only [hh]

structure Candidate (x : Fin 7 → V3) : Prop where
  input : Opposite.Input x
  score : benchmark ≤ normSum x

theorem Candidate.rel (h : Candidate x) : Relations x := h.input.relations

theorem Candidate.budget (h : Candidate x) :
    216899/1000000 ≤ weights x + D x := by
  have hf : S x + Tb x + 2/3*(normSum x)^2 ≤ 3 := by
    simpa [Bound,S,Tb,Fin.sum_univ_succ,add_assoc] using h.input.frame
  have hn := pow_le_pow_left₀ (show (0:ℝ) ≤ benchmark by unfold benchmark; positivity) h.score 2
  unfold benchmark at hn
  have hr : 17320508/10000000 ≤ Real.sqrt 3 := by
    nlinarith only [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [hf,hn,hr,h.rel.trace,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
