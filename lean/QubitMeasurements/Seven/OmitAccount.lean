import QubitMeasurements.Seven.OmitScale

/-! Exact accounting for the nine direction errors. The equality uses the full Gram matrix and no sign assumption on the weights. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def twoCost (p q : ℝ) (A K L M N : V3) :=
  p*‖A-K+L‖^2+q*‖A-M-N‖^2

def sixCost (x y : Fin 7 → V3) :=
  twoCost (pos0 x) (neg0 x) (y 0) (y 3) (y 4) (y 5) (y 6) +
  twoCost (pos1 x) (neg1 x) (y 1) (y 3) (y 5) (y 6) (y 4) +
  twoCost (pos2 x) (neg2 x) (y 2) (y 3) (y 6) (y 4) (y 5)

def threeCost (x y : Fin 7 → V3) :=
  debt0 x*‖y 1+y 2-y 3‖^2 + debt1 x*‖y 2+y 0-y 3‖^2 + debt2 x*‖y 0+y 1-y 3‖^2

def weightSum (x : Fin 7 → V3) :=
  pos0 x+neg0 x+pos1 x+neg1 x+pos2 x+neg2 x

variable {x y : Fin 7 → V3}

theorem debts_add (x : Fin 7 → V3) : D x = debt0 x + debt1 x + debt2 x := by
  unfold D debt0 debt1 debt2
  ring

theorem weights_add (x : Fin 7 → V3) : 2*weightSum x = Z x-S x-2*D x := by
  rw [debts_add]
  unfold weightSum pos0 neg0 pos1 neg1 pos2 neg2 north south S Z
  ring

set_option maxHeartbeats 2500000 in
theorem gram_account (hi : Omissions.Input x) (hy : Scaled y) :
    3*gramPair x y + 3*sixCost x y + 3*threeCost x y =
      4*S x + 3*Tb x + 10*weightSum x + 11*D x := by
  have ha := strip0 hi
  have hb := strip1 hi
  have hc := strip2 hi
  have hd : inner ℝ (x 1) (x 2) = -debt0 x := by simp [debt0]
  have he : inner ℝ (x 0) (x 2) = -debt1 x := by simp [debt1,real_inner_comm (x 0) (x 2)]
  have hf : inner ℝ (x 0) (x 1) = -debt2 x := by simp [debt2]
  have hi' : inner ℝ (x 4) (x 6) = -neg1 x := (real_inner_comm _ _).trans hb.base
  simp [gramPair,Fin.sum_univ_succ]
  unfold sixCost twoCost threeCost S Tb weightSum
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
  simp only [ha.first,ha.second,ha.third,ha.fourth,ha.top,ha.base,
    hb.first,hb.second,hb.third,hb.fourth,hb.top,hi',
    hc.first,hc.second,hc.third,hc.fourth,hc.top,hc.base,hd,he,hf,debts_add]
  ring

theorem scaled_account (hi : Omissions.Input x) :
    ∃ y, Scaled y ∧ (tiltedScore x)^2 + 3*(sixCost x y+threeCost x y) ≤
      4+3*D x-‖common x‖^2 := by
  obtain ⟨y,hy,ht⟩ := scaled_frame x
  exact ⟨y,hy,by linarith only [ht,gram_account hi hy,weights_add x,mass hi,body_square hi]⟩

end

end QubitSettings.Seven.Census.Thirteen.Omissions
