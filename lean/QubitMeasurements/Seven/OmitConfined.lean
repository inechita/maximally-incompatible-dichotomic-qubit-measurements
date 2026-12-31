import QubitMeasurements.Seven.OmitCombined

/-! First confine the body spread, then expand the three contrasts around equal lengths. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

theorem Zone.coarse_spread (h : Zone x) : walshSq x ≤ 26/10*spread x := by
  have hb : 0 ≤ A4.originalBudget x := by
    have hc := h.input.frame
    unfold Bound at hc
    unfold A4.originalBudget
    linarith only [hc]
  have ht (i : Fin 7) := square_spread (norm_nonneg _) ((A4.length_box h.score hb).1 i).2.le
  unfold walshSq walshCost spread
  linarith only [walsh_bound ‖x 3‖ ‖x 4‖ ‖x 5‖ ‖x 6‖,ht 3,ht 4,ht 5,ht 6]

theorem Zone.confined (h : Zone x) : spread x ≤ 8/1000 := by
  have hd := paid_pos h.input
  linarith only [h.offset.1,h.coarse_spread,h.coarse,h.necessary_cost,
    variance_pos x,hd,pow_le_pow_left₀ hd.le h.small 2]

def sumFourSq (a b c d : ℝ) := a^2+b^2+c^2+d^2

theorem one_contrast (a b c d : ℝ) :
    ((a+1/3)^2+(b+1/3)^2-(c+1/3)^2-(d+1/3)^2)^2 ≤
      112/100*(4/9)*(a+b-c-d)^2 + 28/3*(a^2+b^2-c^2-d^2)^2 := by
  linarith only [sq_nonneg (2*(a+b-c-d)-25*(a^2+b^2-c^2-d^2))]

theorem walsh_centered (a b c d : ℝ) (h : sumFourSq a b c d ≤ 8/1000) :
    walshCost ((a+1/3)^2) ((b+1/3)^2) ((c+1/3)^2) ((d+1/3)^2) ≤
      222/100*sumFourSq a b c d := by
  have hm : 0 ≤ sumFourSq a b c d := by unfold sumFourSq; positivity
  have hh := mul_le_mul_of_nonneg_right h hm
  have hq : walshCost (a^2) (b^2) (c^2) (d^2) ≤ 3*(sumFourSq a b c d)^2 := by
    unfold walshCost sumFourSq
    linarith only [sq_nonneg (a*b),sq_nonneg (a*c),sq_nonneg (a*d),sq_nonneg (b*c),
      sq_nonneg (b*d),sq_nonneg (c*d)]
  unfold walshCost at hq ⊢
  unfold sumFourSq at hq hm hh ⊢
  linarith only [hm,hh,hq,sq_nonneg (a+b+c+d),one_contrast a b c d,
    one_contrast a c d b,one_contrast a d b c]

theorem Zone.sharp_spread (h : Zone x) : walshSq x ≤ 222/100*spread x := by
  have hh := walsh_centered (‖x 3‖-1/3) (‖x 4‖-1/3) (‖x 5‖-1/3) (‖x 6‖-1/3) h.confined
  simp only [sub_add_cancel] at hh
  exact hh

theorem Zone.margin (h : Zone x) :
    1/2*‖common x‖^2 + totalCharge x + 19/2000*spread x <
    84/100*D x + 13/100*variance x + 284/100*spread x := by
  linarith only [h.strict,h.offset.2,h.sharp_spread]

theorem Zone.impossible (h : Zone x) : False := by
  linarith only [h.necessary_cost,h.margin,spread_pos x]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
