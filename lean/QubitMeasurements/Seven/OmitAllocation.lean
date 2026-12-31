import QubitMeasurements.Seven.OmitCoarse

/-! Sum the six coefficient comparisons and allocate the variance in proportion to each deficit. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def credit (a b c r s t : ℝ) := gain a r s t + gain b s t r + gain c t r s
def linear (a b c r s t : ℝ) := 20/9*(a*(b*c*r)+b*(c*a*s)+c*(a*b*t))
def shares (a b c r s t : ℝ) :=
  reserve a b c*(b*c*r)+reserve b c a*(c*a*s)+reserve c a b*(a*b*t)

variable {a b c r s t : ℝ}

set_option maxHeartbeats 1000000 in
theorem Limits.quadratic (h : Limits a b c) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    uniformCost a b c r s t <
      credit a b c r s t + 1000/3 * shares a b c r s t * paid a b c r s t := by
  have ha := h.diag
  have hb := h.turn.diag
  have hc := h.turn.turn.diag
  have hd := h.mix
  have he := h.turn.mix
  have hf := h.turn.turn.mix
  unfold diagonal at ha hb hc
  unfold offdiag at hd he hf
  unfold uniformCost bill credit gain shares paid
  linarith only [mul_lt_mul_of_pos_right ha (sq_pos_of_pos hr),
    mul_lt_mul_of_pos_right hb (sq_pos_of_pos hs),mul_lt_mul_of_pos_right hc (sq_pos_of_pos ht),
    mul_le_mul_of_nonneg_right hd (mul_nonneg hr.le hs.le),
    mul_le_mul_of_nonneg_right he (mul_nonneg hs.le ht.le),
    mul_le_mul_of_nonneg_right hf (mul_nonneg ht.le hr.le)]

theorem Limits.strict (h : Limits a b c) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hd : paid a b c r s t ≤ 3/1000) :
    linear a b c r s t + uniformCost a b c r s t <
      84/100 * paid a b c r s t + 13/100*widths a b c + credit a b c r s t := by
  have ha : 0 ≤ a := by linarith only [h.x]
  have hb : 0 ≤ b := by linarith only [h.y]
  have hc : 0 ≤ c := by linarith only [h.z]
  have hs0 : 0 ≤ shares a b c r s t := by
    have h1 : 0 ≤ reserve a b c := by linarith only [reserve_min a b c]
    have h2 : 0 ≤ reserve b c a := by linarith only [reserve_min b c a]
    have h3 : 0 ≤ reserve c a b := by linarith only [reserve_min c a b]
    unfold shares
    positivity
  have hx : uniformCost a b c r s t < credit a b c r s t + shares a b c r s t := by
    linarith only [h.quadratic hr hs ht,mul_le_mul_of_nonneg_left hd hs0]
  have hy : linear a b c r s t + shares a b c r s t ≤
      84/100 * paid a b c r s t + 13/100*widths a b c := by
    have hw := mul_le_mul_of_nonneg_left hd (show 0 ≤ widths a b c by unfold widths; positivity)
    unfold linear shares reserve widths paid
    unfold widths paid at hw
    linarith only [hw]
  linarith only [hx,hy]

theorem Limits.linear_cap (h : Limits a b c) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    linear a b c r s t ≤ 20/9*(31/100)*paid a b c r s t := by
  have ha : 0 ≤ a := by linarith only [h.x]
  have hb : 0 ≤ b := by linarith only [h.y]
  have hc : 0 ≤ c := by linarith only [h.z]
  unfold linear paid
  linarith only [mul_le_mul_of_nonneg_right h.top (show 0 ≤ b*c*r by positivity),
    mul_le_mul_of_nonneg_right h.top' (show 0 ≤ c*a*s by positivity),
    mul_le_mul_of_nonneg_right h.top'' (show 0 ≤ a*b*t by positivity)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
