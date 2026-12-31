import QubitMeasurements.Seven.OmitTriangle

/-! Charge all three omissions to the same six errors. The total deficit bounds the weight on each error. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

theorem charge_sum {a b c X Y Z u v w h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : a+b+c ≤ 149/10000)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hx : 57/100*(149/10000)-h ≤ 149/10000*X+v+w)
    (hy : 57/100*(149/10000)-h ≤ 149/10000*Y+w+u)
    (hz : 57/100*(149/10000)-h ≤ 149/10000*Z+u+v) :
    57/100*(a+b+c)-h ≤ u+v+w+(a*X+b*Y+c*Z) := by
  linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
    mul_le_mul_of_nonneg_left hz hc,mul_le_mul_of_nonneg_right ht hh,
    mul_le_mul_of_nonneg_right (show b+c ≤ 149/10000 by linarith only [ht,ha]) hu,
    mul_le_mul_of_nonneg_right (show c+a ≤ 149/10000 by linarith only [ht,hb]) hv,
    mul_le_mul_of_nonneg_right (show a+b ≤ 149/10000 by linarith only [ht,hc]) hw]

variable {x y : Fin 7 → V3}

theorem Competitive.nine (h : Competitive x) (hy : Scaled y) :
    57/100*D x-allowance x ≤ sixCost x y+threeCost x y := by
  apply le_trans _ (add_le_add (h.six y) le_rfl)
  rw [debts_add]
  have hp := price_pos x
  have ht := h.limit
  rw [debts_add] at ht
  have hv := variance_pos x
  exact charge_sum (face0 h.input).paid.le (face1 h.input).paid.le (face2 h.input).paid.le ht
    (show 0 ≤ fee0 x y by unfold fee0; positivity)
    (show 0 ≤ fee1 x y by unfold fee1; positivity)
    (show 0 ≤ fee2 x y by unfold fee2; positivity)
    (show 0 ≤ allowance x by unfold allowance; positivity)
    (paired_triangle x (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) hy.l)
    (paired_triangle x (y 2) (y 0) (y 3) (y 5) (y 6) (y 4) hy.m)
    (paired_triangle x (y 0) (y 1) (y 3) (y 6) (y 4) (y 5) hy.n)

theorem Competitive.ceiling (h : Competitive x) :
    (tiltedScore x)^2 + 3*(57/100*D x-allowance x) ≤ 4+3*D x-‖common x‖^2 := by
  obtain ⟨y,hy,he⟩ := scaled_account h.input
  linarith only [he,h.nine hy]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
