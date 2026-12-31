import QubitMeasurements.Seven.OppositeRate

/-! On the last face the residual vector equals twice K. The other two residuals are twice L and twice M. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

theorem charge_sum {a b c X Y Z u v w h k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : a+b+c ≤ k) (hk : 0 < k)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (hx : 57/100*k-h ≤ k*X+v+w)
    (hy : 57/100*k-h ≤ k*Y+w+u)
    (hz : 57/100*k-h ≤ k*Z+u+v) :
    57/100*(a+b+c)-h ≤ u+v+w+(a*X+b*Y+c*Z) := by
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
    mul_le_mul_of_nonneg_left hz hc,mul_le_mul_of_nonneg_right ht hh,
    mul_le_mul_of_nonneg_right (show b+c ≤ k by linarith only [ht,ha]) hu,
    mul_le_mul_of_nonneg_right (show c+a ≤ k by linarith only [ht,hb]) hv,
    mul_le_mul_of_nonneg_right (show a+b ≤ k by linarith only [ht,hc]) hw]

variable {x y : Fin 7 → V3}

theorem Candidate.triangle (h : Candidate x) (P Q R U : V3)
    (he : R+R-(P+Q) = U+U) (hu : ‖U‖^2 = 1) :
    57/100*D x-offsetPay x ≤ D x*‖R‖^2+rate x/8*‖P‖^2+rate x/8*‖Q‖^2 := by
  have hh : ‖U+U‖^2 = 4 := by
    rw [norm_add_sq_real,real_inner_self_eq_norm_sq,hu]
    norm_num
  have ht := two_vectors P Q R h.rate_pos h.rel.paid (by rw [he,hh])
  apply le_of_mul_le_mul_left _ (add_pos h.rate_pos (mul_pos (by norm_num : (0:ℝ)<4) h.rel.paid))
  linarith only [ht,h.product]

theorem Candidate.nine (h : Candidate x) (hy : Scaled y) :
    57/100*D x-offsetPay x ≤ sixBill x y+threeBill x y := by
  apply le_trans _ (add_le_add (h.six y) le_rfl)
  have hp := h.rate_pos
  conv_lhs => rw [debts_add]
  exact charge_sum h.rel.d.le h.rel.e.le h.rel.f.le (debts_add x).ge h.rel.paid
    (show 0 ≤ fee0 x y by unfold fee0; positivity)
    (show 0 ≤ fee1 x y by unfold fee1; positivity)
    (show 0 ≤ fee2 x y by unfold fee2; positivity) (offset_nonneg x)
    (h.triangle (paired (y 1) (y 3) (y 5) (y 6) (y 4))
      (paired (y 2) (y 3) (y 6) (y 4) (y 5)) (y 1+y 2-y 3) (y 4)
      (by unfold paired; abel) hy.l)
    (h.triangle (paired (y 2) (y 3) (y 6) (y 4) (y 5))
      (paired (y 0) (y 3) (y 4) (y 5) (y 6)) (y 2+y 0-y 3) (y 5)
      (by unfold paired; abel) hy.m)
    (h.triangle (paired (y 0) (y 3) (y 4) (y 5) (y 6))
      (paired (y 1) (y 3) (y 5) (y 6) (y 4)) (y 0+y 1-y 6) (y 3)
      (by unfold paired; abel) hy.k)

theorem Candidate.ceiling (h : Candidate x) :
    (tiltedScore x)^2 + 3*(57/100*D x-offsetPay x) ≤ 4+3*D x-‖common x‖^2 := by
  obtain ⟨y,hy,he⟩ := scaled_account h.rel
  linarith only [he,h.nine hy]

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
