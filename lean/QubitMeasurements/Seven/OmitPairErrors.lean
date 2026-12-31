import QubitMeasurements.Seven.OmitPositive

/-! The inverse Gram identity retains a negative square for each transverse error. Dropping just this square leaves a factor of at least 98/100. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {A B C U V W H : V3} {d e f : ℝ}

theorem det_lower {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hb : r+s+t ≤ 141/1000) : 98/100 ≤ 1-r^2-s^2-t^2-2*r*s*t := by
  have hu : t ≤ 1 := by linarith only [hb,hr,hs]
  linarith only [pow_le_pow_left₀ (by positivity) hb 2,
    mul_le_mul_of_nonneg_left hu (mul_nonneg hr hs),mul_nonneg hr ht,mul_nonneg hs ht]

theorem transverse_minor {X Y Z L : V3} (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) (hz : ‖Z‖ = 1)
    {r s t y z : ℝ} (hr : -inner ℝ Y Z = r) (hs : -inner ℝ Z X = s) (ht : -inner ℝ X Y = t)
    (ha : inner ℝ X L = 0) (hb : inner ℝ Y L = y) (hc : inner ℝ Z L = z) :
    (1-r^2-s^2-t^2-2*r*s*t)*‖L‖^2 =
      y^2+z^2+2*r*y*z-(s*y-t*z)^2 := by
  have hh := mixed X Y Z L L
  simp only [Gram.det,Gram.bilinear,Gram.area,Gram.turn,record,dots,real_inner_self_eq_norm_sq,
    hx,hy,hz,hr,hs,ht,ha,hb,hc] at hh
  linarith only [hh]

theorem Block.transverse (h : Block A B C U V W d e f 47) :
    let r := rho B C
    let y := ‖C‖*r+along A U*rho A B
    let z := ‖B‖*r+along A U*rho C A
    98/100*‖err A U‖^2 ≤ y^2+z^2+2*r*y*z := by
  have hv : err A U = U - along A U • axis A := by
    rw [err,axis,along,smul_smul,mul_assoc,mul_inv_cancel₀ (show ‖A‖ ≠ 0 by
      linarith only [h.x]),mul_one]
  have ha : inner ℝ (axis A) (err A U) = 0 := by
    rw [hv,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      axis_unit h.x,h.proj.2.2,one_pow,mul_one,sub_self]
  have hb : inner ℝ (axis B) (err A U) = ‖C‖*rho B C+along A U*rho A B := by
    rw [hv,inner_sub_right,real_inner_smul_right,h.off.1,real_inner_comm (axis A) (axis B)]
    unfold rho
    ring
  have hc : inner ℝ (axis C) (err A U) = ‖B‖*rho B C+along A U*rho C A := by
    rw [hv,inner_sub_right,real_inner_smul_right,h.off.2]
    unfold rho
    ring
  have hh := transverse_minor (axis_unit h.x) (axis_unit h.y) (axis_unit h.z)
    (r:=rho B C) (s:=rho C A) (t:=rho A B) rfl rfl rfl ha hb hc
  have hd := det_lower h.rates.1 h.turn.rates.1 h.turn.turn.rates.1 h.range
  exact (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans (hh.le.trans
    (sub_le_self _ (sq_nonneg _)))

def bill (b c r s t : ℝ) :=
  109/100*(s^2+t^2) + 1295/1000*(b^2+c^2)*r^2 +
    (255/100*b+155/1000)*r*s+(255/100*c+155/1000)*r*t

theorem exact_bill {b c r s t y z J : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : r+s+t ≤ 141/1000)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hy' : y ≤ c*r+98/100*t) (hz' : z ≤ b*r+98/100*s)
    (hJ : 0 ≤ J) (hM : 98/100*J ≤ y^2+z^2+2*r*y*z) : 10/9*J ≤ bill b c r s t := by
  have h0 := (add_le_add (pow_le_pow_left₀ hy hy' 2) (pow_le_pow_left₀ hz hz' 2))
  have h2 := mul_le_mul_of_nonneg_left h0 hr
  have hd : r ≤ 141/1000 := by linarith only [h,hs,ht]
  have he : s ≤ 141/1000 := by linarith only [h,hr,ht]
  have hf : t ≤ 141/1000 := by linarith only [h,hr,hs]
  have hh := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ (b^2+c^2)*r^2+196/100*r*(b*s+c*t) by positivity)
  have hk := add_le_add (mul_le_mul_of_nonneg_right he (mul_nonneg hr hs))
    (mul_le_mul_of_nonneg_right hf (mul_nonneg hr ht))
  unfold bill
  linarith only [hJ,hM,mul_nonneg hr (sq_nonneg (y-z)),h0,h2,hh,hk,
    show 0 ≤ (b^2+c^2)*r^2 by positivity,show 0 ≤ r*(b*s+c*t) by positivity,
    add_nonneg (sq_nonneg s) (sq_nonneg t),add_nonneg (mul_nonneg hr hs) (mul_nonneg hr ht)]

theorem Block.invoice (h : Block A B C U V W d e f 47) :
    10/9*‖err A U‖^2 ≤ bill ‖B‖ ‖C‖ (rho B C) (rho C A) (rho A B) := by
  have hr := h.rates.1
  have hs := h.turn.rates.1
  have ht := h.turn.turn.rates.1
  have hu := h.proj.1
  exact exact_bill (norm_nonneg _) (norm_nonneg _) hr hs ht h.range
    (by positivity) (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.height.2.2 ht))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.height.2.2 hs)) (sq_nonneg _) h.transverse

end

end QubitSettings.Seven.Census.Thirteen.Omissions
