import QubitMeasurements.Seven.OmitBlock

/-! Charge the two transverse projections to the squared omission budget. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {A B C U V W : V3} {d e f R : ℝ}

theorem axis_dot {X : V3} (hy : 1 ≤ 11*‖B‖) (hp : 0 ≤ d) (h : inner ℝ X B = d) :
    0 ≤ inner ℝ (axis B) X ∧ inner ℝ (axis B) X ≤ 11*d := by
  have hb : 0 < ‖B‖ := by linarith
  rw [axis,real_inner_smul_left,real_inner_comm,h]
  exact ⟨by positivity,mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hb).mpr
    (by linarith only [hy])) hp⟩

theorem Block.proj (h : Block A B C U V W d e f R) :
    0 ≤ along A U ∧ along A U ≤ 1 ∧ inner ℝ (axis A) U = along A U := by
  have ha : 0 < ‖A‖ := by linarith only [h.x]
  have hm := h.first.flip
  rw [inner_add_right,inner_add_right,h.third.angle,real_inner_comm C A,h.second.angle] at hm
  have hp : 0 ≤ inner ℝ A U := by
    linarith only [hm,h.third.paid,h.second.paid,sq_nonneg ‖A‖]
  have he : inner ℝ (axis A) U = along A U := by
    rw [axis,real_inner_smul_left,along,coeff]
    field_simp
  have hu : ‖U‖ ≤ 1 := by
    nlinarith only [h.first.radial,h.first.paid,sq_nonneg ‖B‖,sq_nonneg ‖C‖]
  refine ⟨mul_nonneg (div_nonneg hp (sq_nonneg _)) ha.le,?_,he⟩
  rw [← he]
  apply (real_inner_le_norm _ _).trans
  rwa [axis_unit h.x,one_mul]

theorem trans_sq (h : Block A B C U V W d e f R) {X : V3} {q : ℝ}
    (hx : 1 ≤ 11*‖X‖) (hq : 0 ≤ q) (hr : 1 ≤ R*(‖X‖*‖A‖))
    (he : inner ℝ X A = -q) (ht : inner ℝ U X = d) :
    inner ℝ (axis X) (err A U) ^ 2 ≤ (121*d+R^2*q)*(d+q) := by
  have hv : err A U = U - along A U • axis A := by
    rw [err,axis,along,smul_smul,mul_assoc,mul_inv_cancel₀ (show ‖A‖ ≠ 0 by
      linarith only [h.x]),mul_one]
  have hd := h.first.paid.le
  have hb := axis_dot hx hd ht
  have hc := axis_bound hx h.x hq hr he
  have hp : |inner ℝ (axis X) (err A U)| ≤ 11*d+R*q := by
    rw [hv,inner_sub_right,real_inner_smul_right]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg hb.1]; exact hb.2
    · rw [abs_mul,abs_of_nonneg h.proj.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) h.proj.2.1).trans hc
  have hh := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hh
  linarith only [hh,mul_nonneg (mul_nonneg hd hq) (sq_nonneg (R-11))]

theorem Block.error (h : Block A B C U V W d e f R) :
    (1-R*(d+e+f))*‖err A U‖^2 ≤ (242*d+R^2*(e+f))*(d+e+f) := by
  have hz := h.regular.lower (by linarith only [h.gap]) (err A U)
  have he := (axial (P:=U) (show 0 < ‖A‖ by linarith only [h.x])).1
  have ha : inner ℝ (axis A) (err A U) = 0 := by rw [axis,real_inner_smul_left,he,mul_zero]
  rw [energy,ha] at hz
  have hb := trans_sq h h.y h.third.paid.le (by rw [mul_comm ‖B‖]; exact h.xy)
    ((real_inner_comm A B).trans h.third.angle) h.first.next
  have hc := trans_sq h h.z h.second.paid.le h.zx h.second.angle h.first.last
  have hd := h.first.paid.le
  have hk := h.second.paid.le
  have hl := h.third.paid.le
  linarith only [hz,hb,hc,mul_nonneg hd hk,mul_nonneg hd hl,
    mul_nonneg (sq_nonneg R) (mul_nonneg hk hl)]

theorem Block.high (h : Block A B C U V W d e f R) : 9/10 ≤ along A U := by
  have hd := h.first.paid.le
  have he := h.second.paid.le
  have hf := h.third.paid.le
  have hn := add_nonneg (add_nonneg hd he) hf
  have hm : 242*d+R^2*(e+f) ≤ 47^2*(d+e+f) := by
    linarith only [hd,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0 ≤ R by linarith only [h.scale]) h.cap 2) (add_nonneg he hf)]
  have hj : ‖err A U‖^2 ≤ 24/1000 := by
    linarith only [h.error,mul_le_mul_of_nonneg_right h.gap (sq_nonneg ‖err A U‖),
      mul_le_mul_of_nonneg_right hm hn,pow_le_pow_left₀ hn h.small 2]
  have ht := (axial (P:=U) (show 0 < ‖A‖ by linarith only [h.x])).2.2
  by_contra! hh
  linarith only [ht,h.first.radial,h.trace,h.small,he,hf,hj,sq_nonneg ‖A‖,
    pow_le_pow_left₀ h.proj.1 hh.le 2]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
