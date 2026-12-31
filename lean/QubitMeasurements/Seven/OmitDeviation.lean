import QubitMeasurements.Seven.OmitAxis

/-! Use a scaled fourth column twice. This avoids dividing by a small determinant. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {A B C U V : V3} {d e L : ℝ}

theorem small_weight {a L : ℝ} (h : 77/1000 ≤ a) (hl : 0 < L) (hu : L ≤ 1/10000000) :
    2*(2500*L)*L + 14*L < 2500*L*a^2 := by
  have hm : 2*2500*L + 14 < 2500*a^2 := by nlinarith
  linarith only [mul_lt_mul_of_pos_right hm hl]

theorem Tight.angle_error (h : Tight A B C U d L) : ‖err A U‖ ≤ 325 * L := by
  have hl : 0 < L := by linarith only [h.paid,h.nextA,h.lastA,h.total]
  have ha : 0 < ‖A‖ := by linarith only [h.minA]
  have hd : d ≤ L := by linarith only [h.total,h.nextA,h.lastA]
  have hp : |inner ℝ A B| ≤ L := by
    rw [abs_of_nonpos h.nextA]; linarith only [h.paid,h.total,h.lastA]
  have hq : |inner ℝ C A| ≤ L := by
    rw [abs_of_nonpos h.lastA]; linarith only [h.paid,h.total,h.nextA]
  have aux (X : V3) (he : inner ℝ U X = d) (hx : |inner ℝ X A| ≤ L) :
      |inner ℝ X (err A U)| ≤ 14*L := by
    unfold err
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm U X,he]
    have hj := abs_sub d (coeff A U * inner ℝ X A)
    rw [abs_of_pos h.paid, abs_mul,abs_of_nonneg h.branch.1] at hj
    linarith only [hj,hd,mul_le_mul h.branch.2.1 hx (abs_nonneg _) (by norm_num)]
  have hm := project_four (V:=err A U) (by positivity)
    (small_weight h.minA hl h.small) (small_weight h.minB hl h.small)
    (small_weight h.minC hl h.small) hp (by rw [h.angle,abs_neg,abs_of_pos h.paid]; exact hd)
    hq (by rw [(axial (P:=U) ha).1,abs_zero]; positivity)
    (aux B h.next (by rwa [real_inner_comm A B])) (aux C h.last hq)
  nlinarith only [hm,hl,sq_nonneg L]

theorem Tight.cross (h : Tight A B C U d L) (k : Tight B C A V e L) :
    |inner ℝ (A+U) (B+V)| ≤ 340 * L := by
  have hl : 0 < L := by linarith only [h.paid,h.nextA,h.lastA,h.total]
  have hp : |inner ℝ A B| ≤ L := by
    rw [abs_of_nonpos h.nextA]; linarith only [h.paid,h.total,h.lastA]
  have he : |inner ℝ U V| ≤ 338 * L := by
    have he' := (abs_real_inner_le_norm (err A U) V).trans
      (mul_le_mul h.angle_error k.branch.2.2.2 (norm_nonneg _) (by positivity))
    unfold err at he'
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm V A,k.last] at he'
    have hm := abs_add_le (inner ℝ U V - coeff A U * e) (coeff A U * e)
    rw [sub_add_cancel, abs_mul,abs_of_pos k.paid,abs_of_nonneg h.branch.1] at hm
    linarith only [he',hm,mul_le_mul h.branch.2.1 (show e ≤ L by
      linarith only [k.total,k.nextA,k.lastA]) k.paid.le (by norm_num)]
  have hb := k.angle
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_comm V A,k.last,h.next]
  rw [abs_of_nonpos h.nextA] at hp
  rw [abs_le] at he ⊢
  constructor <;> linarith only [he,hb,h.total,h.nextA,h.paid,k.paid,hp,hl]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
