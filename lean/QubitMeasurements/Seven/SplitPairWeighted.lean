import QubitMeasurements.Seven.SplitPairDual

/-! Weighted comparisons from the projection perpendicular to the last column. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 10 → ℝ}

theorem Expansion.planar (h : Expansion x w) (u v : V3)
    (hu : inner ℝ (hsum x) u = 0) (hv : inner ℝ (x 6) v = 0) :
    ‖z x‖^2 * inner ℝ u v = inner ℝ (z x) u * inner ℝ (z x) v := by
  obtain ⟨ha,hb,hc,_⟩ := h.entries.frame
  have hr := Rectangle.resolve_three ha hb hc u v
  rw [hu,hv] at hr
  apply mul_left_cancel₀ (mul_pos h.axes.2.1 h.axes.2.2).ne'
  linarith only [hr]

theorem Expansion.weighted_gap (h : Expansion x w) (ho : ‖x 0‖ ≤ ‖x 1‖) :
    right w * east w ≤ (gap w - right w) * (west w + loss w) := by
  let v := (west w + loss w) • x 4 - east w • x 5
  have e := h.entries
  have hp := add_pos h.west_pos h.loss_pos
  have hg : inner ℝ (x 6) v = 0 := by
    unfold v
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,e.last.2.2.2,e.last.2.1]
    ring
  have hz : 0 < inner ℝ (z x) v := by
    unfold v
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,e.chord.2.2.2,
      e.chord.2.1,mul_neg,sub_neg_eq_add]
    exact add_pos (mul_pos hp (add_pos h.right_pos h.gap_pos)) (mul_pos h.east_pos h.right_pos)
  have ht : inner ℝ (z x) (total x) ≤ 0 := by
    rw [z,total,inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm (x 0) (x 1)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) ho 2]
  have htv : inner ℝ (total x) v ≤ 0 := by
    apply le_of_mul_le_mul_left _ h.axes.1
    rw [mul_zero,h.planar _ _ e.frame.2.2.2 hg]
    exact mul_nonpos_of_nonpos_of_nonneg ht hz.le
  unfold v total at htv
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,inner_add_left,
    inner_add_left,e.g04,e.g14,e.g05,e.g15] at htv
  unfold gap right
  linarith only [htv,mul_nonneg (h.pos 5) hp.le,mul_nonneg (h.pos 9) hp.le]

theorem Expansion.weighted_left (h : Expansion x w) :
    right w * (east w + loss w) ≤ left w * (west w + loss w) := by
  let v := (west w + loss w) • x 3 + (east w + loss w) • x 5
  have e := h.entries
  have hg : inner ℝ (x 6) v = 0 := by
    unfold v
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,e.last.2.2.1,e.last.2.1]
    ring
  have hh : inner ℝ (hsum x) (x 1) = 0 := by
    rw [real_inner_comm,hsum,inner_add_right,inner_add_right,inner_add_right,
      e.g12,e.g13,e.g14,e.g15]
    ring
  have hn : inner ℝ (z x) (x 1) < 0 := by
    rw [z,inner_sub_left,e.g01,real_inner_self_eq_norm_sq]
    have hp := h.axis_pos
    unfold axis at hp
    linarith only [hp,sq_nonneg ‖x 1‖]
  have hb : inner ℝ (x 1) v ≤ 0 := by
    unfold v
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,e.g13,e.g15,
      mul_zero,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (add_pos h.west_pos h.loss_pos).le
      (by linarith only [h.pos 1,h.pos 9])
  have hz : 0 ≤ inner ℝ (z x) v := by
    by_contra! hlt
    have hq := mul_nonpos_of_nonneg_of_nonpos h.axes.1.le hb
    rw [h.planar _ _ hh hg] at hq
    exact hq.not_gt (mul_pos_of_neg_of_neg hn hlt)
  unfold v at hz
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,e.chord.2.2.1,
    e.chord.2.1] at hz
  linarith only [hz]

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
