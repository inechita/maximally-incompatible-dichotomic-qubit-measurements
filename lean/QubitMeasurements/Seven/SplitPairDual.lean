import QubitMeasurements.Seven.SplitPairProduct

/-! Swap the two orthogonal coordinates. This second strict constraint also precedes any assumption of optimality. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 10 → ℝ}

theorem Expansion.dual_resolve (h : Expansion x w) (i j : Fin 7) :
    ‖z x‖^2 * (‖hsum x‖^2 * (‖x 6‖^2 * inner ℝ (x i) (x j) -
        inner ℝ (x 6) (x i) * inner ℝ (x 6) (x j)) -
      ‖x 6‖^2 * height x i * height x j) =
      ‖x 6‖^2 * ‖hsum x‖^2 * (inner ℝ (z x) (x i) * inner ℝ (z x) (x j)) := by
  linarith only [h.resolve i j]

theorem Expansion.dual_below (h : Expansion x w) {i j : Fin 7}
    (hp : 0 < inner ℝ (z x) (x i) * inner ℝ (z x) (x j)) :
    ‖x 6‖^2 * height x i * height x j < ‖hsum x‖^2 * (‖x 6‖^2 * inner ℝ (x i) (x j) -
      inner ℝ (x 6) (x i) * inner ℝ (x 6) (x j)) := by
  obtain ⟨ha,hb,hc⟩ := h.axes
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ ha.le
  rw [h.dual_resolve]
  exact mul_pos (mul_pos hb hc) hp

theorem Expansion.dual_above (h : Expansion x w) {i j : Fin 7}
    (hp : inner ℝ (z x) (x i) * inner ℝ (z x) (x j) < 0) :
    ‖hsum x‖^2 * (‖x 6‖^2 * inner ℝ (x i) (x j) -
      inner ℝ (x 6) (x i) * inner ℝ (x 6) (x j)) < ‖x 6‖^2 * height x i * height x j := by
  obtain ⟨ha,hb,hc⟩ := h.axes
  apply sub_neg.mp
  apply lt_of_mul_lt_mul_left _ ha.le
  rw [mul_zero,h.dual_resolve]
  exact mul_neg_of_pos_of_neg (mul_pos hb hc) hp

theorem Expansion.dual_product (h : Expansion x w) :
    (west w * east w - loss w * gap w) *
      (‖x 6‖^2 + west w + east w + loss w) > west w * east w * gap w := by
  obtain ⟨_,ha,hc⟩ := h.axes
  have e := h.entries
  obtain ⟨a,b,c,d⟩ := e.chord
  obtain ⟨a',b',c',d'⟩ := e.last
  have hu := add_pos h.left_pos h.gap_pos
  have hv := add_pos h.right_pos h.gap_pos
  have hfc := h.dual_below (i := 5) (j := 2)
    (by rw [b,a,neg_mul_neg]; exact mul_pos h.right_pos hu)
  have hde := h.dual_below (i := 3) (j := 4)
    (by rw [c,d]; exact mul_pos h.left_pos hv)
  have hfd := h.dual_above (i := 5) (j := 3)
    (by rw [b,c]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos h.right_pos) h.left_pos)
  have hce := h.dual_above (i := 2) (j := 4)
    (by rw [a,d]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hu) hv)
  have hf : 0 < height x 5 := by
    rw [height,hsum,inner_add_left,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      e.g25,e.g35,e.g45]
    exact add_pos_of_pos_of_nonneg (add_pos (add_pos h.west_pos h.loss_pos) h.right_pos)
      (sq_nonneg _)
  rw [real_inner_comm (x 2) (x 5),e.g25,b',a'] at hfc
  rw [e.g34,c',d'] at hde
  rw [real_inner_comm (x 3) (x 5),e.g35,b',c'] at hfd
  rw [e.g24,a',d'] at hce
  refine minor_bound (E := height x 3) (F := height x 4) ha hc hf h.heights.1
    h.west_pos h.east_pos h.loss_pos h.gap_pos ?_ ?_ ?_ ?_
  · unfold west at *
    linarith only [hfc]
  · unfold east at *
    linarith only [hde]
  · unfold loss at *
    linarith only [hfd]
  · unfold gap at *
    linarith only [hce]

theorem Expansion.dual_paired (h : Expansion x w) :
    loss w * gap w < west w * east w := by
  have hp := (mul_pos (mul_pos h.west_pos h.east_pos) h.gap_pos).trans h.dual_product
  have hm := add_pos (add_pos (add_pos h.axes.2.1 h.west_pos) h.east_pos) h.loss_pos
  exact sub_pos.mp (pos_of_mul_pos_left hp hm.le)

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
