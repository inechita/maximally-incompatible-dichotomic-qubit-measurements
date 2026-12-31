import QubitMeasurements.Seven.SplitPairMinor

/-! A strict rank bound valid before either a stationarity or a length comparison is imposed. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 10 → ℝ}

theorem Expansion.product (h : Expansion x w) :
    (left w * right w - gap w * loss w) *
      (‖z x‖^2 + left w + right w + gap w) > left w * right w * loss w := by
  obtain ⟨ha,_,hc⟩ := h.axes
  obtain ⟨hp,hq⟩ := h.heights
  have e := h.entries
  obtain ⟨a,b,c,d⟩ := e.last
  obtain ⟨a',b',c',d'⟩ := e.chord
  have hu := add_pos h.east_pos h.loss_pos
  have hv := add_pos h.west_pos h.loss_pos
  have hcd := h.below (i := 2) (j := 3)
    (by rw [a,c,neg_mul_neg]; exact mul_pos h.west_pos hu)
  have hef := h.below (i := 4) (j := 5)
    (by rw [d,b]; exact mul_pos h.east_pos hv)
  have hce := h.above (i := 2) (j := 4)
    (by rw [a,d]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos h.west_pos) h.east_pos)
  have hdf := h.above (i := 3) (j := 5)
    (by rw [c,b]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hu) hv)
  rw [e.g23,a',c'] at hcd
  rw [e.g45,d',b'] at hef
  rw [e.g24,a',d'] at hce
  rw [e.g35,c',b'] at hdf
  exact minor_bound ha hc hp hq h.left_pos h.right_pos h.gap_pos h.loss_pos hcd hef hce hdf

theorem Expansion.paired (h : Expansion x w) : gap w * loss w < left w * right w := by
  have hp := (mul_pos (mul_pos h.left_pos h.right_pos) h.loss_pos).trans h.product
  have hm := add_pos (add_pos (add_pos h.axes.1 h.left_pos) h.right_pos) h.gap_pos
  exact sub_pos.mp (pos_of_mul_pos_left hp hm.le)

theorem Expansion.loss_lt (h : Expansion x w) (hj : right w ≤ gap w) : loss w < left w := by
  apply lt_of_mul_lt_mul_right _ h.right_pos.le
  rw [mul_comm (loss w)]
  exact (mul_le_mul_of_nonneg_right hj h.loss_pos.le).trans_lt h.paired

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
