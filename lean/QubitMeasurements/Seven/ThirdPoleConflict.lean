import QubitMeasurements.Seven.ThirdPoleCut

/-! An orthogonal frame separates the two length orders, including equality on either side. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open SharedAxis (chord left right bridge D)
variable {w : Fin 11 → ℝ}

/-- In an orthogonal frame, matching signs in the first two coordinates suffice
when the second product is strict and the last coordinate of v vanishes. -/
theorem frame_sign {a b c u v : V3} (hab : inner ℝ a b = 0)
    (hac : inner ℝ a c = 0) (hbc : inner ℝ b c = 0)
    (ha : 0 < ‖a‖^2) (hc : 0 < ‖c‖^2)
    (hau : inner ℝ a u ≤ 0) (hav : inner ℝ a v ≤ 0)
    (hbu : 0 < inner ℝ b u) (hbv : 0 < inner ℝ b v)
    (hcv : inner ℝ c v = 0) : 0 < inner ℝ u v := by
  apply pos_of_mul_pos_right _ (mul_nonneg (mul_nonneg ha.le (sq_nonneg ‖b‖)) hc.le)
  rw [Rectangle.resolve_three hab hac hbc,hcv,mul_zero,add_zero,mul_assoc _ (inner ℝ a u)]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (sq_nonneg _) hc.le) (mul_nonneg_of_nonpos_of_nonpos hau hav))
    (mul_pos (mul_pos (mul_pos ha hc) hbu) hbv)

/-- The rectangle makes this pairing strictly positive even when the first
two lengths tie. The sign comes from the bridge coordinate. -/
theorem Expansion.frame_positive (h : Expansion x w) (hs : ‖x 1‖ ≤ ‖x 0‖) :
    0 < inner ℝ (x 0 + x 1) (x 2 - x 5) := by
  obtain ⟨hab,hac,hbc,_⟩ := h.toInput.rectangle
  have e := h.entries
  refine frame_sign hab hac hbc h.chord_pos h.toInput.last_pos ?_ ?_ ?_ ?_ ?_
  · rw [chord,inner_sub_left,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (x 0) (x 1)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2]
  · rw [chord,inner_sub_left,inner_sub_right,inner_sub_right,e.g12,e.g15,e.g02,e.g05]
    linarith only [h.pos 0,h.pos 2,h.pos 3,h.pos 5,h.pos 6,h.pos 10]
  · have he : x 0 + x 1 = chord x + (x 0 + x 0) := by unfold chord; abel
    rw [he,inner_add_right,real_inner_comm (chord x) (bridge x),hab,
      inner_add_right,real_inner_comm (x 0) (bridge x),bridge,D,inner_sub_right,
      inner_add_right,inner_add_right,e.g02,e.g03,e.g04,e.g05]
    linarith only [h.axis_signs.1]
  · have he : bridge x = x 2 - x 5 + (x 3 + x 4) := by unfold bridge D; abel
    rw [he,inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (x 2 - x 5),
      inner_sub_left,inner_add_right,inner_add_right,e.g23,e.g24,
      real_inner_comm (x 3) (x 5),real_inner_comm (x 4) (x 5),e.g35,e.g45]
    linarith only [sq_nonneg ‖x 2 - x 5‖,h.pos 2,h.pos 3,h.pos 6,h.cross_pos.2,e.cross.2]
  · rw [real_inner_comm,inner_sub_left,e.g26,e.g56,sub_self]

theorem Expansion.frame_negative (h : Expansion x w) (ho : ‖x 2‖ ≤ ‖x 5‖) :
    inner ℝ (x 0 + x 1) (x 2 - x 5) < 0 := by
  have ht := h.turn_le ho
  have hn := h.cross12
  have e := h.entries
  rw [e.cross.1,e.cross.2,turn,e.g23,offset] at ht
  rw [e.g12] at hn
  rw [inner_add_left,inner_sub_right,inner_sub_right,e.g02,e.g05,e.g12,e.g15]
  linarith only [ht,hn]

theorem Expansion.reverse25 (h : Expansion x w) (hs : ‖x 1‖ ≤ ‖x 0‖) :
    ‖x 5‖ < ‖x 2‖ := by
  by_contra! ho
  exact (h.frame_negative ho).not_ge (h.frame_positive hs).le

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
