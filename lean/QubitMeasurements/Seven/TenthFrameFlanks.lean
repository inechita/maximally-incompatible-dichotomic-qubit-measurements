import QubitMeasurements.Seven.TenthFrameOrient

/-! The projections of columns 4 and 5 cannot point the wrong way. Each bad sign forces the other and gives strict, incompatible tilt bounds. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}


variable {r : Fin 7 → ℝ}

theorem Expansion.pivot_product (h : Expansion x w) (i j : Fin 7) :
    heightGram x 0 0 * heightGram x i j = heightGram x 0 i * heightGram x 0 j := by
  rw [h.height_minor 0 0 i j,height_symm x i 0,mul_comm]

theorem Expansion.sum_pivot (h : Expansion x w) (j : Fin 7) :
    heightGram x 0 0 * (heightGram x 1 j + heightGram x 2 j) =
    (heightGram x 0 1 + heightGram x 0 2) * heightGram x 0 j := by
  rw [mul_add,add_mul,h.pivot_product,h.pivot_product]

theorem Expansion.left_flip (h : Expansion x w) (hr : Root w r)
    (ha : heightGram x 0 4 ≤ 0) :
    0 ≤ heightGram x 0 5 ∧
    (armD w)^2 * r 3 < tiltL r w ∧ (w 4)^2 * r 6 < tiltM r w := by
  have e := h.products hr
  have hs := add_neg h.inner_signs.1 h.inner_signs.2.1
  have hz : 0 ≤ heightGram x 1 4 + heightGram x 2 4 := by
    apply nonneg_of_mul_nonneg_right _ h.positive_pivot
    rw [h.sum_pivot]
    exact mul_nonneg_of_nonpos_of_nonpos hs.le ha
  have pos := mul_pos e.axis3 e.axis6
  have hd : 0 < armD w := h.strict.p62
  have hf : 0 < lateral w := h.strict.p3
  have hc := h.strict.p5
  have ht := h.strict.p55
  have hl := mul_pos (add_pos hd hc) pos
  have hm := mul_pos (add_pos hf ht) pos
  have hk : heightGram x 4 5 < 0 := by
    linarith only [e.h04,e.h45,e.col4,ha,hz,mul_pos hd pos,mul_pos ht pos,
      mul_nonneg (sq_nonneg (armD w)) e.axis3.le,mul_nonneg (sq_nonneg (w 4)) e.axis6.le]
  have hp := mul_neg_of_pos_of_neg h.positive_pivot hk
  rw [h.pivot_product] at hp
  refine ⟨?_,by linarith only [e.h04,ha,hl],by linarith only [e.col4,hz,hm]⟩
  by_contra! hn
  exact hp.not_ge (mul_nonneg_of_nonpos_of_nonpos ha hn.le)

theorem Expansion.right_flip (h : Expansion x w) (hr : Root w r)
    (ha : 0 ≤ heightGram x 0 5) :
    heightGram x 0 4 ≤ 0 ∧
    (armB w)^2 * r 6 < tiltM r w ∧ (w 7)^2 * r 3 < tiltL r w := by
  have e := h.products hr
  have hs := add_neg h.inner_signs.1 h.inner_signs.2.1
  have hz : heightGram x 1 5 + heightGram x 2 5 ≤ 0 := by
    apply le_of_mul_le_mul_left _ h.positive_pivot
    rw [mul_zero,h.sum_pivot]
    exact mul_nonpos_of_nonpos_of_nonneg hs.le ha
  have pos := mul_pos e.axis3 e.axis6
  have hb : 0 < armB w := h.strict.p56
  have hf : 0 < lateral w := h.strict.p3
  have hc := h.strict.p5
  have hu := h.strict.p49
  have hl := mul_pos (add_pos hb hc) pos
  have hm := mul_pos (add_pos hf hu) pos
  have hk : heightGram x 4 5 < 0 := by
    linarith only [e.h05,e.h45,e.col5,ha,hz,mul_pos hb pos,mul_pos hu pos,
      mul_nonneg (sq_nonneg (armB w)) e.axis6.le,mul_nonneg (sq_nonneg (w 7)) e.axis3.le]
  have hp := mul_neg_of_pos_of_neg h.positive_pivot hk
  rw [h.pivot_product] at hp
  refine ⟨?_,by linarith only [e.h05,ha,hl],by linarith only [e.col5,hz,hm]⟩
  by_contra! hn
  exact hp.not_ge (mul_nonneg hn.le ha)

theorem Expansion.outer_signs (h : Expansion x w) :
    0 < heightGram x 0 4 ∧ heightGram x 0 5 < 0 := by
  have hn (ha : heightGram x 0 4 ≤ 0) : False := by
    obtain ⟨hk,h1,h2⟩ := h.left_flip h.root ha
    obtain ⟨_,h3,h4⟩ := h.right_flip h.root hk
    have hg := h.axis_positive
    have ht := h.strict.p55
    have hu := h.strict.p49
    have hb : 0 < armB w := h.strict.p56
    have hd : 0 < armD w := h.strict.p62
    obtain ⟨hx,hy⟩ := hg
    have hm := mul_lt_mul_of_pos_right h1 (show 0 < (w 4)^2 * ‖x 6‖^2 by positivity)
    have hp := hm.trans (mul_lt_mul_of_pos_left h2 (by unfold tiltL; positivity))
    have hq := mul_lt_mul_of_pos_right h3 (show 0 < (w 7)^2 * ‖x 3‖^2 by positivity)
    have hs := hq.trans (mul_lt_mul_of_pos_left h4 (by unfold tiltM; positivity))
    unfold tiltL tiltM at hp hs
    have le : armD w * w 4 < armB w * w 7 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ armD w * w 4 * ‖x 3‖^2 * ‖x 6‖^2 by positivity)
      linarith only [hp]
    have ge : armB w * w 7 < armD w * w 4 := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ armB w * w 7 * ‖x 3‖^2 * ‖x 6‖^2 by positivity)
      linarith only [hs]
    exact le.not_ge ge.le
  exact ⟨lt_of_not_ge hn, lt_of_not_ge fun hm => hn (h.right_flip h.root hm).1⟩

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
