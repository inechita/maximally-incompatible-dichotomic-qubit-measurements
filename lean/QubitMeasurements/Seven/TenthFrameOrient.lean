import QubitMeasurements.Seven.TenthFrameProducts

/-! Column 2 separates the two possible signs of the height product. The proof includes zero-height candidates. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {r : Fin 7 → ℝ}

theorem Expansion.inner_signs (h : Expansion x w) :
    heightGram x 0 1 < 0 ∧ heightGram x 0 2 < 0 ∧ 0 < heightGram x 1 2 := by
  have e := h.products h.root
  have hp : 0 < axisP w := h.strict.p32
  have hs : 0 < axisS w := h.strict.p47
  have ht : 0 < armB w := h.strict.p56
  have hu : 0 < armD w := h.strict.p62
  have hv := h.strict.p31
  have h4 := h.strict.p55
  have h7 := h.strict.p49
  have hb := h.axis_positive.1
  have hc := h.axis_positive.2
  have h12 : 0 < heightGram x 1 2 := by rw [e.h12]; positivity
  have hsum : heightGram x 0 1 + heightGram x 0 2 < 0 := by
    rw [e.h01,e.h02]
    unfold tiltL tiltM
    linarith only [mul_pos (mul_pos ht h4) hc,mul_pos (mul_pos hu h7) hb]
  refine ⟨?_,?_,h12⟩
  · by_contra! hn
    have hh : heightGram x 0 2 < 0 := by linarith only [hsum,hn]
    have hz := mul_nonneg hn (h.height_nonneg 2)
    rw [h.height_minor 0 1 2 2,height_symm x 2 1] at hz
    exact (mul_neg_of_neg_of_pos hh h12).not_ge hz
  by_contra! hn
  have hh : heightGram x 0 1 < 0 := by linarith only [hsum,hn]
  have hz := mul_nonneg hn (h.height_nonneg 1)
  rw [h.height_minor 0 2 1 1] at hz
  exact (mul_neg_of_neg_of_pos hh h12).not_ge hz

theorem Expansion.positive_pivot (h : Expansion x w) : 0 < heightGram x 0 0 := by
  have hm := h.height_square 0 1
  have hp : 0 < heightGram x 0 0 * heightGram x 1 1 := by rw [hm]; exact sq_pos_of_ne_zero h.inner_signs.1.ne
  exact pos_of_mul_pos_left hp (h.height_nonneg 1)

structure HeightInterval (r : Fin 7 → ℝ) (w : Fin 10 → ℝ) : Prop where
  axes : 0 < r 3 ∧ 0 < r 6
  side : 0 < floor0 r w ∧ 0 < floor1 r w
  strict : 0 < centerProduct r w
  upper : centerProduct r w < tiltL r w + tiltM r w
  equation : floor0 r w * floor1 r w = centerProduct r w ^ 2

theorem Expansion.interval (h : Expansion x w) (hr : Root w r) :
    HeightInterval r w := by
  have e := h.products hr
  obtain ⟨ha,hb,_⟩ := h.inner_signs
  have hd := h.height_square 0 1
  rw [e.h00,e.h11,e.h01,neg_sq] at hd
  rw [e.h01] at ha
  rw [e.h02] at hb
  have hh : 0 < centerProduct r w := by linarith only [ha]
  have hz := h.positive_pivot
  rw [e.h00] at hz
  refine ⟨⟨e.axis3,e.axis6⟩,⟨hz,?_⟩,hh,by linarith only [hb],hd⟩
  have hp : 0 < floor0 r w * floor1 r w := by rw [hd]; exact pow_pos hh 2
  exact pos_of_mul_pos_right hp hz.le

theorem Expansion.separation_pos (h : Expansion x w) : w 9 < w 2 := by
  have hi := (h.interval h.root).strict
  unfold centerProduct lower at hi
  have hp : 0 < axisP w := h.strict.p32
  have hs : 0 < axisS w := h.strict.p47
  have ht : 0 < armB w := h.strict.p56
  have hu : 0 < armD w := h.strict.p62
  have hb := h.axis_positive.1
  have hc := h.axis_positive.2
  have hm : 0 < separation w * (‖x 3‖^2 * ‖x 6‖^2) :=
    lt_trans (add_pos (mul_pos (mul_pos ht hs) hc) (mul_pos (mul_pos hu hp) hb)) (sub_pos.mp hi)
  exact sub_pos.mp (pos_of_mul_pos_left hm (by positivity))

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
