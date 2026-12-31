import QubitMeasurements.Seven.TenthFrameFlanks

/-! A single oriented list realizes the entire projected matrix. The heights scale with the two axis lengths. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {r : Fin 7 → ℝ}

def oriented (x : Fin 7 → V3) (i : Fin 7) :=
  heightGram x 0 i / Real.sqrt (heightGram x 0 0)

structure HeightList (x : Fin 7 → V3) (v : Fin 7 → ℝ) : Prop where
  exactGram : ∀ i j, heightGram x i j = v i * v j
  pos0 : 0 < v 0
  neg1 : v 1 < 0
  neg2 : v 2 < 0
  zero3 : v 3 = 0
  pos4 : 0 < v 4
  neg5 : v 5 < 0
  zero6 : v 6 = 0

theorem Expansion.oriented_list (h : Expansion x w) : HeightList x (oriented x) := by
  have hp := h.positive_pivot
  have hg := Real.sqrt_pos.mpr hp
  refine ⟨?_,div_pos hp hg,div_neg_of_neg_of_pos h.inner_signs.1 hg,
    div_neg_of_neg_of_pos h.inner_signs.2.1 hg,?_,div_pos h.outer_signs.1 hg,
    div_neg_of_neg_of_pos h.outer_signs.2 hg,?_⟩
  · intro i j
    unfold oriented
    rw [div_mul_div_comm,← h.pivot_product,← sq,Real.sq_sqrt hp.le]
    exact (mul_div_cancel_left₀ _ hp.ne').symm
  · unfold oriented heightGram
    rw [real_inner_self_eq_norm_sq,h.entries.g36]
    ring
  unfold oriented heightGram
  rw [real_inner_self_eq_norm_sq,real_inner_comm (x 3) (x 6),h.entries.g36]
  ring

theorem Expansion.unique_list (h : Expansion x w) {v : Fin 7 → ℝ}
    (hv : HeightList x v) : v = oriented x := by
  have hh : v 0 = oriented x 0 := by
    have he := (hv.exactGram 0 0).symm.trans (h.oriented_list.exactGram 0 0)
    nlinarith only [he,hv.pos0,h.oriented_list.pos0]
  funext i
  have he := (hv.exactGram 0 i).symm.trans (h.oriented_list.exactGram 0 i)
  rw [← hh] at he
  exact mul_left_cancel₀ hv.pos0.ne' he

theorem Expansion.pole_gap (h : Expansion x w) :
    -oriented x 2 > oriented x 0 := by
  have e := h.products h.root
  have hs : 0 < axisS w := h.strict.p47
  have hp : 0 < axisP w := h.strict.p32
  have hg := mul_pos h.axis_positive.1 h.axis_positive.2
  have ht : 0 < heightGram x 1 2 + heightGram x 0 1 := by
    rw [e.h12,e.h01]
    unfold centerProduct lower
    have hz := mul_pos (add_pos hs hp) hg
    have ha := mul_pos (mul_pos hs (add_pos hs h.strict.p55)) h.axis_positive.2
    have hb := mul_pos (mul_pos hp (add_pos hp h.strict.p49)) h.axis_positive.1
    have hc := mul_pos (mul_pos (show 0 < armB w from h.strict.p56) hs) h.axis_positive.2
    have hd := mul_pos (mul_pos (show 0 < armD w from h.strict.p62) hp) h.axis_positive.1
    unfold axisP at hz
    unfold separation
    linarith only [hz,ha,hb,hc,hd]
  rw [h.oriented_list.exactGram,h.oriented_list.exactGram] at ht
  by_contra! hn
  linarith only [ht,mul_le_mul_of_nonpos_right hn h.oriented_list.neg1.le]

theorem Expansion.signed_lift (h : Expansion x w) (hr : Root w r) :
    HeightInterval r w ∧ (∃! v, HeightList x v) ∧
    -oriented x 2 > oriented x 0 ∧ centerProduct r w = -(oriented x 0 * oriented x 1) := by
  refine ⟨h.interval hr,⟨_,h.oriented_list,fun _ hv => h.unique_list hv⟩,h.pole_gap,?_⟩
  rw [← h.oriented_list.exactGram,(h.products hr).h01,neg_neg]

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
