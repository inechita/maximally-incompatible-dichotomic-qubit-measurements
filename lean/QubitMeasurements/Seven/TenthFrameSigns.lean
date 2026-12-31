import QubitMeasurements.Seven.TenthFrameGram

/-! Three singleton deficits and the ten pairs that remain strictly positive. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

structure Interior (w : Fin 10 → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ w a
  p3 : 0 < w 8 + w 9
  p5 : 0 < w 6
  p16 : 0 < w 1 + w 2
  p24 : 0 < w 2 + w 3
  p26 : 0 < w 2 + w 8
  p30 : 0 < w 2 + w 5
  p31 : 0 < w 0 + w 2
  p32 : 0 < w 0 + w 9
  p47 : 0 < w 1 + w 9
  p49 : 0 < w 7
  p55 : 0 < w 4
  p56 : 0 < w 3 + w 9
  p62 : 0 < w 5 + w 9

set_option maxHeartbeats 4000000 in
theorem Expansion.strict (h : Expansion x w) : Interior w := by
  constructor
  · exact h.pos
  · have hs := h.slack (Slack.word 3)
    have hm := h.toInput.miss (q := 3) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 3) = ![0,0,0,0,0,0,0,0,1,1] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 5)
    have hm := h.toInput.miss (q := 5) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 5) = ![0,0,0,0,0,0,1,0,0,0] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 16)
    have hm := h.toInput.miss (q := 16) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 16) = ![0,1,1,0,0,0,0,0,0,0] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 24)
    have hm := h.toInput.miss (q := 24) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 24) = ![0,0,1,1,0,0,0,0,0,0] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 26)
    have hm := h.toInput.miss (q := 26) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 26) = ![0,0,1,0,0,0,0,0,1,0] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 30)
    have hm := h.toInput.miss (q := 30) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 30) = ![0,0,1,0,0,1,0,0,0,0] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 31)
    have hm := h.toInput.miss (q := 31) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 31) = ![1,0,1,0,0,0,0,0,0,0] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 32)
    have hm := h.toInput.miss (q := 32) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 32) = ![1,0,0,0,0,0,0,0,0,1] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 47)
    have hm := h.toInput.miss (q := 47) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 47) = ![0,1,0,0,0,0,0,0,0,1] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 49)
    have hm := h.toInput.miss (q := 49) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 49) = ![0,0,0,0,0,0,0,1,0,0] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 55)
    have hm := h.toInput.miss (q := 55) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 55) = ![0,0,0,0,1,0,0,0,0,0] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 56)
    have hm := h.toInput.miss (q := 56) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 56) = ![0,0,0,1,0,0,0,0,0,1] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]
  · have hs := h.slack (Slack.word 62)
    have hm := h.toInput.miss (q := 62) (by decide +kernel)
    have hf : ∀ a, rays a (Slack.word 62) = ![0,0,0,0,0,1,0,0,0,1] a := by decide +kernel
    simp only [hf,sum10,Matrix.cons_val,Int.cast_zero,Int.cast_one,mul_zero,mul_one,zero_add,add_zero] at hs
    unfold row at hm
    linarith only [hs,hm]

theorem Expansion.changed_chord (h : Expansion x w) :
    inner ℝ (x 2) (x 4) < 0 := by
  rw [h.entries.g24]
  exact neg_neg_of_pos h.strict.p55

def signs : Fin 7 → ℤˣ := ![1,1,1,1,1,1,-1]

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
