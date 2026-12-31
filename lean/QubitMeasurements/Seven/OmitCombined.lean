import QubitMeasurements.Seven.OmitOffset

/-! Combine the three cyclic estimates before discarding any signed contrasts. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def walshCost (a b c d : ℝ) :=
  (a+b-c-d)^2 + (a+c-d-b)^2 + (a+d-b-c)^2

def walshSq (x : Fin 7 → V3) :=
  walshCost (‖x 3‖^2) (‖x 4‖^2) (‖x 5‖^2) (‖x 6‖^2)

variable {x : Fin 7 → V3}

theorem Zone.offset (h : Zone x) :
    837/1000*‖common x‖^2 ≤ 105/100*walshSq x + 42*D x^2 ∧
    penalty x ≤ 1275/1000*walshSq x - 1/2*‖common x‖^2 := by
  obtain ⟨u,v,w,ht,hu',hv',hw'⟩ := h.coordinates
  have hx := h.window.first
  have hy := h.window.second
  have hz := h.window.third
  have hi := Omissions.body h.input
  have hj := next_row h.input
  have hu := h.block.oriented hy hz hi.u ht hv' hw'
  have hv := h.block.turn.oriented hz hx hj (rotate ht) hw' hu'
  have hw := h.block.turn.turn.oriented hx hy hi.w (rotate (rotate ht)) hu' hv'
  have hm := h.block.common_sq ht hu hv hw
  obtain ⟨h0,k0⟩ := h.block.offset hx hy hz hi.u ht hu hv hw
  obtain ⟨h1,k1⟩ := h.block.turn.offset hy hz hx hj (rotate ht) hv hw hu
  obtain ⟨h2,k2⟩ := h.block.turn.turn.offset hz hx hy hi.w (rotate (rotate ht)) hw hu hv
  unfold contrast at h0 h1 h2 k0 k1 k2
  unfold walshSq walshCost
  rw [contrast0 h.input,contrast1 h.input,contrast2 h.input]
  simp only [inner_add_left,add_sub_cancel_left]
  constructor
  · have hd := h.block.first.paid
    have he := h.block.second.paid
    have hf := h.block.third.paid
    unfold D
    linarith only [h0,h1,h2,hm,mul_pos hd he,mul_pos he hf,mul_pos hf hd]
  · unfold penalty credit
    linarith only [k0,k1,k2,hm]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
