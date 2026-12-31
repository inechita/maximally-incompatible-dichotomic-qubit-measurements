import QubitMeasurements.Seven.OmitMargins

/-! A preliminary upper estimate bounds the body variance before the final signed comparison. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {a b c : ℝ}

theorem Limits.coarse_diag (h : Limits a b c) : diagonal a b c ≤ 890*(b*c)^2 := by
  have hh : b^2+c^2 ≤ 242*(b*c)^2 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h.y 2) (sq_nonneg c),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h.z 2) (sq_nonneg b)]
  have hp : 0 ≤ b*c := by linarith only [h.yz]
  unfold diagonal
  linarith only [mul_le_mul_of_nonneg_right h.yz hp,h.turn.sum,hh,
    mul_le_mul_of_nonneg_right h.top (add_nonneg (sq_nonneg b) (sq_nonneg c)),sq_nonneg (b*c)]

theorem Limits.coarse_mix (h : Limits a b c) : offdiag a b c ≤ 1780*(b*c)*(c*a) := by
  have hx : 1 ≤ 47*47*(b*c)*(c*a) := by
    linarith only [mul_le_mul h.yz h.zx (by norm_num) (by linarith only [h.yz])]
  have ha : 255/100*a+155/1000 ≤ 1 := by linarith only [h.top]
  have hb : 255/100*b+155/1000 ≤ 1 := by linarith only [h.top']
  unfold offdiag
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ b by linarith only [h.y]),
    mul_le_mul_of_nonneg_right hb (show 0 ≤ a by linarith only [h.x]),h.top,h.top',hx]

def uniformCost (a b c r s t : ℝ) :=
  a*bill b c r s t + b*bill c a s t r + c*bill a b t r s

def paid (a b c r s t : ℝ) := b*c*r+c*a*s+a*b*t

theorem Limits.coarse (h : Limits a b c) {r s t : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    uniformCost a b c r s t ≤ 890*(paid a b c r s t)^2 := by
  have ha := h.coarse_diag
  have hb := h.turn.coarse_diag
  have hc := h.turn.turn.coarse_diag
  have hd := h.coarse_mix
  have he := h.turn.coarse_mix
  have hf := h.turn.turn.coarse_mix
  unfold diagonal at ha hb hc
  unfold offdiag at hd he hf
  unfold uniformCost bill paid
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg r),
    mul_le_mul_of_nonneg_right hb (sq_nonneg s),mul_le_mul_of_nonneg_right hc (sq_nonneg t),
    mul_le_mul_of_nonneg_right hd (mul_nonneg hr hs),mul_le_mul_of_nonneg_right he (mul_nonneg hs ht),
    mul_le_mul_of_nonneg_right hf (mul_nonneg ht hr)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
