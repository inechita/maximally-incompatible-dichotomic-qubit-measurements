import QubitMeasurements.Seven.OmitPairing

/-! The four body lengths retain a quadratic loss. Their signed square contrasts pay for the common component. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def spread (x : Fin 7 → V3) :=
  (‖x 3‖-1/3)^2+(‖x 4‖-1/3)^2+(‖x 5‖-1/3)^2+(‖x 6‖-1/3)^2

theorem walsh_bound (a b c d : ℝ) :
    (a^2+b^2-c^2-d^2)^2 + (a^2+c^2-d^2-b^2)^2 + (a^2+d^2-b^2-c^2)^2 ≤
    4*((a^2-1/9)^2+(b^2-1/9)^2+(c^2-1/9)^2+(d^2-1/9)^2) := by
  linarith only [sq_nonneg (a^2+b^2+c^2+d^2-4/9)]

theorem square_spread {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 47/100) :
    4*(a^2-1/9)^2 ≤ 26/10*(a-1/3)^2 := by
  have h : (a+1/3)^2 ≤ 65/100 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ a+1/3 by linarith)
      (show a+1/3 ≤ 804/1000 by linarith) 2
    linarith only [hh]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (a-1/3))]

theorem shifted (a b : ℝ) : a^2 ≤ 11/10*(a-b)^2 + 11*b^2 := by
  linarith only [sq_nonneg (a-11*b)]

variable {x : Fin 7 → V3}

theorem Zone.body (h : Zone x) :
    energy (P x) (Q x) (T x) (common x) ≤ 286/100*spread x + 22*D x^2 := by
  have hb : 0 ≤ A4.originalBudget x := by
    have hc := h.input.frame
    unfold Bound at hc
    unfold A4.originalBudget
    linarith only [hc]
  have ht (i : Fin 7) := square_spread (norm_nonneg _) ((A4.length_box h.score hb).1 i).2.le
  have hw := walsh_bound ‖x 3‖ ‖x 4‖ ‖x 5‖ ‖x 6‖
  rw [contrast0 h.input,contrast1 h.input,contrast2 h.input] at hw
  simp only [inner_add_left,add_sub_cancel_left] at hw
  let d := -inner ℝ (x 1) (x 2)
  let e := -inner ℝ (x 2) (x 0)
  let f := -inner ℝ (x 0) (x 1)
  have hd : 0 < d := h.block.first.paid
  have he : 0 < e := h.block.second.paid
  have hf : 0 < f := h.block.third.paid
  have hm : (e+f)^2+(f+d)^2+(d+e)^2 ≤ 2*D x^2 := by
    rw [show D x = d+e+f by unfold D d e f; ring]
    linarith only [mul_pos hd he,mul_pos he hf,mul_pos hf hd]
  have h0 := shifted (inner ℝ (P x) (common x)) (e+f)
  have h1 := shifted (inner ℝ (Q x) (common x)) (f+d)
  have h2 := shifted (inner ℝ (T x) (common x)) (d+e)
  simp only [d,e,f] at hm h0 h1 h2
  unfold energy spread
  linarith only [hw,h0,h1,h2,hm,ht 3,ht 4,ht 5,ht 6]

theorem Zone.common_control (h : Zone x) :
    65/100*‖common x‖^2 ≤ 286/100*spread x + 22*D x^2 :=
  (h.block.coercive.lower (by norm_num) (common x)).trans h.body

end

end QubitSettings.Seven.Census.Thirteen.Omissions
