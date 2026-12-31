import QubitMeasurements.Seven.OppositeAccount

/-! The two supports control each paired error. The product bound includes both endpoints of the transition. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def offsetPay (x : Fin 7 → V3) :=
  max 0 (14/100*(S x-1/9)+16/100*‖common x‖^2-12/100*D x)

def rate (x : Fin 7 → V3) :=
  max (2*D x) (532/100*D x-138/10*offsetPay x)

variable {x : Fin 7 → V3}

theorem offset_nonneg (x : Fin 7 → V3) : 0 ≤ offsetPay x := le_max_left _ _

theorem Candidate.rate_pos (h : Candidate x) : 0 < rate x :=
  lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ)<2) h.rel.paid) (le_max_left _ _)

theorem rate_bound {w : ℝ} (hb : 2*D x ≤ 4*w)
    (ht : 6976/1000*D x - 1932/1000*(S x-1/9) - 2208/1000*‖common x‖^2 ≤ 4*w) :
    rate x ≤ 4*w := by
  refine max_le hb ?_
  have hl : 14/100*(S x-1/9)+16/100*‖common x‖^2-12/100*D x ≤ offsetPay x :=
    le_max_right _ _
  linarith only [hl,ht]

theorem Candidate.product (h : Candidate x) :
    4*(D x)^2 ≤ (rate x+4*D x)*(43/100*D x+offsetPay x) := by
  have hd := h.rel.paid
  have hp := offset_nonneg x
  have hz : 0 ≤ 43/100*D x+offsetPay x := by positivity
  rcases le_total (offsetPay x) (24/100*D x) with he|he
  · have ht : 532/100*D x-138/10*offsetPay x ≤ rate x := le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right ht hz,mul_nonneg hp (sub_nonneg.mpr he),
      mul_nonneg hd.le hp,sq_nonneg (D x)]
  · have ht : 2*D x ≤ rate x := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_right ht hz,mul_le_mul_of_nonneg_left he hd.le,
      sq_nonneg (D x)]

theorem Candidate.pair (h : Candidate x) {p q : ℝ}
    (hp : rate x ≤ 4*p) (hq : rate x ≤ 4*q) (A K L M N : V3) :
    rate x/8 * ‖paired A K L M N‖^2 ≤ twoCost p q A K L M N := by
  have hu (P Q : V3) : ‖P+Q‖^2 ≤ 2*(‖P‖^2+‖Q‖^2) := by
    have hs := sq_nonneg ‖P-Q‖
    rw [norm_sub_sq_real] at hs
    rw [norm_add_sq_real]
    linarith only [hs]
  unfold paired twoCost
  linarith only [mul_le_mul_of_nonneg_left (hu (A-K+L) (A-M-N)) h.rate_pos.le,
    mul_le_mul_of_nonneg_right hp (sq_nonneg ‖A-K+L‖),
    mul_le_mul_of_nonneg_right hq (sq_nonneg ‖A-M-N‖)]

def fee0 (x y : Fin 7 → V3) :=
  rate x/8 * ‖paired (y 0) (y 3) (y 4) (y 5) (y 6)‖^2
def fee1 (x y : Fin 7 → V3) :=
  rate x/8 * ‖paired (y 1) (y 3) (y 5) (y 6) (y 4)‖^2
def fee2 (x y : Fin 7 → V3) :=
  rate x/8 * ‖paired (y 2) (y 3) (y 6) (y 4) (y 5)‖^2

theorem Candidate.six (h : Candidate x) (y : Fin 7 → V3) :
    fee0 x y+fee1 x y+fee2 x y ≤ sixBill x y := by
  exact add_le_add (add_le_add
    (h.pair (rate_bound h.pA_base h.pA_tilted) (rate_bound h.qA_base h.qA_tilted)
      (y 0) (y 3) (y 4) (y 5) (y 6))
    (h.pair (rate_bound h.pB_base h.pB_tilted) (rate_bound h.qB_base h.qB_tilted)
      (y 1) (y 3) (y 5) (y 6) (y 4)))
    (h.pair (rate_bound h.pC_base h.pC_tilted) (rate_bound h.qC_base h.qC_tilted)
      (y 2) (y 3) (y 6) (y 4) (y 5))

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
