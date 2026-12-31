import QubitMeasurements.Seven.OmitPriceCap

/-! Lower bound for the harmonic combination of the two direction weights on each face. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def paired (A K L M N : V3) := (A-K+L)+(A-M-N)

variable {x : Fin 7 → V3} {A B C U V W : V3} {d e f : ℝ}

theorem Competitive.pair (h : Competitive x) (ha : Face A B C U d)
    (hb : Face B C A V e) (hc : Face C A B W f)
    (hs : ‖A‖^2+‖B‖^2+‖C‖^2 = S x)
    (hv : (‖A‖-Real.sqrt 3/9)^2+(‖B‖-Real.sqrt 3/9)^2+(‖C‖-Real.sqrt 3/9)^2 = variance x)
    (hz : inner ℝ A U + inner ℝ B V + inner ℝ C W = Z x)
    (hd : d+e+f = D x) (X K L M N : V3) :
    pairPrice x/8 * ‖paired X K L M N‖^2 ≤
      twoCost (north A U (common x) e f) (south A U (common x)) X K L M N := by
  let p := north A U (common x) e f
  let q := south A U (common x)
  have he : e+f ≤ 149/10000 := by linarith only [hd,h.limit,ha.paid]
  have hl : 4337985/10000000 + S x ≤ Z x := by
    linarith only [budget h.input h.score,sum_norm x,mass h.input]
  have hw : 1837985/10000000 - 875/1000*S x + 1125/1000*‖A‖^2 - 3/4*(e+f) ≤ 2*(p+q) := by
    unfold p q north south
    linarith only [hl,hs,hz,hb.radial,hc.radial,support B V (k:=4) (by norm_num),
      support C W (k:=4) (by norm_num)]
  have h1 : 387/10000 + 1125/1000*‖A‖^2 ≤ 2*(p+q) := by
    linarith only [h.trace,hw,he]
  have h2 : 89/100*‖common x‖^2+58/10000 ≤ 2*(p+q) - pairPrice x := by
    linarith only [hw,he,h.price_cap _ _ _ hs hv]
  have hp : 0 < p+q := by linarith only [h1,sq_nonneg ‖A‖]
  have ht := (cross_control (norm_nonneg _) (norm_nonneg _) (add_nonneg hb.paid.le hc.paid.le)
    he (abs_real_inner_le_norm A (common x))).trans
      (mul_le_mul h1 h2 (by positivity) (by positivity))
  have hj : 2*(p-q) = inner ℝ A (common x) - (e+f) := by unfold p q north south; ring
  rw [← hj] at ht
  exact harmonic_control hp (by linarith only [ht]) _ _

end

end QubitSettings.Seven.Census.Thirteen.Omissions
