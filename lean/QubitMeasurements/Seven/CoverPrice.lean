import QubitMeasurements.Seven.DoubleResults

/-! One fixed price works throughout the central rectangle, including its faces. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def Central (a d n : ℝ) : Prop := a ≤ 2/5 ∧ 1/2 ≤ d ∧ d ≤ 7/10 ∧ 2/5 ≤ n

theorem co_circle {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) : co x ^ 2 + x^2 = 1 := by
  unfold co
  rw [Real.sq_sqrt (by nlinarith)]
  ring

theorem price_side {a n : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2/5) (hn : 2/5 ≤ n) :
    2 * edge a n * (1/10) ≤ gap a n := by
  have ht : 4/25 ≤ gap a n := gap_lower hu (by norm_num) hn ha (by norm_num) (by norm_num)
  have hp := mul_nonneg (sub_nonneg.mpr hu) (gap_nonneg a n)
  nlinarith only [ht,hp,edge_sq a n,gap_eq a n]

theorem price_ratio {a d : ℝ} (ha : a ≤ 2/5) (hd : 1/2 ≤ d) (hu : d ≤ 7/10) :
    gap (co d) d ≤ 71/100 * gap a d := by
  have hn : 0 ≤ d := by linarith
  have hc : 71/100 ≤ co d := co_lower hn hu (by norm_num)
  have he : hyp (co d) d = 1 := by
    nlinarith only [hyp_pos (co d) d,hyp_sq (co d) d,co_circle hn (by linarith)]
  have hg : hyp a d + a ≤ 71/100 * (1 + co d) := by
    have hu' : hyp a d ≤ 81/100 ∨ a < 0 := by
      by_cases h : a < 0
      · exact Or.inr h
      · left; nlinarith only [hyp_sq a d,h,ha,hn,hu]
    rcases hu' with h|h
    · linarith
    · have hp : hyp a d ≤ d - a := by
        nlinarith only [hyp_sq a d,hn,h,mul_nonpos_of_nonpos_of_nonneg h.le hn]
      linarith
  have hm (x : ℝ) : gap x d * (hyp x d + x) = d^2 := by
    unfold gap
    linarith only [hyp_sq x d]
  have hv := hm (co d)
  rw [he] at hv
  apply le_of_mul_le_mul_right _ (show 0 < 1 + co d by linarith)
  linarith only [mul_le_mul_of_nonneg_left hg (gap_nonneg a d),hm a,hv]

theorem price_end {a d : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2/5) (hd : 1/2 ≤ d)
    (hx : d ≤ 7/10) :
    2 * edge a d * gap a d * (1/10) ≤ gap a d ^ 2 - gap (co d) d ^ 2 := by
  have ht : 6/25 ≤ gap a d := gap_lower hu (by norm_num) hd ha (by norm_num) (by norm_num)
  have hp := mul_nonneg (sub_nonneg.mpr hu) (gap_nonneg a d)
  have he : edge a d ≤ 12/5 * gap a d := by
    nlinarith only [ht,hp,edge_sq a d,gap_eq a d]
  linarith only [mul_le_mul_of_nonneg_right he (gap_nonneg a d),
    pow_le_pow_left₀ (gap_nonneg (co d) d) (price_ratio hu hd hx) 2,sq_nonneg (gap a d)]

theorem support_norm {x y p q : ℝ} (h : p^2 + q^2 ≤ 1) : p*x+q*y ≤ hyp x y := by
  have hp := mul_le_mul_of_nonneg_right h (show 0 ≤ x^2+y^2 by positivity)
  have he : (p*x+q*y)^2 ≤ hyp x y ^ 2 := by
    rw [hyp_sq]
    linarith only [hp,sq_nonneg (p*y-q*x)]
  nlinarith only [he,hyp_pos x y]

theorem Trial.coupled {a d n : ℝ} (x : Trial a d n) (h : Central a d n) :
    270977 * hyp 1 a + 13470 * (d+n) ≤
      150000 * edge (co d) a + 145625 * pivotLen d n + 150000 * edge a n +
      150000 * high a d + 1860 * a := by
  obtain ⟨ha,hd,hu,hn⟩ := h
  have h0 : 0 ≤ a := by linarith only [x.A.1]
  have he := x.price (1/10) (by norm_num) (price_side h0 ha hn) (price_end h0 ha hd hu)
  unfold cut gap at he
  have hs (z : ℝ) : 438/1000*a + 898/1000*z ≤ hyp a z := support_norm (by norm_num)
  have hh : edge a d ≤ high a d := le_max_left _ _
  linarith only [he,hs n,hs d,hh]

end

end QubitSettings.Seven.Census.Thirteen.Doubled
