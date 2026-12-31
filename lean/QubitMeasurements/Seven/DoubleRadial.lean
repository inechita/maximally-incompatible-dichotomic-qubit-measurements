import QubitMeasurements.Seven.DoubleSplit

/-! Solve the radial equations on the nonnegative branch. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def hyp (a x : ℝ) := Real.sqrt (a^2 + x^2)
def gap (a x : ℝ) := hyp a x - a

theorem hyp_pos (a x : ℝ) : 0 ≤ hyp a x := Real.sqrt_nonneg _

theorem hyp_sq (a x : ℝ) : hyp a x ^ 2 = a^2 + x^2 := Real.sq_sqrt (by positivity)

theorem gap_nonneg (a x : ℝ) : 0 ≤ gap a x := by
  unfold gap
  nlinarith only [hyp_pos a x,hyp_sq a x,sq_nonneg x]

theorem gap_eq (a x : ℝ) : gap a x ^ 2 + 2 * a * gap a x = x^2 := by
  unfold gap
  linarith only [hyp_sq a x]

theorem gap_le {a x t : ℝ} (ha : 0 ≤ a)
    (h : t^2 + 2 * a * t ≤ x^2) : t ≤ gap a x := by
  by_contra! hn
  have hp := gap_nonneg a x
  linarith only [h,gap_eq a x, mul_nonneg ha (sub_nonneg.mpr hn.le),
    mul_pos (sub_pos.mpr hn) (show 0 < t + gap a x from by linarith)]

theorem first_cost {a c f : ℝ} (h : f^2 ≤ 2 * a^2)
    (he : 4 * (a^2 + c^2) * (f^2 - a^2) ≤ f^4) :
    f^2 ≤ a^2 + gap c a ^ 2 := by
  have hz : 2 * hyp c a * c ≤ 2 * (a^2 + c^2) - f^2 := by
    have ht : (2 * hyp c a * c)^2 ≤ (2 * (a^2 + c^2) - f^2)^2 := by
      rw [mul_pow,mul_pow,hyp_sq]
      linarith
    nlinarith only [ht,h,sq_nonneg c]
  unfold gap
  linarith only [hz,hyp_sq c a]

theorem middle_cost {a n g t : ℝ} (ht : 0 ≤ t)
    (h : (g^2 - n^2 + a*t)^2 = (a^2+n^2)*t^2) :
    g^2 ≤ n^2 + gap a n * t := by
  have he : (g^2 - n^2 + a*t)^2 = (hyp a n * t)^2 := by rw [mul_pow,hyp_sq,h]
  unfold gap
  nlinarith only [he,mul_nonneg (hyp_pos a n) ht]

theorem pivot_length {c d n v m e : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hn : 0 ≤ n)
    (hv : 0 ≤ v) (hm : 0 ≤ m) (he : e ≤ 0) (hb : c^2 + d^2 = n^2 + v^2)
    (hs : c^2 = n^2 + m^2 - 2 * e)
    (hr : (c^2 + d^2)*e^2 = (m*n*d)^2) :
    hyp c d * m = c * v - d * n := by
  have hx : hyp c d * (-e) = m*n*d := by
    have h' : (hyp c d * (-e))^2 = (m*n*d)^2 := by rw [mul_pow,neg_sq,hyp_sq,hr]
    nlinarith only [h',mul_nonneg (hyp_pos c d) (neg_nonneg.mpr he),
      show 0 ≤ m*n*d by positivity]
  have ha : (hyp c d * m + d*n)^2 = (c*v)^2 := by
    have hy := congrArg (fun z => hyp c d * z) hx
    change hyp c d * (hyp c d * -e) = hyp c d * (m*n*d) at hy
    rw [← mul_assoc,← sq,hyp_sq] at hy
    rw [add_sq,mul_pow,hyp_sq]
    linear_combination c^2 * hb - (c^2 + d^2) * hs - 2 * hy
  nlinarith only [ha,mul_nonneg (hyp_pos c d) hm,mul_nonneg hd hn,mul_nonneg hc hv]

end

end QubitSettings.Seven.Census.Thirteen.Doubled
