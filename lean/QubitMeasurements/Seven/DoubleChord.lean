import QubitMeasurements.Seven.DoubleRadial

/-! A sharp interpolation bound for the split D. Both endpoints allow equality. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

theorem compare_cost {z u r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r)
    (h : u^2 + 2*r*u ≤ z^2 + 2*r*z) : u ≤ z := by
  by_contra! hu
  have hp := mul_pos (sub_pos.mpr hu) (show 0 < u+z+2*r by linarith)
  linarith

theorem chord {a c p q d u s U Q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hU : 0 ≤ U) (hQ : 0 ≤ Q) (eU : U^2 + 2*a*U = d^2) (eQ : Q^2 + 2*c*Q = d^2)
    (ep : p = U*s) (he : p^2 + q^2 + 2*(a*p + c*q) ≤ d^2)
    (hu : u^2 + 2*(a*p + c*q)*u ≤ d^2 * (p^2 + q^2)) :
    u ≤ U^2*s + Q^2*(1-s) := by
  have hr : 0 ≤ a*p + c*q := by positivity
  have hh := sub_nonneg.mpr hs'
  rcases le_total q (Q*(1-s)) with h|h
  · have hx : u ≤ U*p + Q*q := by
      apply compare_cost (by positivity) hr
      apply hu.trans
      have hm : 0 ≤ 2*p*q*(U*Q + a*Q + c*U) := by positivity
      linarith only [hm,congrArg (fun t => t*p^2) eU,congrArg (fun t => t*q^2) eQ]
    rw [ep] at hx
    linarith only [hx,mul_le_mul_of_nonneg_left h hQ]
  · have hx : d^2 ≤ U^2*s + Q^2*(1-s) + 2*(a*p+c*q) := by
      rw [ep]
      linarith only [congrArg (fun t => t*s) eU,congrArg (fun t => t*(1-s)) eQ,
        mul_le_mul_of_nonneg_left h hc]
    apply compare_cost (by positivity) hr
    apply hu.trans
    calc
      _ ≤ d^2 * (U^2*s + Q^2*(1-s)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg d)
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right hx
          (show 0 ≤ U^2*s + Q^2*(1-s) by positivity)]

theorem last_cost {a c p q d e h : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : d ≤ h)
    (he : e^2 + 2*(a*p + c*q) ≤ d^2) (he' : p^2 + q^2 ≤ e^2)
    (hu : (h^2 - d^2) * (h^2 - e^2) = d^2 * (p^2 + q^2)) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ p = gap a d * s ∧
      h^2 ≤ d^2 + gap a d ^ 2*s + gap c d ^ 2*(1-s) := by
  have hU : 0 < gap a d := by
    rcases (gap_nonneg a d).eq_or_lt with hh|hh
    · have hz := gap_eq a d
      rw [← hh] at hz
      nlinarith
    · exact hh
  have hl : p ≤ gap a d := gap_le ha (by linarith [sq_nonneg q,mul_nonneg hc hq])
  have h1 := div_nonneg hp hU.le
  have h2 := (div_le_one hU).mpr hl
  have h3 := (mul_div_cancel₀ p hU.ne').symm
  have h4 : (h^2 - d^2)^2 + 2*(a*p+c*q)*(h^2-d^2) ≤ d^2*(p^2+q^2) := by
    linarith only [hu,mul_le_mul_of_nonneg_right he
      (sub_nonneg.mpr (pow_le_pow_left₀ hd.le hs 2))]
  refine ⟨_,h1,h2,h3,?_⟩
  linarith only [chord ha hc hp hq h1 h2 hU.le (gap_nonneg c d) (gap_eq a d)
    (gap_eq c d) h3 (by linarith) h4]

end

end QubitSettings.Seven.Census.Thirteen.Doubled
