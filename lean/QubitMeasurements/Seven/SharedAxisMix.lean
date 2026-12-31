import QubitMeasurements.Seven.SharedAxisDisc

/-! Couple the frame budgets at their crossing and retain the exact short-span boundary. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


/-- On a short span use the endpoint of the allowable cost interval
selected by the sign of the coefficient. -/
theorem short_span {l t k S X : ℝ}
    (hl : 0 < l) (hu : l ≤ 1/2) (ht : 0 < t) (ht' : t < 1/2)
    (hk : 0 < k) (hk' : k < t)
    (hf : S ≤ 568/1000-l^2*(1-2*t+2*t^2)) (hx : X ≤ l^2*t*(1-2*t)) :
    S + X + l - (l-t)*k ≤ 1 := by
  rcases le_total t l with h|h
  · linarith only [hf,hx,hu,mul_nonneg (sub_nonneg.mpr h) hk.le,
      sq_nonneg (l*(t-3/8)),sq_nonneg (l-1/2)]
  · have h0 : 568/1000+l-l^2 ≤ 1 := by linarith only [sq_nonneg (l-1/2)]
    have h1 : 568/1000+1/4+l/2-l^2/2 ≤ 1 := by linarith only [sq_nonneg (l-1/2)]
    have he : 0 ≤ 1-4*l^2 := by nlinarith only [hl,hu]
    linarith only [hf,hx,mul_le_mul_of_nonneg_left hk'.le (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1-2*t by linarith only [ht']),
      mul_le_mul_of_nonneg_left h1 ht.le,
      mul_nonneg (mul_nonneg he ht.le) (sub_nonneg.mpr ht'.le)]

theorem frames_cross {l t k S : ℝ} (hl : 1/2 ≤ l) (ht0 : 0 < t) (ht : t < 1/2)
    (hf : S ≤ 568/1000-l^2*(1-2*t+2*t^2))
    (hm : S ≤ 568/1000-l^2+(2*l+3)*(1-t)*l*k) :
    (2*l+3)*(S-(l-t)*k) ≤ (2*l+3)*(568/1000-l^2*(1-2*t+2*t^2))-2*l*t*(l-t) := by
  have hp : 0 < l := by linarith only [hl]
  have hy : 0 < 1-t := by linarith only [ht]
  have ha : 0 ≤ l*(1-t)*(2*l+3)-(l-t) := by
    have hb := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-t by linarith only [ht]) hp.le
    linarith only [hb,hl,ht0,
      mul_nonneg (sq_nonneg l) hy.le]
  apply le_of_mul_le_mul_left _ (mul_pos hp hy)
  linarith only [mul_le_mul_of_nonneg_left hf ha,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (ht.le.trans hl))]

theorem budget_barrier {l t k S X p : ℝ}
    (hl : 0 < l) (hu : l < 1) (ht : 0 < t) (ht' : t < 1/2)
    (hk : 0 < k) (hk' : k < t) (hp : 0 ≤ p)
    (hf : S ≤ 568/1000-l^2*(1-2*t+2*t^2))
    (hm : S ≤ 568/1000-l^2+(2*l+3)*(1-t)*l*k)
    (hx : X ≤ l^2*t*(1-2*t)) (hw : 6*(191/100-l)^2 ≤ 13*(2*S+p)) :
    S + X + l - l*p/2 - (l-t)*k ≤ 1 := by
  rcases le_total l (1/2) with h|h
  · linarith only [short_span hl h ht ht' hk hk' hf hx,mul_nonneg hl.le hp]
  have he := quadratic h hu.le t
  unfold intercept slope curvature at he
  have hg : 0 < 2*l+3 := by positivity
  have hb : 3*(191/100-l)^2/13 - (568/1000-l^2*(1-2*t+2*t^2)) ≤ p/2 := by
    linarith only [hw,hf]
  apply le_of_mul_le_mul_left _ hg
  linarith only [he,frames_cross h ht ht' hf hm,mul_le_mul_of_nonneg_left hx hg.le,
    mul_le_mul_of_nonneg_left hb (mul_pos hg hl).le]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
