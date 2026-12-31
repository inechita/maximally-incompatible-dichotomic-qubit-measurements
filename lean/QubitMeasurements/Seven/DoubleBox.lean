import QubitMeasurements.Seven.DoubleTrial

/-! Rational upper and lower certificates. The comparison tests are closed at box faces. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

theorem gap_upper {w x w₀ x₁ r : ℝ} (hw : w₀ ≤ w) (hx : 0 ≤ x) (hx' : x ≤ x₁)
    (hw' : 0 ≤ w₀) (hr : 0 ≤ r) (he : x₁^2 ≤ r^2 + 2*w₀*r) : gap w x ≤ r := by
  apply compare_cost hr hw'
  linarith only [gap_eq w x,he,pow_le_pow_left₀ hx hx' 2,
    mul_le_mul_of_nonneg_right hw (gap_nonneg w x)]

theorem gap_lower {w x w₁ x₀ r : ℝ} (hw : w ≤ w₁) (hx : 0 ≤ x₀) (hx' : x₀ ≤ x)
    (hw' : 0 ≤ w) (hr : 0 ≤ r) (he : r^2 + 2*w₁*r ≤ x₀^2) : r ≤ gap w x := by
  apply gap_le hw'
  linarith only [he,pow_le_pow_left₀ hx hx' 2,mul_le_mul_of_nonneg_right hw hr]

theorem edge_bound {w x x₁ r H : ℝ} (hx : 0 ≤ x) (hx' : x ≤ x₁) (h : gap w x ≤ r)
    (hh : 0 ≤ H) (he : x₁^2 + r^2 ≤ H^2) : edge w x ≤ H := by
  nlinarith only [edge_sq w x,he,hh,pow_le_pow_left₀ hx hx' 2,
    pow_le_pow_left₀ (gap_nonneg w x) h 2]

theorem co_lower {d d₁ C : ℝ} (hd : 0 ≤ d) (hd' : d ≤ d₁)
    (h : C^2 + d₁^2 ≤ 1) : C ≤ co d := by
  unfold co
  exact Real.le_sqrt_of_sq_le (by linarith only [h,pow_le_pow_left₀ hd hd' 2])

theorem co_upper {d d₀ B : ℝ} (hd : 0 ≤ d₀) (hd' : d₀ ≤ d)
    (hb : 0 ≤ B) (h : 1 ≤ B^2 + d₀^2) : co d ≤ B := by
  unfold co
  exact (Real.sqrt_le_iff.mpr ⟨hb,by linarith only [h,pow_le_pow_left₀ hd hd' 2]⟩)

theorem price_test {a d n M a₀ m F G H T U u q : ℝ} (x : Trial a d n)
    (hM : M ≤ hyp 1 a) (ha : a₀ ≤ a) (hm : pivotLen d n ≤ m)
    (hf : edge (co d) a ≤ F) (hg : edge a n ≤ G) (hh : edge a d ≤ H)
    (ht : T ≤ gap a n) (hu : U ≤ gap a d) (hu' : gap a d ≤ u) (hq : gap (co d) d ≤ q)
    (hu0 : 0 ≤ U) (e1 : G/3 ≤ T) (e2 : H*u/3 ≤ U^2 - q^2)
    (e3 : F + 137/144*m + G + H < (cut - 25/144)*M + (a₀+T+U)/6) : False := by
  have e4 : 2 * edge a d * gap a d * (1/6) ≤ gap a d ^ 2 - gap (co d) d ^ 2 := by
    linarith only [e2,pow_le_pow_left₀ hu0 hu 2,pow_le_pow_left₀ (gap_nonneg (co d) d) hq 2,
      mul_le_mul hh hu' (gap_nonneg a d) ((edge_nn a d).trans hh)]
  have he := x.price (1/6) (by norm_num) (by linarith only [hg,e1,ht]) e4
  unfold cut at he e3
  linarith only [he,e3,hM,ha,hm,hf,hg,hh,ht,hu]

end

end QubitSettings.Seven.Census.Thirteen.Doubled
