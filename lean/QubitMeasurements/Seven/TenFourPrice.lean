import QubitMeasurements.Basic

/-!
# Two scalar bounds for the four-column variation

Write m for the largest length in the chosen four, p for the mean
of the other three and E for their sum of squared deviations from p.
The two bounds are the endpoint tests at x = T / (m + 3*p) and
x = 1 - p^2. Both follow by subtracting a multiple of the frame slack
and completing squares at the lower endpoint of the L interval.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Four

section
variable {L m p T E : ℝ}

theorem price_ranges (hL : (9553 : ℝ) / 5000 ≤ L)
    (ha : 0 ≤ 3 - 2 * L^2 / 3 - (L - (m + 3*p))^2 / 3 -
      (m + 3*p)^2 / 4 - 3*(T - L/3)^2) :
    m + 3*p ≤ 7/5 ∧ T ≤ 4/5 := by
  have h : 17 * L^2 / 21 + 7*(m + 3*p - 4*L/7)^2 / 12 + 3*(T-L/3)^2 ≤ 3 := by
    apply sub_nonneg.mp
    exact ha.trans_eq (by ring)
  have h0 : (9553 / 5000 : ℝ)^2 ≤ L^2 :=
    pow_le_pow_left₀ (by norm_num) hL _
  have hl : L ≤ 193/100 := by
    by_contra! hn
    have h1 : (193 / 100 : ℝ)^2 ≤ L^2 :=
      pow_le_pow_left₀ (by norm_num) hn.le _
    linarith only [h, h1, sq_nonneg (m + 3*p - 4*L/7), sq_nonneg (T - L/3)]
  constructor
  · by_contra! hn
    have h1 : (7 / 25 : ℝ)^2 ≤ (m + 3*p - 4*L/7)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hn, hl]) _
    linarith only [h, h0, h1, sq_nonneg (T - L/3)]
  · by_contra! hn
    have h1 : (1 / 8 : ℝ)^2 ≤ (T - L/3)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hn, hl]) _
    linarith only [h, h0, h1, sq_nonneg (m + 3*p - 4*L/7)]

set_option maxHeartbeats 2000000 in
theorem first_price {r : ℝ} (hL : (9553 : ℝ) / 5000 ≤ L) (hr : 0 ≤ r)
    (hr' : r ≤ 7/5) (ht : T ≤ 4/5)
    (ha : 0 ≤ 3 - 2*L^2/3 - (L-r)^2/3 - r^2/4 - 3*(T-L/3)^2) :
    0 < 20*r - 16*T - 4*L*r^2 := by
  have hr2 : r^2 ≤ (7/5 : ℝ)^2 := pow_le_pow_left₀ hr hr' _
  have hd : 0 ≤ 28*(4*(L + 9553/5000)/3 - 2*r/3 - 2*T) - 4*r^2 := by
    linarith only [hL, hr', ht, hr2]
  have h0 : 0 < (37340969891 : ℝ) / 185981250000 +
      32591/3750 * (r - 91/100 + 1247/141700)^2 +
      84 * (T - 73/100 - 221/105000)^2 := by positivity
  have h1 := add_pos_of_pos_of_nonneg h0 (mul_nonneg (sub_nonneg.mpr hL) hd)
  have h2 := add_pos_of_pos_of_nonneg h1 (mul_nonneg (show (0 : ℝ) ≤ 28 by norm_num) ha)
  exact h2.trans_eq (by ring)

/-- Retain a quadratic remainder in the tangent bound for the reciprocal. -/
theorem price_tangent (hp : 0 ≤ p) (hb : p ≤ 7/20) (hT : 0 < T) (ht : T ≤ 4/5) :
    (4*m-T)*(1-p^2) + 4*(m-T/2)^2 ≤ 4*(1-p^2)*m^2/T := by
  have h : 0 ≤ 1 - p^2 - T := by
    have hp2 : p^2 ≤ (7/20 : ℝ)^2 := pow_le_pow_left₀ hp hb _
    linarith only [ht,hp2]
  rw [le_div_iff₀ hT]
  apply sub_nonneg.mp
  have h0 := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) h) (sq_nonneg (m-T/2))
  exact h0.trans_eq (by ring)

set_option maxHeartbeats 4000000 in
theorem last_price (hL : (9553 : ℝ) / 5000 ≤ L)
    (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (hT : 0 < T) (hE : 0 ≤ E) (hr : m + 3*p ≤ 7/5) (ht : T ≤ 4/5)
    (hf : 2 * L^2 / 3 + (L - (m + 3*p))^2 / 3 + m^2 + 3*p^2 + E + 3*(T - L/3)^2 ≤ 3) :
    0 < m + 3*p - T + (3*p - 4*L)*m^2 - 3*p^3 + 4*(1-p^2)*m^2/T - (m+2*p)*E := by
  have hm2 : m^2 ≤ (7/5 : ℝ)^2 :=
    pow_le_pow_left₀ hm.le (by linarith only [hr,hp]) _
  have hd : 0 ≤ 4*(4*(L + 9553/5000)/3 - 2*(m + 3*p)/3 - 2*T) - 4*m^2 := by
    linarith only [hL, hr, ht, hm2]
  have hc : 0 ≤ 29/5 - 4*m - 3*p + T := by linarith only [hr,hp,hT]
  have he : 0 ≤ 4 - m - 2*p := by linarith only [hr,hp]
  have ht' := price_tangent (m := m) hp.le (by linarith only [hr,hpm]) hT ht
  let a := m - 17/50
  let b := p - 1/5
  let c := T - 18/25
  have h0 : 0 < (179169257983 : ℝ) / 43853665625000 +
      341/3750 * (a + 2147/17050)^2 +
      5879/3000 * (b - 351/5879)^2 +
      14/5 * (c + 18/875)^2 +
      6/5 * (a + 211/60*b)^2 +
      2/5 * (a - 5*c)^2 +
      1/5 * (b + c)^2 := by positivity
  have h1 := add_pos_of_pos_of_nonneg h0
    (mul_nonneg (show 0 ≤ 3*p by positivity) (sq_nonneg a))
  have h2 := add_pos_of_pos_of_nonneg h1 (mul_nonneg hc (sq_nonneg b))
  have h3 := add_pos_of_pos_of_nonneg h2 (mul_nonneg (sub_nonneg.mpr hL) hd)
  have h4 := add_pos_of_pos_of_nonneg h3
    (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (sub_nonneg.mpr hf))
  have h5 := add_pos_of_pos_of_nonneg h4 (mul_nonneg he hE)
  have h6 := add_pos_of_pos_of_nonneg h5 (sub_nonneg.mpr ht')
  exact h6.trans_eq (by dsimp [a,b,c]; ring)

theorem prices (hL : (9553 : ℝ) / 5000 ≤ L)
    (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m) (hT : 0 < T) (hE : 0 ≤ E)
    (hf : 2 * L^2 / 3 + (L - (m + 3*p))^2 / 3 + m^2 + 3*p^2 + E + 3*(T - L/3)^2 ≤ 3) :
    0 < 20*(m + 3*p) - 16*T - 4*L*(m + 3*p)^2 ∧
    0 < m + 3*p - T + (3*p - 4*L)*m^2 - 3*p^3 + 4*(1-p^2)*m^2/T - (m+2*p)*E := by
  have ha : 0 ≤ 3 - 2 * L^2 / 3 - (L - (m + 3*p))^2 / 3 -
      (m + 3*p)^2 / 4 - 3*(T - L/3)^2 := by
    have h := add_nonneg (add_nonneg (sub_nonneg.mpr hf) hE)
      (mul_nonneg (show (0 : ℝ) ≤ 3/4 by norm_num) (sq_nonneg (m-p)))
    exact h.trans_eq (by ring)
  obtain ⟨hr,ht⟩ := price_ranges hL ha
  exact ⟨first_price hL (by positivity) hr ht ha, last_price hL hm hp hpm hT hE hr ht hf⟩

end

end QubitSettings.Seven.Census.Deletion.Ten.Four
