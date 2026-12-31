import QubitMeasurements.Seven.OmitTrial

/-! A closed region inside the scalar band. Bound all three Schur corrections by one rational error. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Cell (g : Gram) : Prop where
  a : 1/25 ≤ g.a
  b : 1/25 ≤ g.b
  c : 1/25 ≤ g.c
  total : g.trace ≤ 153/1000
  d : 0 ≤ g.d
  e : 0 ≤ g.e
  f : 0 ≤ g.f
  paid : g.d + g.e + g.f ≤ 3/1000

theorem Cell.turn {g : Gram} (h : Cell g) : Cell g.turn := by
  refine ⟨h.b,h.c,h.a,?_,h.e,h.f,h.d,?_⟩
  · have ht := h.total
    simp only [Gram.turn,Gram.trace] at ht ⊢
    linarith only [ht]
  · simp only [Gram.turn]
    linarith only [h.paid]

theorem Cell.product {g : Gram} (h : Cell g) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ 3/1000) (hv : y ≤ 3/1000) :
    (g.b+g.c+2*g.d)*x*y ≤ g.area*(7/10000) := by
  have ht := h.total
  unfold Gram.trace at ht
  have hw : g.b+g.c+2*g.d ≤ 119/1000 := by linarith only [ht,h.a,h.paid,h.e,h.f]
  have hz := mul_le_mul (mul_le_mul hw hu hx (by norm_num)) hv hy (by norm_num)
  have hd := pow_le_pow_left₀ h.d
    (show g.d ≤ 3/1000 by linarith only [h.paid,h.e,h.f]) 2
  have hb := mul_le_mul h.b h.c (by norm_num) (by linarith only [h.b])
  unfold Gram.area
  linarith only [hz,hd,hb]

theorem Cell.corrections {g : Gram} (h : Cell g) :
    g.area*(g.a-7/10000) ≤ g.det ∧
    g.area*(1-g.b-g.c-6/1000-7/10000) ≤ g.slack ∧
    ∀ p, g.linear p ≤ g.area*(p+7/10000) := by
  have hd : g.d ≤ 3/1000 := by linarith only [h.paid,h.e,h.f]
  have he : g.e ≤ 3/1000 := by linarith only [h.paid,h.d,h.f]
  have hf : g.f ≤ 3/1000 := by linarith only [h.paid,h.d,h.e]
  have hb : 0 ≤ g.b := by linarith only [h.b]
  have hc : 0 ≤ g.c := by linarith only [h.c]
  let r := (3:ℝ)/1000
  have hr : 0 ≤ r := by unfold r; norm_num
  have ht := h.product hr hr le_rfl le_rfl
  have ha : 0 < g.area := by
    unfold Gram.area
    linarith only [mul_le_mul h.b h.c (by norm_num) hb,pow_le_pow_left₀ h.d hd 2]
  unfold Gram.area at ht ha
  unfold r at ht
  refine ⟨?_,?_,?_⟩
  · unfold Gram.area Gram.det
    linarith only [ht,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.e he 2) hb,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.f hf 2) hc,
      mul_le_mul_of_nonneg_left (mul_le_mul he hf h.f hr) h.d]
  · unfold Gram.slack Gram.area
    have hh := h.product h.d h.d hd hd
    unfold Gram.area at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hd ha.le]
  · intro p
    unfold Gram.linear Gram.area
    linarith only [ht,mul_le_mul_of_nonneg_left (mul_le_mul hd hf h.f hr) hc,
      mul_le_mul_of_nonneg_left (mul_le_mul hd he h.e hr) hb,
      mul_le_mul_of_nonneg_left (mul_le_mul hd he h.e hr) h.d,
      mul_le_mul_of_nonneg_left (mul_le_mul hd hf h.f hr) h.d]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
