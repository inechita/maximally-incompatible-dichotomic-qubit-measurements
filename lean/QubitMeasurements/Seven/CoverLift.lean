import QubitMeasurements.Seven.CoverPlane

/-! Interpolate a strict certificate through all three coordinates, including zero-width intervals. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

theorem mix_strict {t x y u v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (h : x < u) (g : y < v) :
    mix t x y < mix t u v := by
  unfold mix
  rcases ht.eq_or_lt with e|e
  · rw [← e]; simpa using h
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr ht'))
      (mul_lt_mul_of_pos_left g e)

theorem interval_mix {x y z : ℝ} (h : x ≤ z) (g : z ≤ y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ mix t x y = z := by
  rcases (h.trans g).eq_or_lt with e|e
  · subst y
    exact ⟨0,le_rfl,zero_le_one,(mix_same _ _).trans (le_antisymm h g)⟩
  · have hp := sub_pos.mpr e
    refine ⟨(z-x)/(y-x),div_nonneg (sub_nonneg.mpr h) hp.le,
      (div_le_one hp).mpr (by linarith),?_⟩
    unfold mix
    field_simp
    ring

variable {w : Weights} {r s p q a d n A D N : ℝ}

set_option maxHeartbeats 800000 in
theorem Below.segment {t : ℝ} (h : Below w r s p q a d n) (g : Below w r s p q A D N)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hd' : d ≤ 1) (he : 0 ≤ D) (he' : D ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Below w r s p q (mix t a A) (mix t d D) (mix t n N) := by
  have h1 := mul_le_mul_of_nonneg_left (edge_mix ht ht' (co_mix ht ht' hd hd' he he') a A)
    (show 0 ≤ r * w.f by positivity)
  have h2 := mul_le_mul_of_nonneg_left (edge_mix ht ht' (le_refl (mix t a A)) n N)
    (show 0 ≤ r * w.g by positivity)
  have h3 := mul_le_mul_of_nonneg_left (high_mix ht ht' hd hd' he he' a A)
    (show 0 ≤ r * w.h by positivity)
  unfold Below at h g ⊢
  have h4 := mix_strict ht ht' h g
  unfold mix at h1 h2 h3 h4 ⊢
  linarith only [h1,h2,h3,h4]

theorem box_lift {x y z : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hD : D ≤ 1)
    (ha : a ≤ x) (hA : x ≤ A) (hy : d ≤ y) (hy' : y ≤ D) (hn : n ≤ z) (hN : z ≤ N)
    (hc : ∀ i j k, (i = a ∨ i = A) → (j = d ∨ j = D) → (k = n ∨ k = N) →
      Below w r s p q i j k) : Below w r s p q x y z := by
  obtain ⟨t,ht,ht',et⟩ := interval_mix ha hA
  obtain ⟨u,hu,hu',eu⟩ := interval_mix hy hy'
  obtain ⟨v,hv,hv',ev⟩ := interval_mix hn hN
  have hd' := (hy.trans hy').trans hD
  have hD' := hd.trans (hy.trans hy')
  have h1 (i j : ℝ) (hi : i = a ∨ i = A) (hj : j = d ∨ j = D) :
      Below w r s p q i j z := by
    have hj' : 0 ≤ j ∧ j ≤ 1 := by rcases hj with rfl|rfl <;> constructor <;> assumption
    simpa only [mix_same,ev] using (hc i j n hi hj (.inl rfl)).segment
      (hc i j N hi hj (.inr rfl)) hr hj'.1 hj'.2 hj'.1 hj'.2 hv hv'
  have h2 (i : ℝ) (hi : i = a ∨ i = A) : Below w r s p q i y z := by
    simpa only [mix_same,eu] using (h1 i d hi (.inl rfl)).segment (h1 i D hi (.inr rfl))
      hr hd hd' hD' hD hu hu'
  simpa only [mix_same,et] using (h2 a (.inl rfl)).segment (h2 A (.inr rfl))
    hr (hd.trans hy) (hy'.trans hD) (hd.trans hy) (hy'.trans hD) ht ht'

end

end QubitSettings.Seven.Census.Thirteen.Doubled
