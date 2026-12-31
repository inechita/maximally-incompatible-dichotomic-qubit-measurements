import QubitMeasurements.Seven.DoubleGram

/-! Exact split identities. The last two marked contacts remove the transverse variable. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {y c D X N V R E : V3}

theorem Scene.base (h : Scene y c D X N V R E) (ha : 0 < ‖y‖) :
    (‖c‖^2 + ‖D‖^2) * inner ℝ X D ^ 2 = (‖X‖ * ‖N‖ * ‖D‖)^2 := by
  obtain ⟨hy,_,_,hc,hn,_⟩ := h.pivot
  have ht := h.first.gram X
  rw [hy,hc,real_inner_comm X D] at ht
  apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
  linear_combination -ht + (‖y‖^2 * ‖X‖^2 * ‖D‖^2) * hn

theorem Scene.middle (h : Scene y c D X N V R E) (ha : 0 < ‖y‖) (hd : 0 < ‖D‖)
    {t g : ℝ} (ht : ‖y‖ * t = inner ℝ y R)
    (hg : (g^2 - ‖N‖^2) * (g^2 - ‖R‖^2) = ‖N‖^2 * ‖R‖^2 - inner ℝ N R ^ 2) :
    (g^2 - ‖N‖^2 + ‖y‖ * t)^2 = (‖y‖^2 + ‖N‖^2) * t^2 := by
  have hv : 0 < ‖V‖^2 := (sq_pos_of_pos hd).trans_le h.pivot.2.2.2.2.2
  have he := h.second.gram R
  rw [← ht,real_inner_comm R V,h.extra.1] at he
  have hm : ‖N‖^2 * ‖R‖^2 - inner ℝ N R ^ 2 = ‖N‖^2 * t^2 := by
    apply mul_left_cancel₀ (mul_pos (sq_pos_of_pos ha) hv).ne'
    linarith only [he]
  have hr := h.extra.2.1
  rw [← ht] at hr
  rw [hm,show ‖R‖^2 = ‖N‖^2 - 2 * ‖y‖ * t by linarith] at hg
  linarith only [hg]

theorem Scene.cost (h : Scene y c D X N V R E) :
    ‖E‖^2 + 2 * (|inner ℝ y E| + |inner ℝ c E|) ≤ ‖D‖^2 := by
  have h1 := h.cap 1 1
  have h2 := h.cap 1 (-1)
  have h3 := h.cap (-1) 1
  have h4 := h.cap (-1) (-1)
  simp only [Units.smul_def, Units.val_neg, Units.val_one, one_smul, neg_smul,
    norm_add_sq_real, inner_add_left, inner_neg_left, inner_neg_right,
    norm_neg,h.first.yc] at h1 h2 h3 h4
  have he := h.first.rad
  rw [abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

theorem Scene.share (h : Scene y c D X N V R E) (ha : 0 < ‖y‖)
    {p t : ℝ} (hp : ‖y‖ * p = |inner ℝ y E|) (ht : ‖y‖ * t = inner ℝ y R)
    (hp0 : 0 ≤ p) (ht0 : 0 ≤ t) : (‖y‖ + t + p)^2 + ‖X‖^2 ≤ 1 := by
  have aux (s : ℤˣ) : ‖y + R + s • E‖^2 + ‖X‖^2 ≤ 1 := by
    have h1 := h.join 1 s
    have h2 := h.join (-1) s
    simp only [Units.smul_def, Units.val_neg, Units.val_one, one_smul, neg_smul] at h1 h2 ⊢
    rw [add_right_comm (y + R),norm_add_sq_real] at h1
    rw [add_right_comm (y + R),norm_add_sq_real,norm_neg,inner_neg_right] at h2
    linarith
  obtain ⟨s,hs⟩ : ∃ s : ℤˣ, inner ℝ y (s • E) = |inner ℝ y E| := by
    rcases le_total 0 (inner ℝ y E) with hh|hh
    · exact ⟨1,by simp [abs_of_nonneg hh]⟩
    · exact ⟨-1,by simp [Units.smul_def,inner_neg_right,abs_of_nonpos hh]⟩
  have hl : ‖y‖ + t + p ≤ ‖y + R + s • E‖ := by
    apply le_of_mul_le_mul_left _ ha
    have he := real_inner_le_norm y (y + R + s • E)
    rw [inner_add_right,inner_add_right,hs,real_inner_self_eq_norm_sq] at he
    linarith
  exact (add_le_add_left (pow_le_pow_left₀ (by positivity) hl 2) _).trans (aux s)

end

end QubitSettings.Seven.Census.Thirteen.Doubled
