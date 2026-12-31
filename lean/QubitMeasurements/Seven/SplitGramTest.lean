import QubitMeasurements.Seven.SplitGramLast

/-! A3 (13,316), K17738282963991. Strictly suboptimal in both upstream normalizations. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem branch_split {J Y U W : ℝ} (hy : 0 < Y) (hw : 0 < W)
    (h : Y*U ≤ (J-Y)*W) : 20*U ≤ 9*W ∨ 29*Y ≤ 20*J := by
  by_cases he : 20*U ≤ 9*W
  · exact Or.inl he
  right
  apply le_of_mul_le_mul_right _ hw
  linarith only [h,mul_lt_mul_of_pos_left (lt_of_not_ge he) hy]

theorem length_split {c f K : ℝ} (hc : 0 ≤ c) (hf : 77/1000 < f) (hu : c < 47/100)
    (h : c*f ≤ f^2 + 2*K) :
    25*c^2 ≤ 49*f^2 ∨ 25*c^2 ≤ 13*f^2 + 180*K ∨ 25*c^2 + 131*f^2 ≤ 420*K := by
  rcases le_total (5*c) (7*f) with h₁ | h₁
  · left
    linarith only [pow_le_pow_left₀ (mul_nonneg (by norm_num) hc) h₁ 2]
  right
  rcases le_total (5*c) (11*f) with h₂ | h₂
  · left
    linarith only [h,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  right
  have h₃ : 5*c ≤ 31*f := by linarith only [hf,hu]
  linarith only [h,mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)]

theorem Expansion.covered (h : Expansion x w) (hr : Residual x w) (hs : Spread x) :
    Cap x w := by
  have ha := pow_le_pow_left₀ (norm_nonneg _) hr.screen.first 2
  rcases branch_split h.right_pos (add_pos h.west_pos h.loss_pos) hr.firstWeight with hb | hb
  · exact h.cap0 ha hb
  have hw := hr.screen.westCost
  rw [h.entries.g35] at hw
  rcases length_split (norm_nonneg _) (hs 5).1 (hs 2).2 (K := loss w) hw with hl | hl | hl
  · exact h.cap1 ha hb hl
  · exact h.cap2 ha hb hl
  · exact h.cap3 ha hb hl

theorem Expansion.residual_strict (h : Expansion x w) (hr : Residual x w) :
    normSum x < R 7 := by
  by_cases hs : Spread x
  · exact h.trace_strict (h.covered hr hs)
  exact (h.strict_of_spread hs).2

theorem Expansion.exclude (h : Expansion x w) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.toInput.cap,rfl⟩) fun ho => ?_
  exact (h.residual_strict (h.residual ho)).ne ho

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem exclude316 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 17738282963991))) :
    normSum x < R 7 := by
  obtain ⟨w,h⟩ := expand316 σ d hc he
  rw [← (identify316 σ d hc he).1]
  exact h.exclude

theorem exclude316_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 17738282963991))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (exclude316 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
