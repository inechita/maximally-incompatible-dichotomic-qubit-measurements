import QubitMeasurements.Seven.RectangleStrict

/-! Two paths in the restricted cube share the same residual. The scalar bound also holds when one or both prices vanish. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def series (a b : ℝ) := a*b/(a+b)

theorem series_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ series a b :=
  div_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)

theorem series_positive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < series a b :=
  div_pos (mul_pos ha hb) (add_pos ha hb)

theorem series_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (X Y : V3) :
    series a b * ‖X+Y‖^2 ≤ a*‖X‖^2 + b*‖Y‖^2 := by
  rcases (add_nonneg ha hb).eq_or_lt with he|he
  · unfold series
    rw [← he,div_zero,zero_mul]
    positivity
  apply le_of_mul_le_mul_left _ he
  rw [← mul_assoc,series,mul_div_cancel₀ _ he.ne']
  have ht := sq_nonneg ‖a • X - b • Y‖
  rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at ht
  rw [norm_add_sq_real]
  linarith only [ht]

def pathCharge (w : Fin 10 → ℝ) :=
  series (w 0) (series (w 3) (w 5+w 7) + series (w 6) (w 8+w 1))

theorem two_paths {w : Fin 10 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (U T Q P V : V3) (he : T+Q = P+V) (hu : ‖U+(T+Q)‖^2 = 1) :
    pathCharge w ≤ w 0*‖U‖^2 + w 3*‖T‖^2 + (w 5+w 7)*‖Q‖^2 +
      w 6*‖P‖^2 + (w 8+w 1)*‖V‖^2 := by
  have hq := add_nonneg (hw 5) (hw 7)
  have hv := add_nonneg (hw 8) (hw 1)
  have h1 := series_bound (hw 3) hq T Q
  have h2 := series_bound (hw 6) hv P V
  rw [← he] at h2
  have h0 := series_bound (hw 0)
    (add_nonneg (series_nonneg (hw 3) hq) (series_nonneg (hw 6) hv)) U (T+Q)
  rw [hu] at h0
  unfold pathCharge
  linarith only [h0,h1,h2]

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.path_pos (h : Input x w) : 0 < pathCharge w := by
  obtain ⟨hu,ht,_,hq,_,hr⟩ := h.positive
  exact series_positive hu (add_pos_of_pos_of_nonneg (series_positive ht (add_pos hq hr))
    (series_nonneg (h.pos 6) (add_nonneg (h.pos 8) (h.pos 1))))

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
