import QubitMeasurements.Seven.OmitVectorBudget

/-! Control the common vector by the signed contrasts. Negative off-diagonal inner products lower its squared norm. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {A B C U V W H : V3} {d e f u v w : ℝ}

theorem Block.common_sq (h : Block A B C U V W d e f 47)
    (ht : H = combination (axis A) (axis B) (axis C) u v w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ‖H‖^2 ≤ u^2+v^2+w^2 := by
  have he : ‖H‖^2 = u*inner ℝ (axis A) H + v*inner ℝ (axis B) H + w*inner ℝ (axis C) H := by
    rw [← real_inner_smul_left,← real_inner_smul_left,← real_inner_smul_left,
      ← inner_add_left,← inner_add_left,← combination,← ht,real_inner_self_eq_norm_sq]
  rw [h.expand ht,h.turn.expand (rotate ht),h.turn.turn.expand (rotate (rotate ht))] at he
  linarith only [he,mul_nonneg h.rates.1 (mul_nonneg hv hw),
    mul_nonneg h.turn.rates.1 (mul_nonneg hw hu),mul_nonneg h.turn.turn.rates.1 (mul_nonneg hu hv)]

theorem Block.offset (h : Block A B C U V W d e f 47)
    (hx : ‖A‖ ≤ 31/100) (hy : ‖B‖ ≤ 31/100) (hz : ‖C‖ ≤ 31/100)
    (hh : inner ℝ (A+U) H = inner ℝ (B+V) (C+W))
    (ht : H = combination (axis A) (axis B) (axis C) u v w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    837/1000*u^2 ≤ 105/100*(contrast U H e f)^2+21*(e+f)^2 ∧
    gain ‖A‖ (rho B C) (rho C A) (rho A B) ≤ 1275/1000*(contrast U H e f)^2-1/2*u^2 := by
  obtain ⟨hp,hm⟩ := h.mark hx hy hz hh ht hu hv hw
  constructor
  · unfold contrast
    linarith only [pow_le_pow_left₀ (show 0 ≤ 915/1000*u by positivity) hp 2,sq_nonneg u,
      sq_nonneg (inner ℝ U H-21*(e+f))]
  · have he : e+f ≤ 31/100*(‖A‖*(rho C A+rho A B)) := by
      linarith only [h.turn.identity,h.turn.turn.identity,
        mul_le_mul_of_nonneg_right hy (mul_nonneg (norm_nonneg A) h.turn.turn.rates.1),
        mul_le_mul_of_nonneg_right hz (mul_nonneg (norm_nonneg A) h.turn.rates.1)]
    unfold contrast at hm
    have hg := contrast_gain hx h.rates.1
      (mul_nonneg (norm_nonneg A) (add_nonneg h.turn.rates.1 h.turn.turn.rates.1))
      (add_nonneg h.second.paid.le h.third.paid.le) he hu hp (by linarith only [hm])
    unfold contrast gain
    linarith only [hg]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
