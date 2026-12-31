import QubitMeasurements.Seven.OmitNine

/-! The benchmark gives a lower support for the weighted score. Combined with the nine errors it excludes a competitive tuple on the entire envelope. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def tiltFactor : ℝ := 1 - Real.sqrt 3 / 6

theorem tilt_bounds : 0 < tiltFactor ∧
    65/100*tiltFactor ≤ 3*(tilt-1) ∧ 3*(tilt-1) ≤ 66/100*tiltFactor := by
  unfold tiltFactor tilt
  constructor
  · linarith only [sqrt_upper]
  constructor <;> linarith only [root_bounds.1,sqrt_upper]

variable {x : Fin 7 → V3}

theorem Competitive.support (h : Competitive x) :
    3/4*(variance x + 2*D x - ‖common x‖^2) ≤
      tiltFactor*(lengths x - Real.sqrt 3/3) := by
  have hl := lengths_lower h.input h.score
  unfold excess at hl
  have hv := congrArg (fun s : ℝ => Real.sqrt 3*s) (variance_eq x)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold tiltFactor
  linarith only [hl,hv,hs,congrArg (fun s : ℝ => s*(shift x-variance x)) hs]

theorem Competitive.floor (h : Competitive x) :
    4 + 130/100*D x + 65/100*variance x - 66/100*‖common x‖^2 ≤ (tiltedScore x)^2 := by
  obtain ⟨hp,hl,hu⟩ := tilt_bounds
  have ht : 0 ≤ tilt-1 := by linarith only [hp,hl]
  have he : 4 + 4*(tilt-1)*(lengths x-Real.sqrt 3/3) ≤ (tiltedScore x)^2 := by
    have hs := h.score
    unfold benchmark at hs
    have hh := sq_nonneg (tiltedScore x-2)
    unfold tiltedScore tilt at hh ⊢
    linarith only [hh,hs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_left h.support ht,
    mul_le_mul_of_nonneg_right hl (variance_pos x),
    mul_le_mul_of_nonneg_right hl (paid_pos h.input).le,
    mul_le_mul_of_nonneg_right hu (sq_nonneg ‖common x‖)]

theorem Competitive.impossible (h : Competitive x) : False := by
  have he := h.ceiling
  unfold allowance at he
  linarith only [he,h.floor,paid_pos h.input,variance_pos x,sq_nonneg ‖common x‖]

theorem input_score (hi : Omissions.Input x) : normSum x < benchmark :=
  lt_of_not_ge fun hs => Competitive.impossible ⟨hi,hs⟩

end

end QubitSettings.Seven.Census.Thirteen.Omissions
