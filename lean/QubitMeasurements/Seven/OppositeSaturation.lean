import QubitMeasurements.Seven.OppositeNine

/-! Strict separation of the two affine supports. The second support absorbs the shift in the squared axis lengths before estimating the variance. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

theorem Candidate.length_bound (h : Candidate x) :
    Real.sqrt 3 / 3 + 3/4*(shift x + excess x) ≤ lengths x := by
  have hl := h.score
  simp [benchmark,normSum,Fin.sum_univ_succ] at hl
  have hh := h.rel.common_sq
  have ht := h.rel.trace
  unfold Tb at hh ht
  unfold shift lengths excess
  linarith only [hl,hh,ht,sq_nonneg (‖x 3‖-1/3),sq_nonneg (‖x 4‖-1/3),
    sq_nonneg (‖x 5‖-1/3),sq_nonneg (‖x 6‖-1/3)]

theorem Candidate.tangent (h : Candidate x) :
    4 + 4*(tilt-1)*(lengths x-Real.sqrt 3/3) ≤ (tiltedScore x)^2 := by
  have hs := h.score
  unfold benchmark at hs
  have hh := sq_nonneg (tiltedScore x-2)
  unfold tiltedScore tilt at hh ⊢
  linarith only [hh,hs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem Candidate.support (h : Candidate x) :
    3/4*(variance x + 2*D x - ‖common x‖^2) ≤
      tiltFactor*(lengths x - Real.sqrt 3/3) := by
  have hl := h.length_bound
  unfold excess at hl
  have hv := congrArg (fun s : ℝ => Real.sqrt 3*s) (variance_eq x)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold tiltFactor
  linarith only [hl,hv,hs,congrArg (fun s : ℝ => s*(shift x-variance x)) hs]

theorem Candidate.floor (h : Candidate x) :
    4 + 130/100*D x + 65/100*variance x - 66/100*‖common x‖^2 ≤ (tiltedScore x)^2 := by
  obtain ⟨hp,hl,hu⟩ := tilt_bounds
  have ht : 0 ≤ tilt-1 := by linarith only [hp,hl]
  have he := h.tangent
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_left h.support ht,
    mul_le_mul_of_nonneg_right hl (variance_pos x),
    mul_le_mul_of_nonneg_right hl h.rel.paid.le,
    mul_le_mul_of_nonneg_right hu (sq_nonneg ‖common x‖)]

def slopeCost : ℝ := 4*(tilt-1)-42/100*(2*Real.sqrt 3/9)

theorem slope_bounds :
    47/100*tiltFactor ≤ 3/4*slopeCost ∧ 3/4*slopeCost ≤ 49/100*tiltFactor := by
  unfold tiltFactor slopeCost tilt
  constructor <;> linarith only [root_bounds.1,sqrt_upper]

theorem Candidate.shifted (h : Candidate x) :
    4 + 93/100*D x + 42/100*(S x-1/9) - 52/100*‖common x‖^2 < (tiltedScore x)^2 := by
  obtain ⟨hl,hu⟩ := slope_bounds
  have hp := tilt_bounds.1
  have ht : 0 ≤ slopeCost := by linarith only [hp,hl]
  have hb : 47/100*(variance x + 2*D x) - 49/100*‖common x‖^2 ≤
      slopeCost*(lengths x-Real.sqrt 3/3) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left h.support ht,
      mul_le_mul_of_nonneg_right hl (variance_pos x),
      mul_le_mul_of_nonneg_right hl h.rel.paid.le,
      mul_le_mul_of_nonneg_right hu (sq_nonneg ‖common x‖)]
  have hv : S x-1/9 = variance x + 2*Real.sqrt 3/9*(lengths x-Real.sqrt 3/3) := by
    unfold variance S lengths
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold slopeCost at hb
  linarith only [h.tangent,hb,hv,h.rel.paid,variance_pos x,sq_nonneg ‖common x‖]

theorem Candidate.impossible (h : Candidate x) : False := by
  have he := h.ceiling
  unfold offsetPay at he
  rcases le_total (14/100*(S x-1/9)+16/100*‖common x‖^2-12/100*D x) 0 with hl|hl
  · rw [max_eq_left hl] at he
    linarith only [he,h.floor,h.rel.paid,variance_pos x,sq_nonneg ‖common x‖]
  · rw [max_eq_right hl] at he
    linarith only [he,h.shifted]

theorem input_score (hi : Opposite.Input x) : normSum x < benchmark :=
  lt_of_not_ge fun hs => Candidate.impossible ⟨hi,hs⟩

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
