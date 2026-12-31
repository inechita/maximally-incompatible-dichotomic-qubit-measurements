import QubitMeasurements.Seven.RectangleAccount

/-! Three tilted axes give the lower support. The fourth added triangle contributes twice to the shift in the length sum. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Omissions

structure Candidate (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  rel : Chart x w
  score : benchmark ≤ normSum x
  nonneg : ∀ i, 0 ≤ w i
  paid : 0 < w 7

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Candidate.extra_pos (h : Candidate x w) : 0 < extra w :=
  add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (h.nonneg 1) h.paid) (h.nonneg 9)

theorem Candidate.due (h : Candidate x w) : 0 < extra w+2*w 2 :=
  add_pos_of_pos_of_nonneg h.extra_pos (mul_nonneg (by norm_num) (h.nonneg 2))

theorem Candidate.length_bound (h : Candidate x w) :
    Real.sqrt 3 / 3 + 3/4*(shift x + (2*(extra w+2*w 2)-‖common x‖^2)) ≤ lengths x := by
  have hl := h.score
  simp [benchmark,normSum,Fin.sum_univ_succ] at hl
  have hh := h.rel.common_sq
  have ht := h.rel.trace
  unfold Tb at hh ht
  unfold total at ht
  unfold shift lengths
  linarith only [hl,hh,ht,sq_nonneg (‖x 3‖-1/3),sq_nonneg (‖x 4‖-1/3),
    sq_nonneg (‖x 5‖-1/3),sq_nonneg (‖x 6‖-1/3)]

theorem Candidate.tangent (h : Candidate x w) :
    4 + 4*(tilt-1)*(lengths x-Real.sqrt 3/3) ≤ (tiltedScore x)^2 := by
  have hs := h.score
  unfold benchmark at hs
  have hh := sq_nonneg (tiltedScore x-2)
  unfold tiltedScore tilt at hh ⊢
  linarith only [hh,hs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem Candidate.support (h : Candidate x w) :
    3/4*(variance x + 2*(extra w+2*w 2) - ‖common x‖^2) ≤
      tiltFactor*(lengths x - Real.sqrt 3/3) := by
  have hl := h.length_bound
  have hv := congrArg (fun s : ℝ => Real.sqrt 3*s) (variance_eq x)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold tiltFactor
  linarith only [hl,hv,hs,congrArg (fun s : ℝ => s*(shift x-variance x)) hs]

theorem Candidate.floor (h : Candidate x w) :
    4 + 130/100*(extra w+2*w 2) + 65/100*variance x - 66/100*‖common x‖^2 ≤ (tiltedScore x)^2 := by
  obtain ⟨hp,hl,hu⟩ := tilt_bounds
  have ht : 0 ≤ tilt-1 := by linarith only [hp,hl]
  have he := h.tangent
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_left h.support ht,
    mul_le_mul_of_nonneg_right hl (variance_pos x),
    mul_le_mul_of_nonneg_right hl h.due.le,
    mul_le_mul_of_nonneg_right hu (sq_nonneg ‖common x‖)]


theorem Candidate.limit (h : Candidate x w) :
    ∃ y, Scaled y ∧ 3*(six w y + four w y) + 65/100*variance x +
      34/100*‖common x‖^2 ≤ 17/10*extra w + 14/10*w 2 := by
  obtain ⟨y,hy,he⟩ := h.rel.upper
  exact ⟨y,hy,by linarith only [h.floor,he]⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
