import QubitMeasurements.Seven.RectangleCurve

/-! The sum and difference of the two transverse lengths are fixed by the positive split. These formulas also recover the last free ordinary length. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.split_sq (h : Input x w) :
    splitMass w ^ 2 * w 3 * (baseSq x+w 3) =
      alpha w * w 6 * baseSq x * widthSq x := by
  have he : widthSq x = ‖x 5‖^2 + ‖x 6‖^2 + 2*w 3 := by
    rw [widthSq,axis,norm_add_sq_real,h.gram.g56]
    ring
  have hl := h.radial_left
  have hr := h.radial_right
  rw [he]
  unfold baseSq alpha
  unfold alpha splitMass at hr
  unfold splitMass at hl ⊢
  linear_combination -(w 1+w 8)*hl - w 6*hr

theorem Input.last_sq (h : Input x w) :
    poleSq x = arm x w + reach x w + ‖x 3‖^2 + shift w + w 6 - alpha w + slope w := by
  have e := h.triad
  have hh : inner ℝ (pole x) (x 3) = w 0 + slope w + ‖x 3‖^2 + w 6 := by
    simp only [pole,inner_sub_left,inner_add_left,h.gram.g13,h.gram.g03,
      real_inner_self_eq_norm_sq,real_inner_comm (x 3) (x 4),h.gram.g34,slope]
    ring
  have ha : poleSq x = inner ℝ (pole x) (swing x + x 3 - x 4) :=
    (real_inner_self_eq_norm_sq _).symm
  rw [inner_sub_right,inner_add_right,e.py,e.pc,hh] at ha
  unfold shift
  linarith only [ha]

theorem Input.arm_lt (h : Input x w) : arm x w < poleSq x := by
  have ha : 0 < reach x w :=
    add_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) h.slope_pos) h.shift_pos
  have hh := h.last_sq
  unfold shift at hh
  linarith only [hh,ha,sq_nonneg ‖x 3‖,h.positive.1,h.mass_pos,h.positive.2.2.2.2.1,h.slope_pos]

theorem Input.radial_circle (h : Input x w) :
    poleSq x * (splitMass w^2 + widthSq x*splitMass w) =
      widthSq x * arm x w * (poleSq x-arm x w) := by
  have he := h.radial_eq
  unfold arm at he ⊢
  linear_combination -he

theorem Input.split_ratio (h : Input x w) :
    (splitMass w)^2 * (‖x 5‖^2+w 3) = alpha w*splitMass w*widthSq x ∧
    (splitMass w)^2 * (‖x 6‖^2+w 3) = w 6*splitMass w*widthSq x := by
  constructor
  · apply mul_left_cancel₀ (mul_pos h.positive.2.2.2.2.1 h.d_sq).ne'
    have he := h.split_sq
    unfold baseSq at he
    linear_combination (splitMass w)^2 * h.radial_left + splitMass w * he
  · apply mul_left_cancel₀ (mul_pos h.alpha_pos h.d_sq).ne'
    have he := h.split_sq
    unfold baseSq at he
    linear_combination (splitMass w)^2 * h.radial_right + splitMass w * he

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
