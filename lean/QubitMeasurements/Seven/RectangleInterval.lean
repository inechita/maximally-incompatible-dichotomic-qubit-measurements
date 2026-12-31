import QubitMeasurements.Seven.RectangleEliminate

/-! The projected singleton equations force a strict interval for the mixed coefficient at a maximizer. Its two endpoints come from different positive slacks. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.signed_interval (h : Input x w) (ho : normSum x = R 7) :
    w 6*(alpha w+w 0) < 2*mixed w ∧ mixed w < w 6*(alpha w+w 0) := by
  have hh := h.hinge ho
  obtain ⟨hk,_,_,_,h6,h7⟩ := h.positive
  have hp := mul_pos h6 (add_pos h.alpha_pos hk)
  have he := h.eliminate
  constructor
  · apply lt_of_mul_lt_mul_left _ h.slope_pos.le
    unfold slope at he ⊢
    linarith only [he,mul_pos hp (sub_pos.mpr hh.marked)]
  · apply lt_of_mul_lt_mul_left _ h.slope_pos.le
    unfold slope at he ⊢
    linarith only [he,mul_pos hp h7]

theorem Input.column_products (h : Input x w) :
    alpha w * slope w * ‖x 6‖^2 = w 6*w 3*(slope w+alpha w+w 0) ∧
    w 6 * slope w * ‖x 5‖^2 = w 3*(alpha w*slope w+w 6*(alpha w+w 0)) := by
  have he := h.singleton.1
  have hr := h.radial_right
  have hl := h.radial_left
  unfold alpha slope
  unfold alpha splitMass at hr
  unfold splitMass at he hl
  constructor
  · apply mul_left_cancel₀ h.d_sq.ne'
    linear_combination (w 5+w 7) * hr + w 3 * he
  · apply mul_left_cancel₀ h.d_sq.ne'
    linear_combination (w 5+w 7) * hl + w 3 * he

theorem Input.second_tag (h : Input x w) {l m : ℝ} (b : Balance x l m) :
    (‖x 0‖+‖x 1‖-2*l)*w 4 =
      l*‖x 6‖^2 + (l+m)*(w 3+w 6) := by
  have hv := congrArg (fun v => inner ℝ v (x 6)) b.equation
  have g := h.gram
  simp only [N,D,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    g.g06,g.g16,g.g26,g.g36,g.g46,g.g56] at hv
  linarith only [hv]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
