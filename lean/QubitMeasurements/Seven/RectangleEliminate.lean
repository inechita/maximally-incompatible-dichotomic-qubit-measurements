import QubitMeasurements.Seven.RectangleTransverse

/-! Eliminate the squared length of D₁ using both singleton projections. No individual summand of the radial split is assumed positive. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def alpha (w : Fin 10 → ℝ) := w 1+w 8
def slope (w : Fin 10 → ℝ) := w 5+w 7
def mixed (w : Fin 10 → ℝ) := alpha w*w 4+w 6*(w 8-w 2)

theorem Input.d_sq (h : Input x w) : 0 < ‖x 2‖^2 := by
  have hd : x 2 ≠ 0 := by
    intro he
    have hq := h.gram.g26
    rw [he,inner_zero_left] at hq
    exact h.positive.2.1.ne hq
  exact pow_pos (norm_pos_iff.mpr hd) 2

theorem Input.slope_pos (h : Input x w) : 0 < slope w :=
  add_pos h.positive.2.2.2.1 h.positive.2.2.2.2.2

theorem Input.eliminate (h : Input x w) :
    slope w * mixed w = w 6*w 5*(alpha w+w 0) := by
  obtain ⟨hp,hq⟩ := h.singleton
  apply mul_left_cancel₀ h.d_sq.ne'
  unfold slope mixed alpha
  unfold splitMass at hp hq
  linear_combination w 5 * hp - (w 5 + w 7) * hq

theorem Input.radial_left (h : Input x w) :
    w 6 * ‖x 2‖^2 * (‖x 5‖^2+w 3) =
      splitMass w * w 3 * (‖x 2‖^2+w 3) := by
  have g := h.gram
  have hv := congrArg (fun v => inner ℝ v (x 5)) h.transverse
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,g.g25,
    real_inner_comm (x 5) (x 6),g.g56] at hv
  unfold splitMass at hv ⊢
  linear_combination hv

theorem Input.radial_right (h : Input x w) :
    alpha w * ‖x 2‖^2 * (‖x 6‖^2+w 3) =
      splitMass w * w 3 * (‖x 2‖^2+w 3) := by
  have g := h.gram
  have hv := congrArg (fun v => inner ℝ v (x 6)) h.transverse
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,g.g26,g.g56] at hv
  unfold alpha
  linear_combination -hv

theorem Input.alpha_pos (h : Input x w) : 0 < alpha w := by
  have h3 := h.positive.2.1
  have ht : 0 < splitMass w :=
    add_pos_of_nonneg_of_pos (add_nonneg (h.pos 1) (h.pos 8)) h.positive.2.2.2.2.1
  have hh := mul_pos (mul_pos ht h3) (add_pos h.d_sq h3)
  rw [← h.radial_right] at hh
  exact pos_of_mul_pos_left (pos_of_mul_pos_left hh
    (add_nonneg (sq_nonneg _) h3.le)) h.d_sq.le

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
