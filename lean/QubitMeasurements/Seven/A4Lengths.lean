import QubitMeasurements.Seven.A4Stationarity

/-!
# Length and price consequences of exceptional-pair stationarity

The two coefficients multiply the exceptional resultants themselves.
Their sum and difference determine the two components of the projected
gradient. A coefficient of zero is allowed.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

variable {x u : Fin 7 → V3} {k p : ℝ}

theorem Stationary.total_pos (h : Stationary x u k p) : 0 < total x p :=
  add_pos (add_pos h.a_pos h.b_pos) (mul_pos h.d_pos h.p_pos)

theorem Stationary.prices (h : Stationary x u k p) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      u 0 + u 1 = α • (center x + x 3) + β • (center x - x 3) ∧
      α + β = total x p / (1 - ‖x 3‖ ^ 2) ∧ α - β = p / ‖x 3‖ := by
  let a := total x p / (1 - ‖x 3‖ ^ 2)
  let b := p / ‖x 3‖
  have hb : 0 < b := div_pos h.p_pos h.d_pos
  have he : b ≤ a := (div_le_div_iff₀ h.d_pos h.r_pos).mpr (by
    rw [mul_comm (total x p)]; exact h.bound)
  refine ⟨(a + b) / 2, (a - b) / 2, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [h.balance, smul_add, smul_sub, sub_eq_add_neg]
    change a • center x + b • x 3 = _
    module
  · change _ = a
    ring
  · change _ = b
    ring

theorem Stationary.components (h : Stationary x u k p) :
    (‖x 0‖ - (‖x 1‖ + ‖x 3‖ * p)) * total x p = (1 - ‖x 3‖ ^ 2) * p ^ 2 ∧
    ‖u 0 + u 1‖ ^ 2 / 4 = ‖x 0‖ * total x p / (2 * (1 - ‖x 3‖ ^ 2)) := by
  have eq : inner ℝ (u 0) (u 0 + u 1) = inner ℝ (u 1) (u 0 + u 1) := by
    simp only [inner_add_right, real_inner_self_eq_norm_sq, h.unit.unit, real_inner_comm (u 1) (u 0)]
    ring
  have ha : inner ℝ (u 0) (u 0 + u 1) = total x p / (1 - ‖x 3‖ ^ 2) * ‖x 0‖ := by
    rw [h.balance, inner_add_right, real_inner_smul_right, real_inner_smul_right, h.ua, h.va,
      mul_zero, add_zero]
  have hb : inner ℝ (u 1) (u 0 + u 1) =
      total x p / (1 - ‖x 3‖ ^ 2) * (‖x 1‖ + ‖x 3‖ * p) + p ^ 2 := by
    rw [h.balance, inner_add_right, real_inner_smul_right, real_inner_smul_right, h.ub, h.vb,
      ← mul_assoc (p / ‖x 3‖), div_mul_cancel₀ _ h.d_pos.ne', sq p]
  have hr := h.r_pos
  constructor
  · rw [ha, hb] at eq
    field_simp at eq
    linarith only [eq]
  · rw [← real_inner_self_eq_norm_sq, inner_add_left, ← eq, ha]
    field_simp
    ring

theorem Stationary.lengths (h : Stationary x u k p) :
    ‖x 0‖ ^ 2 = (‖x 1‖ + ‖x 3‖ * p) ^ 2 + (1 - ‖x 3‖ ^ 2) * p ^ 2 ∧
    ‖x 0‖ - ‖x 1‖ = p * (‖x 3‖ * (‖x 0‖ + ‖x 1‖) + p) / total x p ∧
    p ≤ ‖x 0‖ := by
  have e := h.components.1
  unfold total at e
  refine ⟨by linarith only [e], ?_, ?_⟩
  · rw [eq_div_iff h.total_pos.ne']
    unfold total
    linarith only [e]
  · have hq := mul_pos h.b_pos (mul_pos h.d_pos h.p_pos)
    nlinarith only [e, hq, h.a_pos, h.p_pos, sq_nonneg ‖x 1‖]

theorem Stationary.contrast (h : Stationary x u k p) :
    ‖x 0 - x 1‖ ^ 2 = (‖x 0‖ + ‖x 1‖) ^ 2 -
      4 * ‖x 0‖ * ‖x 1‖ * (‖x 0‖ * total x p / (2 * (1 - ‖x 3‖ ^ 2))) := by
  have e := congrArg₂ (inner ℝ) (h.unit.along 0) (h.unit.along 1)
  rw [real_inner_smul_left, real_inner_smul_right] at e
  rw [← h.components.2, norm_sub_sq_real, norm_add_sq_real, h.unit.unit, h.unit.unit, e]
  ring

end

end QubitSettings.Seven.Census.Thirteen.A4
