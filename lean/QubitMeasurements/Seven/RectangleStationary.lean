import QubitMeasurements.Seven.RectangleProjection

/-! Scale the two-normal stationarity equation by the product of the two positive lengths. This gives a relation among actual columns without normalizing any other coordinates. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open A4

structure Balance (x : Fin 7 → V3) (l m : ℝ) : Prop where
  positive : 0 < m
  order : m ≤ l
  equation : ‖x 1‖ • x 0 + ‖x 0‖ • x 1 = l • N x + m • D x

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.balance (h : Input x w) (ho : normSum x = R 7) :
    ∃ l m, Balance x l m := by
  obtain ⟨u,hu⟩ := directions_exist x
  have g := h.project
  obtain ⟨ha,hb,hn,hd⟩ := h.nondegenerate
  have ht : InwardTest (‖x 1‖ • x 0 + ‖x 0‖ • x 1) (N x) (D x) := by
    intro v hp hm
    have hh := move_test hu h.cap h.pattern ho hp hm
    have he : ‖x 1‖ • x 0 + ‖x 0‖ • x 1 = (‖x 0‖ * ‖x 1‖) • (u 0+u 1) := by
      rw [smul_add,mul_smul,mul_smul,← hu.along 1,smul_comm,← hu.along 0]
    rw [he,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hb).le hh
  let p := ‖x 0‖ * w 0 / ‖D x‖
  have hp : 0 < p := div_pos (mul_pos ha h.positive.1) hd
  have hs : inner ℝ (‖x 1‖ • x 0 + ‖x 0‖ • x 1) (D x) = ‖D x‖*p := by
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,g.ad,g.bd,mul_zero,zero_add]
    exact (mul_div_cancel₀ _ hd.ne').symm
  obtain ⟨he,hl⟩ := two_normals ht g.orth rfl hn hd rfl hs
  refine ⟨inner ℝ (‖x 1‖ • x 0 + ‖x 0‖ • x 1) (N x) / ‖N x‖^2, p / ‖D x‖,
    div_pos hp hd, (div_le_div_iff₀ hd hn).mpr ?_, he⟩
  rw [mul_comm _ ‖D x‖]
  exact hl

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
