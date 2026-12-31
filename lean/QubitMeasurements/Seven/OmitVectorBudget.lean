import QubitMeasurements.Seven.OmitAllocation

/-! The strict scalar estimate applies to the actual three faces, with their exact signed deficits. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {A B C U V W : V3} {d e f : ℝ} {x : Fin 7 → V3}

theorem Block.rho_pos (h : Block A B C U V W d e f 47) : 0 < rho B C := by
  by_contra! hn
  have hp := h.first.paid
  rw [h.identity] at hp
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)

theorem Zone.limits (h : Zone x) : Limits ‖x 0‖ ‖x 1‖ ‖x 2‖ :=
  ⟨h.block.x,h.block.y,h.block.z,h.block.xy,h.block.yz,h.block.zx,h.block.trace,
    h.window.first,h.window.second,h.window.third⟩

def penalty (x : Fin 7 → V3) :=
  credit ‖x 0‖ ‖x 1‖ ‖x 2‖ (rho (x 1) (x 2)) (rho (x 2) (x 0)) (rho (x 0) (x 1))

theorem Zone.total_paid (h : Zone x) :
    D x = paid ‖x 0‖ ‖x 1‖ ‖x 2‖ (rho (x 1) (x 2)) (rho (x 2) (x 0)) (rho (x 0) (x 1)) := by
  unfold D paid
  linarith only [h.block.identity,h.block.turn.identity,h.block.turn.turn.identity]

theorem Zone.total_upper (h : Zone x) :
    totalCharge x ≤
      linear ‖x 0‖ ‖x 1‖ ‖x 2‖ (rho (x 1) (x 2)) (rho (x 2) (x 0)) (rho (x 0) (x 1)) +
      uniformCost ‖x 0‖ ‖x 1‖ ‖x 2‖ (rho (x 1) (x 2)) (rho (x 2) (x 0)) (rho (x 0) (x 1)) := by
  unfold totalCharge charge linear uniformCost
  rw [h.block.identity,h.block.turn.identity,h.block.turn.turn.identity]
  linarith only [mul_le_mul_of_nonneg_left h.block.invoice (norm_nonneg (x 0)),
    mul_le_mul_of_nonneg_left h.block.turn.invoice (norm_nonneg (x 1)),
    mul_le_mul_of_nonneg_left h.block.turn.turn.invoice (norm_nonneg (x 2))]

theorem Zone.strict (h : Zone x) :
    totalCharge x < 84/100*D x + 13/100*variance x + penalty x := by
  rw [h.total_paid]
  exact lt_of_le_of_lt h.total_upper (h.limits.strict h.block.rho_pos h.block.turn.rho_pos
    h.block.turn.turn.rho_pos (h.total_paid ▸ h.small))

theorem Zone.coarse (h : Zone x) :
    totalCharge x ≤ 20/9*(31/100)*D x + 890*(D x)^2 := by
  rw [h.total_paid]
  exact h.total_upper.trans (add_le_add
    (h.limits.linear_cap h.block.rho_pos h.block.turn.rho_pos h.block.turn.turn.rho_pos)
    (h.limits.coarse h.block.rates.1 h.block.turn.rates.1 h.block.turn.turn.rates.1))

end

end QubitSettings.Seven.Census.Thirteen.Omissions
