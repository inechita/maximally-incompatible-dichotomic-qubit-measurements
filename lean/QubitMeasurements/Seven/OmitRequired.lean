import QubitMeasurements.Seven.OmitBalance

/-! The common component is paid for by the body spread, leaving a strict linear cost in the total deficit. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {x : Fin 7 → V3}

theorem Zone.necessary_cost (h : Zone x) :
    84/100*D x + 13/100*variance x + 284/100*spread x ≤
      1/2*‖common x‖^2 + totalCharge x := by
  obtain ⟨hl,hu,hl',hu'⟩ := h.sizes
  refine scalar_charge (t:=shift x) (paid_pos h.input).le (sq_nonneg _) (variance_pos _) (spread_pos _)
    hl hu ?_ ?_
  · have hh := h.loss
    rw [variance_eq] at hh
    unfold excess at hh
    linarith only [hh]
  have ha := h.block.cost hl' hu' rfl
  have hb := h.block.turn.cost hl' hu' (by unfold shift S; ring)
  have hc := h.block.turn.turn.cost hl' hu' (by unfold shift S; ring)
  have hx : 2*fee (shift x)*lengths x + 2/5*S x ≤ 2*Z x+totalCharge x := by
    unfold lengths S Z totalCharge
    linarith only [ha,hb,hc]
  rw [fee_identity] at hx
  unfold shift at hx ⊢
  linarith only [hx,mass h.input]

theorem Zone.required (h : Zone x) :
    84/100*D x + 13/100*variance x + 64/100*spread x ≤
      totalCharge x + 17*D x^2 := by
  linarith only [h.necessary_cost,h.common_control,sq_nonneg (D x)]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
