import QubitMeasurements.Seven.BridgePairChecker

/-! Row 39 completes the exchange matching for 5 into 4. It is essential to the orientation. -/

namespace QubitSettings.Seven.Census.Thirteen.BridgePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

theorem matched54 : CrossPair.matched local1226 5 4 := by
  unfold CrossPair.matched
  decide +kernel

theorem Expansion.order54 (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 5‖ ≤ ‖x 4‖ := by
  have hp : 0 < inner ℝ (x 4) (x 5) := by
    rw [h.entries.g45]
    exact add_pos (h.strict 4) (h.strict 7)
  obtain ⟨he,hf⟩ := CrossPair.pair_pos hp
  exact CrossPair.order_of_matched h.toInput.cap h.toInput.pattern ho matched54
    ⟨35,by decide +kernel,by decide +kernel⟩ hf he

end

end QubitSettings.Seven.Census.Thirteen.BridgePair
