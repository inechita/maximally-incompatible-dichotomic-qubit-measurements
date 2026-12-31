import QubitMeasurements.Seven.MarkedPairGram

/-! The nine individual weights have exact positive witnesses. The 2,4 chord is now strictly positive. -/

namespace QubitSettings.Seven.Census.Thirteen.MarkedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def single : Fin 9 → Fin 64 := ![39,23,15,59,5,49,50,3,0]

theorem isolated : ∀ j, single j ∉ local0812 ∧
    ∀ i, rays i (Slack.word (single j)) = if i = j then 1 else 0 := by
  decide +kernel

theorem Expansion.single_deficit (h : Expansion x w) (j : Fin 9) :
    1 - ‖row x (single j)‖^2 = 8 * w j := by
  have hs := h.slack (Slack.word (single j))
  simpa [row,(isolated j).2,mul_ite] using hs

theorem Expansion.strict (h : Expansion x w) (j : Fin 9) : 0 < w j := by
  linarith only [h.single_deficit j,h.toInput.miss (isolated j).1]

theorem Expansion.changed_chord (h : Expansion x w) :
    0 < inner ℝ (x 2) (x 4) := by
  rw [h.entries.g24]
  exact h.strict 0

def signs : Fin 7 → ℤˣ := ![1,1,1,1,1,1,-1]

end

end QubitSettings.Seven.Census.Thirteen.MarkedPair
