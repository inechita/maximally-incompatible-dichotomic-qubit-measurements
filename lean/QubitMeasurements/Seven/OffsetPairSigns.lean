import QubitMeasurements.Seven.OffsetPairGram

/-! The nine individual weights have exact positive witnesses. The first and third columns are perpendicular. -/

namespace QubitSettings.Seven.Census.Thirteen.OffsetPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def single : Fin 9 → Fin 64 := ![39,23,56,59,5,49,50,3,30]

theorem isolated : ∀ j, single j ∉ local980 ∧
    ∀ i, rays i (Slack.word (single j)) = if i = j then 1 else 0 := by
  decide +kernel

theorem Expansion.single_deficit (h : Expansion x w) (j : Fin 9) :
    1 - ‖row x (single j)‖^2 = 8 * w j := by
  have hs := h.slack (Slack.word (single j))
  simpa [row,(isolated j).2,mul_ite] using hs

theorem Expansion.strict (h : Expansion x w) (j : Fin 9) : 0 < w j := by
  linarith only [h.single_deficit j,h.toInput.miss (isolated j).1]

theorem Expansion.orthogonal (h : Expansion x w) :
    inner ℝ (x 0) (x 2) = 0 ∧ inner ℝ (SplitPair.z x) (x 6) = 0 := by
  refine ⟨h.entries.g02,?_⟩
  rw [SplitPair.z,inner_sub_left,h.entries.g06,h.entries.g16,sub_self]

theorem Expansion.changed_chord (h : Expansion x w) :
    w 1 < inner ℝ (SplitPair.z x) (x 3) := by
  rw [SplitPair.z,inner_sub_left,h.entries.g03,h.entries.g13]
  linarith only [h.strict 2]

def signs : Fin 7 → ℤˣ := ![1,1,1,1,1,1,-1]

end

end QubitSettings.Seven.Census.Thirteen.OffsetPair
