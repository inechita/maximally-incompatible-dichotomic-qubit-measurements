import QubitMeasurements.Seven.CubeWinnerGram

/-! Three extra contacts annihilate the cyclic weights. No positivity or rank hypothesis is added. The face includes all sixteen reference pairs. -/

namespace QubitSettings.Seven.Census.CubeWinner

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Thirteen
open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

open SplitFrame (rays single isolated signs sum9)

theorem Expansion.single_deficit (h : Expansion x w) (j : Fin 9) :
    1 - ‖row x (single j)‖^2 = 8 * w j := by
  have hs := h.slack (Slack.word (single j))
  simpa [row,(isolated j).2,mul_ite] using hs

theorem Expansion.zero (h : Expansion x w) :
    w 1 = 0 ∧ w 6 = 0 ∧ w 7 = 0 := by
  have hz (i : Fin 9) (hi : single i ∈ face) : w i = 0 := by
    linarith only [h.single_deficit i,h.toInput.hit hi]
  exact ⟨hz 1 (by decide +kernel),hz 6 (by decide +kernel),hz 7 (by decide +kernel)⟩

theorem Expansion.charge_zero (h : Expansion x w) : SplitFrame.charge w = 0 := by
  rw [SplitFrame.charge,h.zero.1,h.zero.2.1,h.zero.2.2]; ring

theorem Expansion.total_trace (h : Expansion x w) : (∑ i, ‖x i‖^2) + SplitFrame.mass w = 1 := by
  have ht := h.toInput.hit (q := 1) (by decide +kernel)
  have er : row x 1 = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + -x 6 := by
    have hs : Slack.word 1 = signs := by decide +kernel
    rw [row,hs]
    simp [Fin.sum_univ_succ,signs,Units.smul_def]
    abel
  have e := h.entries
  rw [er] at ht
  simp only [norm_add_sq_real,inner_neg_right,norm_neg,inner_add_left,
    e.g01,e.g02,e.g03,e.g04,e.g05,e.g06,e.g12,e.g13,
    e.g14,e.g15,e.g16,e.g23,e.g24,e.g25,e.g26,
    e.g34,e.g35,e.g36,e.g45,e.g46,e.g56] at ht
  rw [SplitPair.sum7,SplitFrame.mass,sum9]
  linarith only [ht]

end

end QubitSettings.Seven.Census.CubeWinner
