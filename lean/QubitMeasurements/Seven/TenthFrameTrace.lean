import QubitMeasurements.Seven.TenthFrameSigns

/-! Row 1 is tight. The exceptional last ray contributes four times a triangle's trace cost. -/

namespace QubitSettings.Seven.Census.Thirteen.TenthFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def mass (w : Fin 10 → ℝ) := 2 * (∑ i, w i) + 6 * w 9

theorem Expansion.total_trace (h : Expansion x w) : (∑ i, ‖x i‖^2) + mass w = 1 := by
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
  rw [SplitPair.sum7,mass,sum10]
  linarith only [ht]

end

end QubitSettings.Seven.Census.Thirteen.TenthFrame
