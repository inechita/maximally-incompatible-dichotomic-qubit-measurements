import QubitMeasurements.Seven.AcuteFrameGram

/-! The nine individual weights have exact positive witnesses. Word 1 detects the replacement of the eighth form. -/

namespace QubitSettings.Seven.Census.Thirteen.AcuteFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def single : Fin 9 → Fin 64 := ![39,23,15,59,60,49,50,1,30]

theorem isolated : ∀ j, single j ∉ local0081 ∧
    ∀ i, rays i (Slack.word (single j)) = if i = j then 1 else 0 := by
  decide +kernel

theorem Expansion.single_deficit (h : Expansion x w) (j : Fin 9) :
    1 - ‖row x (single j)‖^2 = 8 * w j := by
  have hs := h.slack (Slack.word (single j))
  simpa [row,(isolated j).2,mul_ite] using hs

theorem Expansion.strict (h : Expansion x w) (j : Fin 9) : 0 < w j := by
  linarith only [h.single_deficit j,h.toInput.miss (isolated j).1]

theorem Expansion.changed_chord (h : Expansion x w) :
    inner ℝ (x 1) (x 5) < 0 := by linarith only [h.entries.g15,h.strict 7]

def signs : Fin 7 → ℤˣ := ![1,1,1,1,1,-1,-1]

def mass (w : Fin 9 → ℝ) := 2 * ∑ i, w i

theorem Expansion.total_trace (h : Expansion x w) : (∑ i, ‖x i‖^2) + mass w = 1 := by
  have ht := h.toInput.hit (q := 3) (by decide +kernel)
  have er : row x 3 = x 0 + x 1 + x 2 + x 3 + x 4 + -x 5 + -x 6 := by
    have hs : Slack.word 3 = signs := by decide +kernel
    rw [row,hs]
    simp [Fin.sum_univ_succ,signs,Units.smul_def]
    abel
  have e := h.entries
  rw [er] at ht
  simp only [norm_add_sq_real,inner_neg_right,inner_neg_left,norm_neg,inner_add_left,
    e.g01,e.g02,e.g03,e.g04,e.g05,e.g06,e.g12,e.g13,
    e.g14,e.g15,e.g16,e.g23,e.g24,e.g25,e.g26,
    e.g34,e.g35,e.g36,e.g45,e.g46,e.g56] at ht
  rw [SplitPair.sum7,mass,sum9]
  linarith only [ht]

end

end QubitSettings.Seven.Census.Thirteen.AcuteFrame
