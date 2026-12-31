import QubitMeasurements.Seven.TiltedPairChecker

/-! Use the native tight row 1 and the nine triangle forms to compute the trace and frame budget. -/

namespace QubitSettings.Seven.Census.Thirteen.TiltedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def traceForms : Fin 9 → SixContacts.Form 7 :=
  ![⟨1,[(1,![0,1,-1,0,1,0,0])]⟩,
    ⟨1,[(1,![0,1,-1,1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,0,-1,-1])]⟩,
    ⟨1,[(1,![0,0,0,1,0,-1,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩]

def rays1 (a : Fin 9) (s : Fin 7 → ℤˣ) := rays a (fun i => s i * signs i)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem trace_fits : ∀ a, SixContacts.Fits (traceForms a) (rays1 a) := by
  decide +kernel

theorem Expansion.budget (h : Expansion x w) : 0 ≤ originalBudget x := by
  let y := fun i => signs i • x i
  have hy : SixContacts.Bound y := by
    refine SixContacts.from_slack y traceForms rays1 (fun a => 8 * w a)
      trace_fits (fun a => mul_nonneg (by norm_num) (h.pos a)) ?_
    intro s
    simpa only [rays1,y,mul_smul,Finset.mul_sum,mul_assoc] using
      h.slack (fun i => s i * signs i)
  simp only [SixContacts.Bound,normSum,y,norm_units_zsmul] at hy
  unfold originalBudget normSum
  linarith only [hy]


def mass (w : Fin 9 → ℝ) := 2 * ∑ i, w i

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
  rw [SplitPair.sum7,mass,sum9]
  linarith only [ht]

theorem Expansion.trace_strict (h : Expansion x w)
    (he : 13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2)) :
    normSum x < R 7 := by
  have hb := h.budget
  unfold originalBudget at hb
  apply lt_of_lt_of_le _ benchmark_le_R
  by_contra! ht
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ht) 2
  linarith only [h.total_trace,he,hb,hs]

end

end QubitSettings.Seven.Census.Thirteen.TiltedPair
