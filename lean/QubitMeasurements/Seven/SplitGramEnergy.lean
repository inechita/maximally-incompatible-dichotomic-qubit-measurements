import QubitMeasurements.Seven.SplitGramCase

/-! Trace of the native Gram matrix and the threshold that suffices for a strict optimizer bound. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def firstMass (w : Fin 10 → ℝ) := left w + right w + gap w
def lastMass (w : Fin 10 → ℝ) := axis w + west w + east w + loss w

theorem sign32 (x : Fin 7 → V3) : row x 32 = z x + hsum x + x 6 := by
  have ht : Slack.word 32 = ![1,-1,1,1,1,1,1] := by decide +kernel
  rw [row,ht]
  simp [Fin.sum_univ_succ,Units.smul_def,z,hsum]
  abel

theorem Expansion.radial (h : Expansion x w) : ‖z x‖^2 + ‖hsum x‖^2 + ‖x 6‖^2 = 1 := by
  have hr := h.toInput.hit (q := 32) (by decide +kernel)
  obtain ⟨a,b,c,_⟩ := h.entries.frame
  rw [sign32,norm_add_sq_real,norm_add_sq_real,inner_add_left,a,b,
    real_inner_comm (x 6) (hsum x),c] at hr
  linarith only [hr]

theorem Expansion.total_trace (h : Expansion x w) :
    (∑ i, ‖x i‖^2) + 2*firstMass w + 2*lastMass w = 1 := by
  have hr := h.radial
  have e := h.entries
  simp only [z,hsum,norm_add_sq_real,norm_sub_sq_real,inner_add_left,
    e.g01,e.g23,e.g24,e.g25,e.g34,e.g35,e.g45] at hr
  simp [Fin.sum_univ_succ]
  unfold firstMass lastMass left right gap axis west east loss
  linarith only [hr]

theorem Expansion.trace_strict (h : Expansion x w)
    (he : 13053 * (2*firstMass w + 2*lastMass w) ≤ 10000 * (∑ i, ‖x i‖^2)) :
    normSum x < R 7 := by
  have hb := h.budget
  unfold originalBudget at hb
  apply lt_of_lt_of_le _ benchmark_le_R
  by_contra! ht
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ht) 2
  linarith only [h.total_trace,he,hb,hs]

def factors : Fin 10 → Fin 7 → ℤ := ![
  ![0,1,-1,0,1,0,0], ![0,1,-1,1,0,0,0], ![1,0,1,-1,0,0,0],
  ![0,0,0,1,-1,0,1], ![1,0,0,0,-1,1,0], ![1,0,1,0,-1,0,0],
  ![0,0,1,0,0,-1,1], ![0,0,0,1,0,-1,1], ![1,1,0,0,0,0,1],
  ![1,1,0,1,-1,0,1]]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem factor_table : ∀ i j : Fin 7, i ≠ j → ∀ a,
    SixContacts.mixed (rays a) i j = factors a i * factors a j := by decide +kernel

theorem Expansion.offdiag (h : Expansion x w) {i j : Fin 7} (hij : i ≠ j) :
    inner ℝ (x i) (x j) = -∑ a, w a * ((factors a i * factors a j : ℤ) : ℝ) :=
  h.diff hij _ (factor_table i j hij)

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
