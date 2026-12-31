import QubitMeasurements.Seven.BridgePairOrder

/-! An integer certificate for the entire weak order region, including equal lengths. -/

namespace QubitSettings.Seven.Census.Thirteen.BridgePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def cut : Receipt where
  rows := [
    (1,![498,81,-495,103,-247,324,104]),
    (1,![0,492,0,460,24,-543,461]),
    (1,![0,0,62,-18,33,-27,-16]),
    (1,![0,0,0,161,-158,-9,148]),
    (1,![0,0,0,0,71,-28,-21]),
    (1,![0,0,0,0,0,56,-12]),
    (1,![0,0,0,0,0,0,49])]
  floor := ![652650,652650,652650,652650,652650,652650,652650,652650,652650]
  ceiling := ![250000,250000,250000,250000,94127,405873,250000]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem valid : cut.Valid := by decide +kernel

theorem Expansion.comparison (h : Expansion x w) :
    652650 * (∑ a, w a) ≤ 250000 * (∑ i, ‖x i‖^2) +
      155873 * (‖x 5‖^2 - ‖x 4‖^2) := by
  have hq := valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((652650 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((652650 : ℤ) : ℝ) +
    w 7 * ((652650 : ℤ) : ℝ) +
    w 8 * ((652650 : ℤ) : ℝ) ≤
    ((250000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((250000 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((250000 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((250000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((94127 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((405873 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((250000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [sum9,SplitPair.sum7]
  linarith only [hq]

theorem Expansion.ordered (h : Expansion x w) (hle : ‖x 5‖ ≤ ‖x 4‖) :
    normSum x < benchmark := by
  apply h.trace_strict
  unfold mass
  linarith only [h.comparison,pow_le_pow_left₀ (norm_nonneg _) hle 2]

theorem Expansion.exclude (h : Expansion x w) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.toInput.cap,rfl⟩) fun ho => ?_
  exact ((h.ordered (h.order54 ho)).trans_le benchmark_le_R).ne ho

end

end QubitSettings.Seven.Census.Thirteen.BridgePair
