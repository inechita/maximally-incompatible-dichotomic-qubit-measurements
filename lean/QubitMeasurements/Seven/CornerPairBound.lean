import QubitMeasurements.Seven.CornerPairLoss

/-! Three exact cuts. Only the third uses the weak exchange order at optimality. -/

namespace QubitSettings.Seven.Census.Thirteen.CornerPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def cut1 : Receipt where
  rows := [
    (1,![498,-19,308,-75,-313,75,281]),
    (1,![0,498,13,381,-12,-385,406]),
    (1,![0,0,391,-304,378,-299,2]),
    (1,![0,0,0,70,-38,6,27]),
    (1,![0,0,0,0,76,-35,-9]),
    (1,![0,0,0,0,0,62,-17]),
    (1,![0,0,0,0,0,0,56])]
  floor := ![652650,268450,652650,652650,652650,652650,652650,652650,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem cut1_valid : cut1.Valid := by decide +kernel

theorem Expansion.cut1_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 1 := by
  have hq := cut1_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((268450 : ℤ) : ℝ) +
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
    ((250000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((250000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((250000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  linarith only [hq]

def cut5 : Receipt where
  rows := [
    (1,![99,5,56,-26,-50,38,47]),
    (1,![0,99,-6,80,7,-85,78]),
    (1,![0,0,82,-38,63,-27,-11]),
    (1,![0,0,0,36,-48,-2,31]),
    (1,![0,0,0,0,32,-10,-10]),
    (1,![0,0,0,0,0,17,-4]),
    (1,![0,0,0,0,0,0,17])]
  floor := ![26106,26106,26106,26106,26106,10738,26106,26106,26106]
  ceiling := ![10000,10000,10000,10000,10000,10000,10000]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem cut5_valid : cut5.Valid := by decide +kernel

theorem Expansion.cut5_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 5 := by
  have hq := cut5_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((26106 : ℤ) : ℝ) +
    w 1 * ((26106 : ℤ) : ℝ) +
    w 2 * ((26106 : ℤ) : ℝ) +
    w 3 * ((26106 : ℤ) : ℝ) +
    w 4 * ((26106 : ℤ) : ℝ) +
    w 5 * ((10738 : ℤ) : ℝ) +
    w 6 * ((26106 : ℤ) : ℝ) +
    w 7 * ((26106 : ℤ) : ℝ) +
    w 8 * ((26106 : ℤ) : ℝ) ≤
    ((10000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((10000 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((10000 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((10000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((10000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((10000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((10000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  linarith only [hq]

def cut2 : Receipt where
  rows := [
    (1,![4996,62,597,-218,-2409,2303,1802]),
    (1,![0,4996,-34,4634,-423,-5194,4650]),
    (1,![0,0,4960,-1833,2314,-2479,130]),
    (1,![0,0,0,277,-36,-106,118]),
    (1,![0,0,0,0,242,-92,-23]),
    (1,![0,0,0,0,0,286,-72]),
    (1,![0,0,0,0,0,0,241])]
  floor := ![65265000,65265000,26845000,65265000,65265000,65265000,65265000,65265000,65265000]
  ceiling := ![25000000,25000000,25000000,25000000,11436989,38563011,25000000]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem cut2_valid : cut2.Valid := by decide +kernel

theorem Expansion.cut2_bound (h : Expansion x w) (hle : ‖x 5‖ ≤ ‖x 4‖) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 2 := by
  have hq := cut2_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((65265000 : ℤ) : ℝ) +
    w 1 * ((65265000 : ℤ) : ℝ) +
    w 2 * ((26845000 : ℤ) : ℝ) +
    w 3 * ((65265000 : ℤ) : ℝ) +
    w 4 * ((65265000 : ℤ) : ℝ) +
    w 5 * ((65265000 : ℤ) : ℝ) +
    w 6 * ((65265000 : ℤ) : ℝ) +
    w 7 * ((65265000 : ℤ) : ℝ) +
    w 8 * ((65265000 : ℤ) : ℝ) ≤
    ((25000000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((11436989 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((38563011 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  linarith only [hq,pow_le_pow_left₀ (norm_nonneg _) hle 2]

theorem Expansion.ordered (h : Expansion x w) (hle : ‖x 5‖ ≤ ‖x 4‖) :
    normSum x < benchmark := by
  obtain ⟨i,hi,hl⟩ := OffsetPair.pick w 1 5 2
  have low : Low w i := hl
  apply h.score low
  rcases hi with rfl | rfl | rfl
  · exact h.cut1_bound
  · exact h.cut5_bound
  · exact h.cut2_bound hle

theorem Expansion.exclude (h : Expansion x w) : normSum x < R 7 := by
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,h.toInput.cap,rfl⟩) fun ho => ?_
  exact ((h.ordered (h.order54 ho)).trans_le benchmark_le_R).ne ho

end

end QubitSettings.Seven.Census.Thirteen.CornerPair
