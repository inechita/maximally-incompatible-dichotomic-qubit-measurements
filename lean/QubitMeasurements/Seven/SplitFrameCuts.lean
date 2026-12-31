import QubitMeasurements.Seven.SplitFrameLoss

/-! Exact lower bounds from integer squares. An attaining tuple cannot have a central minimum or a mixed choice of the two remaining triples of weights. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def cut3 : Receipt where
  rows := [
    (1,![497,17,402,-128,-458,73,322]),
    (1,![0,497,-86,463,144,-405,310]),
    (1,![0,0,280,99,-112,-260,204]),
    (1,![0,0,0,83,13,-63,35]),
    (1,![0,0,0,0,65,-6,-13]),
    (1,![0,0,0,0,0,80,-23]),
    (1,![0,0,0,0,0,0,62])]
  floor := ![652650,652650,652650,268450,652650,652650,652650,652650,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut3_valid : cut3.Valid := by decide +kernel

theorem Expansion.cut3_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * (w 3) := by
  have hq := cut3_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((652650 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((268450 : ℤ) : ℝ) +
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
    (1,![497,17,458,-72,-402,128,323]),
    (1,![0,497,-144,405,87,-463,307]),
    (1,![0,0,129,213,-240,-77,180]),
    (1,![0,0,0,180,-118,-82,106]),
    (1,![0,0,0,0,80,-3,-23]),
    (1,![0,0,0,0,0,65,-15]),
    (1,![0,0,0,0,0,0,63])]
  floor := ![652650,652650,652650,652650,652650,268450,652650,652650,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut5_valid : cut5.Valid := by decide +kernel

theorem Expansion.cut5_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * (w 5) := by
  have hq := cut5_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((652650 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((268450 : ℤ) : ℝ) +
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

def cut8 : Receipt where
  rows := [
    (1,![497,-232,458,-128,-458,129,248]),
    (1,![0,440,97,450,-97,-451,422]),
    (1,![0,0,168,-127,114,-139,20]),
    (1,![0,0,0,111,-82,13,52]),
    (1,![0,0,0,0,89,-40,-14]),
    (1,![0,0,0,0,0,80,-23]),
    (1,![0,0,0,0,0,0,62])]
  floor := ![652650,652650,652650,652650,652650,652650,652650,652650,268450]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut8_valid : cut8.Valid := by decide +kernel

theorem Expansion.cut8_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * (w 8) := by
  have hq := cut8_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((652650 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((652650 : ℤ) : ℝ) +
    w 7 * ((652650 : ℤ) : ℝ) +
    w 8 * ((268450 : ℤ) : ℝ) ≤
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

def cut10 : Receipt where
  rows := [
    (1,![499,2,480,-138,-389,128,283]),
    (1,![0,499,130,366,39,-480,368]),
    (1,![0,0,46,4,-22,0,20]),
    (1,![0,0,0,309,-304,-2,176]),
    (1,![0,0,0,0,60,-18,-13]),
    (1,![0,0,0,0,0,41,-9]),
    (1,![0,0,0,0,0,0,38])]
  floor := ![268450,268450,652650,652650,652650,652650,652650,652650,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut10_valid : cut10.Valid := by decide +kernel

theorem Expansion.cut10_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * (w 1 + w 0) := by
  have hq := cut10_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((268450 : ℤ) : ℝ) +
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

def cut14 : Receipt where
  rows := [
    (1,![999,216,829,-399,-379,80,544]),
    (1,![0,975,-266,477,495,-865,440]),
    (1,![0,0,490,771,-774,-483,706]),
    (1,![0,0,0,131,-69,-79,76]),
    (1,![0,0,0,0,68,1,-17]),
    (1,![0,0,0,0,0,61,-19]),
    (1,![0,0,0,0,0,0,55])]
  floor := ![2610600,1073800,2610600,2610600,1073800,2610600,2610600,2610600,2610600]
  ceiling := ![1000000,1000000,1000000,1000000,1000000,1000000,1000000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut14_valid : cut14.Valid := by decide +kernel

theorem Expansion.cut14_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * (w 1 + w 4) := by
  have hq := cut14_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((2610600 : ℤ) : ℝ) +
    w 1 * ((1073800 : ℤ) : ℝ) +
    w 2 * ((2610600 : ℤ) : ℝ) +
    w 3 * ((2610600 : ℤ) : ℝ) +
    w 4 * ((1073800 : ℤ) : ℝ) +
    w 5 * ((2610600 : ℤ) : ℝ) +
    w 6 * ((2610600 : ℤ) : ℝ) +
    w 7 * ((2610600 : ℤ) : ℝ) +
    w 8 * ((2610600 : ℤ) : ℝ) ≤
    ((1000000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  linarith only [hq]

def cut62 : Receipt where
  rows := [
    (1,![4995,1100,1896,-394,-4128,2009,2716]),
    (1,![0,4872,-2473,4333,1339,-2397,2178]),
    (1,![0,0,3903,2419,-2454,-3867,3562]),
    (1,![0,0,0,411,-16,-310,216]),
    (1,![0,0,0,0,305,-5,-95]),
    (1,![0,0,0,0,0,338,-88]),
    (1,![0,0,0,0,0,0,277])]
  floor := ![65265000,65265000,26845000,65265000,65265000,65265000,26845000,65265000,65265000]
  ceiling := ![25000000,25000000,25000000,25000000,25000000,25000000,25000000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut62_valid : cut62.Valid := by decide +kernel

theorem Expansion.cut62_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * (w 6 + w 2) := by
  have hq := cut62_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((65265000 : ℤ) : ℝ) +
    w 1 * ((65265000 : ℤ) : ℝ) +
    w 2 * ((26845000 : ℤ) : ℝ) +
    w 3 * ((65265000 : ℤ) : ℝ) +
    w 4 * ((65265000 : ℤ) : ℝ) +
    w 5 * ((65265000 : ℤ) : ℝ) +
    w 6 * ((26845000 : ℤ) : ℝ) +
    w 7 * ((65265000 : ℤ) : ℝ) +
    w 8 * ((65265000 : ℤ) : ℝ) ≤
    ((25000000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  linarith only [hq]

def cut64 : Receipt where
  rows := [
    (1,![998,105,778,-276,-730,75,605]),
    (1,![0,992,-360,811,153,-742,540]),
    (1,![0,0,511,492,-654,-646,570]),
    (1,![0,0,0,139,-62,-120,80]),
    (1,![0,0,0,0,93,26,-32]),
    (1,![0,0,0,0,0,88,-24]),
    (1,![0,0,0,0,0,0,76])]
  floor := ![2610600,2610600,2610600,2610600,1073800,2610600,1073800,2610600,2610600]
  ceiling := ![1000000,1000000,1000000,1000000,1000000,1000000,1000000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut64_valid : cut64.Valid := by decide +kernel

theorem Expansion.cut64_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * (w 6 + w 4) := by
  have hq := cut64_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((2610600 : ℤ) : ℝ) +
    w 1 * ((2610600 : ℤ) : ℝ) +
    w 2 * ((2610600 : ℤ) : ℝ) +
    w 3 * ((2610600 : ℤ) : ℝ) +
    w 4 * ((1073800 : ℤ) : ℝ) +
    w 5 * ((2610600 : ℤ) : ℝ) +
    w 6 * ((1073800 : ℤ) : ℝ) +
    w 7 * ((2610600 : ℤ) : ℝ) +
    w 8 * ((2610600 : ℤ) : ℝ) ≤
    ((1000000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((1000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  linarith only [hq]

def cut72 : Receipt where
  rows := [
    (1,![499,3,366,133,-480,37,369]),
    (1,![0,499,-141,479,130,-390,280]),
    (1,![0,0,308,1,-1,-303,179]),
    (1,![0,0,0,46,0,-19,18]),
    (1,![0,0,0,0,46,-24,-3]),
    (1,![0,0,0,0,0,54,-16]),
    (1,![0,0,0,0,0,0,38])]
  floor := ![652650,652650,268450,652650,652650,652650,652650,268450,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut72_valid : cut72.Valid := by decide +kernel

theorem Expansion.cut72_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * (w 7 + w 2) := by
  have hq := cut72_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((652650 : ℤ) : ℝ) +
    w 2 * ((268450 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((652650 : ℤ) : ℝ) +
    w 7 * ((268450 : ℤ) : ℝ) +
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

def cut70 : Receipt where
  rows := [
    (1,![499,-30,415,-40,-413,40,342]),
    (1,![0,499,-16,413,15,-412,363]),
    (1,![0,0,278,-275,276,-277,2]),
    (1,![0,0,0,41,-29,13,15]),
    (1,![0,0,0,0,41,-23,-4]),
    (1,![0,0,0,0,0,34,-9]),
    (1,![0,0,0,0,0,0,28])]
  floor := ![268450,652650,652650,652650,652650,652650,652650,268450,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut70_valid : cut70.Valid := by decide +kernel

theorem Expansion.cut70_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * (w 7 + w 0) := by
  have hq := cut70_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((268450 : ℤ) : ℝ) +
    w 1 * ((652650 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((652650 : ℤ) : ℝ) +
    w 7 * ((268450 : ℤ) : ℝ) +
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

theorem Expansion.gap (h : Expansion x w) (ha : benchmark ≤ normSum x) {r : ℝ}
    (he : 13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * r) :
    total w < r := by
  by_contra! hn
  have hb := h.score h.total_nonneg le_rfl (by linarith only [hn,he])
  exact hb.not_ge ha

theorem pick_min {a b c : ℝ} (h : min a (min b c) < c) :
    min a (min b c) = a ∨ min a (min b c) = b := by
  rcases le_total a (min b c) with he|he
  · exact Or.inl (min_eq_left he)
  rw [min_eq_right he] at h ⊢
  exact Or.inr (min_eq_left (le_of_not_ge fun e => h.ne (min_eq_right e)))

set_option maxHeartbeats 1800000 in
theorem Expansion.full_charge (h : Expansion x w) (ha : benchmark ≤ normSum x)
    (ho : charge w ≤ other w) : charge w = total w := by
  have hs : 0 ≤ part1 w := le_min (h.pos 1) (le_min (h.pos 2) (h.pos 8))
  have ht : 0 ≤ part6 w := le_min (h.pos 6) (le_min (h.pos 0) (h.pos 5))
  have hv : 0 ≤ part7 w := le_min (h.pos 7) (le_min (h.pos 4) (h.pos 3))
  have d1 : part1 w = w 1 ∨ part1 w = w 2 := pick_min (a := w 1) (b := w 2) (c := w 8)
    (lt_of_le_of_lt (show part1 w ≤ total w by unfold total; linarith) (h.gap ha h.cut8_bound))
  have d6 : part6 w = w 6 ∨ part6 w = w 0 := pick_min (a := w 6) (b := w 0) (c := w 5)
    (lt_of_le_of_lt (show part6 w ≤ total w by unfold total; linarith) (h.gap ha h.cut5_bound))
  have d7 : part7 w = w 7 ∨ part7 w = w 4 := pick_min (a := w 7) (b := w 4) (c := w 3)
    (lt_of_le_of_lt (show part7 w ≤ total w by unfold total; linarith) (h.gap ha h.cut3_bound))
  have g10 := h.gap ha h.cut10_bound
  have g14 := h.gap ha h.cut14_bound
  have g62 := h.gap ha h.cut62_bound
  have g64 := h.gap ha h.cut64_bound
  have g72 := h.gap ha h.cut72_bound
  have g70 := h.gap ha h.cut70_bound
  have m1 : part1 w ≤ w 1 := min_le_left _ _
  have m6 : part6 w ≤ w 6 := min_le_left _ _
  have m7 : part7 w ≤ w 7 := min_le_left _ _
  unfold charge other at ho
  unfold charge
  unfold total at *
  rcases d1 with l|l <;> rcases d6 with m|m <;> rcases d7 with n|n <;>
    linarith only [l,m,n,hs,ht,hv,ho,m1,m6,m7,g10,g14,g62,g64,g72,g70]

end

end QubitSettings.Seven.Census.Thirteen.SplitFrame
