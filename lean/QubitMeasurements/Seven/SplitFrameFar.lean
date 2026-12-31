import QubitMeasurements.Seven.SplitFrameCuts

/-! Two distinct thresholds give enough weight for the final frame comparison. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def far0 : Receipt where
  rows := [
    (1,![4999,-303,4768,-858,-4767,857,3175]),
    (1,![0,4989,487,4552,-486,-4549,3857]),
    (1,![0,0,1421,-1859,1394,-1868,6]),
    (1,![0,0,0,274,-204,124,89]),
    (1,![0,0,0,0,199,-128,-22]),
    (1,![0,0,0,0,0,194,-46]),
    (1,![0,0,0,0,0,0,134])]
  floor := ![38031425,52989232,65265000,65265000,65265000,65265000,52989232,52989232,65265000]
  ceiling := ![25000000,25000000,25000000,25000000,25000000,25000000,25000000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far0_valid : far0.Valid := by decide +kernel

theorem Expansion.far0_bound (h : Expansion x w) (hle : 25 * w 0 ≤ 24 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far0_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((38031425 : ℤ) : ℝ) +
    w 1 * ((52989232 : ℤ) : ℝ) +
    w 2 * ((65265000 : ℤ) : ℝ) +
    w 3 * ((65265000 : ℤ) : ℝ) +
    w 4 * ((65265000 : ℤ) : ℝ) +
    w 5 * ((65265000 : ℤ) : ℝ) +
    w 6 * ((52989232 : ℤ) : ℝ) +
    w 7 * ((52989232 : ℤ) : ℝ) +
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
  unfold charge at hle ⊢
  linarith only [hq,hle]

def far2 : Receipt where
  rows := [
    (1,![9997,302,8389,388,-9537,1809,6827]),
    (1,![0,9993,-2067,9183,2005,-7238,5727]),
    (1,![0,0,5029,3911,-2210,-6633,4519]),
    (1,![0,0,0,414,9,-373,202]),
    (1,![0,0,0,0,291,-45,-57]),
    (1,![0,0,0,0,0,382,-92]),
    (1,![0,0,0,0,0,0,269])]
  floor := ![261060000,212034160,152045250,261060000,261060000,261060000,212034160,212034160,261060000]
  ceiling := ![100000000,100000000,100000000,100000000,100000000,100000000,100000000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far2_valid : far2.Valid := by decide +kernel

theorem Expansion.far2_bound (h : Expansion x w) (hle : 25 * w 2 ≤ 24 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far2_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((261060000 : ℤ) : ℝ) +
    w 1 * ((212034160 : ℤ) : ℝ) +
    w 2 * ((152045250 : ℤ) : ℝ) +
    w 3 * ((261060000 : ℤ) : ℝ) +
    w 4 * ((261060000 : ℤ) : ℝ) +
    w 5 * ((261060000 : ℤ) : ℝ) +
    w 6 * ((212034160 : ℤ) : ℝ) +
    w 7 * ((212034160 : ℤ) : ℝ) +
    w 8 * ((261060000 : ℤ) : ℝ) ≤
    ((100000000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((100000000 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((100000000 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((100000000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((100000000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((100000000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((100000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  unfold charge at hle ⊢
  linarith only [hq,hle]

def far3 : Receipt where
  rows := [
    (1,![4998,-62,4586,-973,-4834,626,3363]),
    (1,![0,4997,-569,4743,1013,-4200,3273]),
    (1,![0,0,1902,1210,-740,-2610,1703]),
    (1,![0,0,0,268,27,-259,128]),
    (1,![0,0,0,0,186,-10,-41]),
    (1,![0,0,0,0,0,257,-69]),
    (1,![0,0,0,0,0,0,179])]
  floor := ![65265000,63461104,65265000,39837150,65265000,65265000,63461104,63461104,65265000]
  ceiling := ![25000000,25000000,25000000,25000000,25000000,25000000,25000000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far3_valid : far3.Valid := by decide +kernel

theorem Expansion.far3_bound (h : Expansion x w) (hle : 25 * w 3 ≤ 36 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far3_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((65265000 : ℤ) : ℝ) +
    w 1 * ((63461104 : ℤ) : ℝ) +
    w 2 * ((65265000 : ℤ) : ℝ) +
    w 3 * ((39837150 : ℤ) : ℝ) +
    w 4 * ((65265000 : ℤ) : ℝ) +
    w 5 * ((65265000 : ℤ) : ℝ) +
    w 6 * ((63461104 : ℤ) : ℝ) +
    w 7 * ((63461104 : ℤ) : ℝ) +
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
  unfold charge at hle ⊢
  linarith only [hq,hle]

def far4 : Receipt where
  rows := [
    (1,![4999,156,4765,-909,-4194,-196,3406]),
    (1,![0,4996,-1008,3621,1034,-4594,2862]),
    (1,![0,0,1127,3283,-2494,-1933,2257]),
    (1,![0,0,0,520,-275,-294,279]),
    (1,![0,0,0,0,164,3,-42]),
    (1,![0,0,0,0,0,152,-45]),
    (1,![0,0,0,0,0,0,134])]
  floor := ![65265000,53011000,65265000,65265000,38008750,65265000,53011000,53011000,65265000]
  ceiling := ![25000000,25000000,25000000,25000000,25000000,25000000,25000000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far4_valid : far4.Valid := by decide +kernel

theorem Expansion.far4_bound (h : Expansion x w) (hle : 25 * w 4 ≤ 24 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far4_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((65265000 : ℤ) : ℝ) +
    w 1 * ((53011000 : ℤ) : ℝ) +
    w 2 * ((65265000 : ℤ) : ℝ) +
    w 3 * ((65265000 : ℤ) : ℝ) +
    w 4 * ((38008750 : ℤ) : ℝ) +
    w 5 * ((65265000 : ℤ) : ℝ) +
    w 6 * ((53011000 : ℤ) : ℝ) +
    w 7 * ((53011000 : ℤ) : ℝ) +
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
  unfold charge at hle ⊢
  linarith only [hq,hle]

def far5 : Receipt where
  rows := [
    (1,![4998,-56,4831,-627,-4580,975,3363]),
    (1,![0,4997,-1017,4207,576,-4743,3264]),
    (1,![0,0,776,2506,-1856,-1163,1673]),
    (1,![0,0,0,778,-420,-376,424]),
    (1,![0,0,0,0,218,-10,-58]),
    (1,![0,0,0,0,0,193,-49]),
    (1,![0,0,0,0,0,0,180])]
  floor := ![65265000,63518560,65265000,65265000,65265000,39797250,63518560,63518560,65265000]
  ceiling := ![25000000,25000000,25000000,25000000,25000000,25000000,25000000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far5_valid : far5.Valid := by decide +kernel

theorem Expansion.far5_bound (h : Expansion x w) (hle : 25 * w 5 ≤ 36 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far5_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((65265000 : ℤ) : ℝ) +
    w 1 * ((63518560 : ℤ) : ℝ) +
    w 2 * ((65265000 : ℤ) : ℝ) +
    w 3 * ((65265000 : ℤ) : ℝ) +
    w 4 * ((65265000 : ℤ) : ℝ) +
    w 5 * ((39797250 : ℤ) : ℝ) +
    w 6 * ((63518560 : ℤ) : ℝ) +
    w 7 * ((63518560 : ℤ) : ℝ) +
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
  unfold charge at hle ⊢
  linarith only [hq,hle]

def far8 : Receipt where
  rows := [
    (1,![4998,-1726,4831,-1073,-4833,1072,2842]),
    (1,![0,4690,740,4672,-739,-4672,4103]),
    (1,![0,0,1043,-1353,960,-1375,21]),
    (1,![0,0,0,407,-295,158,155]),
    (1,![0,0,0,0,247,-150,-29]),
    (1,![0,0,0,0,0,260,-70]),
    (1,![0,0,0,0,0,0,180])]
  floor := ![65265000,63505672,65265000,65265000,65265000,65265000,63505672,63505672,39806200]
  ceiling := ![25000000,25000000,25000000,25000000,25000000,25000000,25000000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far8_valid : far8.Valid := by decide +kernel

theorem Expansion.far8_bound (h : Expansion x w) (hle : 25 * w 8 ≤ 36 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far8_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((65265000 : ℤ) : ℝ) +
    w 1 * ((63505672 : ℤ) : ℝ) +
    w 2 * ((65265000 : ℤ) : ℝ) +
    w 3 * ((65265000 : ℤ) : ℝ) +
    w 4 * ((65265000 : ℤ) : ℝ) +
    w 5 * ((65265000 : ℤ) : ℝ) +
    w 6 * ((63505672 : ℤ) : ℝ) +
    w 7 * ((63505672 : ℤ) : ℝ) +
    w 8 * ((39806200 : ℤ) : ℝ) ≤
    ((25000000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((25000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  unfold charge at hle ⊢
  linarith only [hq,hle]

structure Rich (w : Fin 9 → ℝ) : Prop where
  g0 : 24 * charge w ≤ 25 * w 0
  g2 : 24 * charge w ≤ 25 * w 2
  g3 : 36 * charge w ≤ 25 * w 3
  g4 : 24 * charge w ≤ 25 * w 4
  g5 : 36 * charge w ≤ 25 * w 5
  g8 : 36 * charge w ≤ 25 * w 8

theorem Expansion.rich (h : Expansion x w) (ha : benchmark ≤ normSum x)
    (ho : charge w ≤ other w) : Rich w := by
  have hc := h.full_charge ha ho
  constructor
  · exact le_of_not_gt fun e => (h.gap ha (h.far0_bound e.le)).ne hc.symm
  · exact le_of_not_gt fun e => (h.gap ha (h.far2_bound e.le)).ne hc.symm
  · exact le_of_not_gt fun e => (h.gap ha (h.far3_bound e.le)).ne hc.symm
  · exact le_of_not_gt fun e => (h.gap ha (h.far4_bound e.le)).ne hc.symm
  · exact le_of_not_gt fun e => (h.gap ha (h.far5_bound e.le)).ne hc.symm
  · exact le_of_not_gt fun e => (h.gap ha (h.far8_bound e.le)).ne hc.symm

end

end QubitSettings.Seven.Census.Thirteen.SplitFrame
