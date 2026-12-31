import QubitMeasurements.Seven.MarkedPairCuts

/-! All six main inequalities follow without assuming an optimizer, including boundary ties. -/

namespace QubitSettings.Seven.Census.Thirteen.MarkedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def far0 : Receipt where
  rows := [
    (1,![499,-28,446,-32,-447,33,351]),
    (1,![0,498,-13,383,13,-385,352]),
    (1,![0,0,224,-310,211,-308,4]),
    (1,![0,0,0,72,-50,39,21]),
    (1,![0,0,0,0,50,-30,-5]),
    (1,![0,0,0,0,0,51,-13]),
    (1,![0,0,0,0,0,0,37])]
  floor := ![378540,597382,652650,652650,652650,652650,597382,597382,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far0_valid : far0.Valid := by decide +kernel

theorem Expansion.far0_bound (h : Expansion x w) (hle : 5 * w 0 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far0_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((378540 : ℤ) : ℝ) +
    w 1 * ((597382 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((597382 : ℤ) : ℝ) +
    w 7 * ((597382 : ℤ) : ℝ) +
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
  unfold charge at hle ⊢
  linarith only [hq,hle]

def far2 : Receipt where
  rows := [
    (1,![997,-13,802,325,-926,22,805]),
    (1,![0,997,-279,827,287,-645,531]),
    (1,![0,0,522,-430,194,-739,232]),
    (1,![0,0,0,138,-60,68,26]),
    (1,![0,0,0,0,114,-83,3]),
    (1,![0,0,0,0,0,142,-45]),
    (1,![0,0,0,0,0,0,91])]
  floor := ![2610600,2602270,1336875,2610600,2610600,2610600,2602270,2602270,2610600]
  ceiling := ![1000000,1000000,1000000,1000000,1000000,1000000,1000000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far2_valid : far2.Valid := by decide +kernel

theorem Expansion.far2_bound (h : Expansion x w) (hle : 5 * w 2 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far2_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((2610600 : ℤ) : ℝ) +
    w 1 * ((2602270 : ℤ) : ℝ) +
    w 2 * ((1336875 : ℤ) : ℝ) +
    w 3 * ((2610600 : ℤ) : ℝ) +
    w 4 * ((2610600 : ℤ) : ℝ) +
    w 5 * ((2610600 : ℤ) : ℝ) +
    w 6 * ((2602270 : ℤ) : ℝ) +
    w 7 * ((2602270 : ℤ) : ℝ) +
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
  unfold charge at hle ⊢
  linarith only [hq,hle]

def far3 : Receipt where
  rows := [
    (1,![496,-3,422,-35,-446,10,363]),
    (1,![0,496,-102,455,176,-380,304]),
    (1,![0,0,240,-169,76,-288,121]),
    (1,![0,0,0,99,-27,30,16]),
    (1,![0,0,0,0,100,-77,8]),
    (1,![0,0,0,0,0,107,-36]),
    (1,![0,0,0,0,0,0,75])]
  floor := ![652650,754444,652650,247655,652650,652650,754444,754444,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far3_valid : far3.Valid := by decide +kernel

theorem Expansion.far3_bound (h : Expansion x w) (hle : 5 * w 3 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far3_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((754444 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((247655 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((754444 : ℤ) : ℝ) +
    w 7 * ((754444 : ℤ) : ℝ) +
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
  unfold charge at hle ⊢
  linarith only [hq,hle]

def far4 : Receipt where
  rows := [
    (1,![499,-6,462,-10,-399,-164,404]),
    (1,![0,499,-145,324,142,-414,262]),
    (1,![0,0,117,-336,220,-195,-96]),
    (1,![0,0,0,173,-133,86,70]),
    (1,![0,0,0,0,59,-27,-10]),
    (1,![0,0,0,0,0,60,-15]),
    (1,![0,0,0,0,0,0,46])]
  floor := ![652650,654652,652650,652650,330815,652650,654652,654652,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far4_valid : far4.Valid := by decide +kernel

theorem Expansion.far4_bound (h : Expansion x w) (hle : 5 * w 4 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far4_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((654652 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((330815 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((654652 : ℤ) : ℝ) +
    w 7 * ((654652 : ℤ) : ℝ) +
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
  unfold charge at hle ⊢
  linarith only [hq,hle]

def far5 : Receipt where
  rows := [
    (1,![496,-4,444,-9,-422,34,360]),
    (1,![0,496,-177,378,103,-455,308]),
    (1,![0,0,132,-244,146,-123,-77]),
    (1,![0,0,0,209,-164,108,96]),
    (1,![0,0,0,0,99,-54,-19]),
    (1,![0,0,0,0,0,93,-20]),
    (1,![0,0,0,0,0,0,75])]
  floor := ![652650,756622,652650,652650,652650,245840,756622,756622,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far5_valid : far5.Valid := by decide +kernel

theorem Expansion.far5_bound (h : Expansion x w) (hle : 5 * w 5 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far5_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((756622 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((245840 : ℤ) : ℝ) +
    w 6 * ((756622 : ℤ) : ℝ) +
    w 7 * ((756622 : ℤ) : ℝ) +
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
  unfold charge at hle ⊢
  linarith only [hq,hle]

def far8 : Receipt where
  rows := [
    (1,![199,-85,180,-25,-179,25,123]),
    (1,![0,180,12,158,-12,-157,153]),
    (1,![0,0,84,-106,72,-110,6]),
    (1,![0,0,0,52,-36,23,19]),
    (1,![0,0,0,0,32,-17,-4]),
    (1,![0,0,0,0,0,35,-11]),
    (1,![0,0,0,0,0,0,26])]
  floor := ![104424,110170,104424,104424,104424,104424,110170,110170,48409]
  ceiling := ![40000,40000,40000,40000,40000,40000,40000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far8_valid : far8.Valid := by decide +kernel

theorem Expansion.far8_bound (h : Expansion x w) (hle : 5 * w 8 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far8_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((104424 : ℤ) : ℝ) +
    w 1 * ((110170 : ℤ) : ℝ) +
    w 2 * ((104424 : ℤ) : ℝ) +
    w 3 * ((104424 : ℤ) : ℝ) +
    w 4 * ((104424 : ℤ) : ℝ) +
    w 5 * ((104424 : ℤ) : ℝ) +
    w 6 * ((110170 : ℤ) : ℝ) +
    w 7 * ((110170 : ℤ) : ℝ) +
    w 8 * ((48409 : ℤ) : ℝ) ≤
    ((40000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  unfold charge at hle ⊢
  linarith only [hq,hle]

structure Rich (w : Fin 9 → ℝ) : Prop where
  g0 : 6 * charge w ≤ 5 * w 0
  g2 : 6 * charge w ≤ 5 * w 2
  g3 : 6 * charge w ≤ 5 * w 3
  g4 : 6 * charge w ≤ 5 * w 4
  g5 : 6 * charge w ≤ 5 * w 5
  g8 : 6 * charge w ≤ 5 * w 8

theorem Expansion.rich (h : Expansion x w) (ha : benchmark ≤ normSum x) : Rich w := by
  have hc := h.full_charge ha
  have hp : 0 ≤ charge w := add_nonneg (add_nonneg (h.pos 1) (h.pos 6)) (h.pos 7)
  constructor
  · exact le_of_not_gt fun e => (h.score hp hc (h.far0_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp hc (h.far2_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp hc (h.far3_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp hc (h.far4_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp hc (h.far5_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp hc (h.far8_bound e.le)).not_ge ha

end

end QubitSettings.Seven.Census.Thirteen.MarkedPair
