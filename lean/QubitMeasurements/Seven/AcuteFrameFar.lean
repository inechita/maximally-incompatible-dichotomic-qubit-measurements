import QubitMeasurements.Seven.AcuteFrameCuts

/-! A second set of cuts forces all six weights above the level required by the weighted bound. -/

namespace QubitSettings.Seven.Census.Thirteen.AcuteFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def far0 : Receipt where
  rows := [
    (1,![499,192,318,-149,-447,204,281]),
    (1,![0,460,-314,356,-9,164,80]),
    (1,![0,0,222,294,-213,-408,390]),
    (1,![0,0,0,114,-32,-97,86]),
    (1,![0,0,0,0,50,8,-23]),
    (1,![0,0,0,0,0,61,-21]),
    (1,![0,0,0,0,0,0,47])]
  floor := ![356665,623632,652650,652650,652650,652650,623632,623632,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far0_valid : far0.Valid := by decide +kernel

theorem Expansion.far0_bound (h : Expansion x w) (hle : 5 * w 0 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far0_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((356665 : ℤ) : ℝ) +
    w 1 * ((623632 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((623632 : ℤ) : ℝ) +
    w 7 * ((623632 : ℤ) : ℝ) +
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
    (1,![497,212,203,-11,-420,234,301]),
    (1,![0,450,-389,335,189,141,19]),
    (1,![0,0,235,331,-174,-389,374]),
    (1,![0,0,0,158,-15,-124,107]),
    (1,![0,0,0,0,66,4,-25]),
    (1,![0,0,0,0,0,77,-22]),
    (1,![0,0,0,0,0,0,63])]
  floor := ![652650,667414,320180,652650,652650,652650,667414,667414,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far2_valid : far2.Valid := by decide +kernel

theorem Expansion.far2_bound (h : Expansion x w) (hle : 5 * w 2 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far2_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((667414 : ℤ) : ℝ) +
    w 2 * ((320180 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((667414 : ℤ) : ℝ) +
    w 7 * ((667414 : ℤ) : ℝ) +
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

def far3 : Receipt where
  rows := [
    (1,![499,199,280,-183,-428,222,302]),
    (1,![0,457,-346,329,191,130,39]),
    (1,![0,0,225,305,-162,-411,382]),
    (1,![0,0,0,117,-7,-100,81]),
    (1,![0,0,0,0,48,7,-20]),
    (1,![0,0,0,0,0,60,-20]),
    (1,![0,0,0,0,0,0,48])]
  floor := ![652650,624886,652650,355620,652650,652650,624886,624886,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far3_valid : far3.Valid := by decide +kernel

theorem Expansion.far3_bound (h : Expansion x w) (hle : 5 * w 3 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far3_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((624886 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((355620 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((624886 : ℤ) : ℝ) +
    w 7 * ((624886 : ℤ) : ℝ) +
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
    (1,![499,187,303,-157,-373,168,318]),
    (1,![0,462,-363,286,156,224,34]),
    (1,![0,0,159,339,-276,-384,358]),
    (1,![0,0,0,165,-77,-139,124]),
    (1,![0,0,0,0,53,20,-27]),
    (1,![0,0,0,0,0,55,-12]),
    (1,![0,0,0,0,0,0,46])]
  floor := ![652650,621874,652650,652650,358130,652650,621874,621874,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far4_valid : far4.Valid := by decide +kernel

theorem Expansion.far4_bound (h : Expansion x w) (hle : 5 * w 4 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far4_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((621874 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((358130 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((621874 : ℤ) : ℝ) +
    w 7 * ((621874 : ℤ) : ℝ) +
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
    (1,![497,174,305,-142,-388,286,289]),
    (1,![0,466,-363,295,150,118,101]),
    (1,![0,0,151,300,-244,-327,338]),
    (1,![0,0,0,224,-100,-198,185]),
    (1,![0,0,0,0,71,19,-36]),
    (1,![0,0,0,0,0,75,-15]),
    (1,![0,0,0,0,0,0,64])]
  floor := ![652650,664882,652650,652650,652650,322290,664882,664882,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far5_valid : far5.Valid := by decide +kernel

theorem Expansion.far5_bound (h : Expansion x w) (hle : 5 * w 5 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far5_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((664882 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((322290 : ℤ) : ℝ) +
    w 6 * ((664882 : ℤ) : ℝ) +
    w 7 * ((664882 : ℤ) : ℝ) +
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
    (1,![497,109,282,-202,-399,268,200]),
    (1,![0,485,-361,260,74,244,-30]),
    (1,![0,0,194,330,-269,-312,423]),
    (1,![0,0,0,172,-74,-115,147]),
    (1,![0,0,0,0,71,9,-37]),
    (1,![0,0,0,0,0,73,-23]),
    (1,![0,0,0,0,0,0,64])]
  floor := ![652650,667906,652650,652650,652650,652650,667906,667906,319770]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far8_valid : far8.Valid := by decide +kernel

theorem Expansion.far8_bound (h : Expansion x w) (hle : 5 * w 8 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far8_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((667906 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((667906 : ℤ) : ℝ) +
    w 7 * ((667906 : ℤ) : ℝ) +
    w 8 * ((319770 : ℤ) : ℝ) ≤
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
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far0_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far2_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far3_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far4_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far5_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far8_bound e.le)).not_ge ha

end

end QubitSettings.Seven.Census.Thirteen.AcuteFrame
