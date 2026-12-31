import QubitMeasurements.Seven.SharedPairCuts

/-! A second set of cuts forces all six weights above the level required by the weighted bound. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def far0 : Receipt where
  rows := [
    (1,![498,122,326,-167,-446,208,278]),
    (1,![0,483,-223,410,-75,-10,194]),
    (1,![0,0,304,214,-203,-442,358]),
    (1,![0,0,0,81,-14,-71,49]),
    (1,![0,0,0,0,51,6,-21]),
    (1,![0,0,0,0,0,68,-21]),
    (1,![0,0,0,0,0,0,48])]
  floor := ![333310,651658,652650,652650,652650,652650,651658,651658,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far0_valid : far0.Valid := by decide +kernel

theorem Expansion.far0_bound (h : Expansion x w) (hle : 5 * w 0 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far0_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((333310 : ℤ) : ℝ) +
    w 1 * ((651658 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((651658 : ℤ) : ℝ) +
    w 7 * ((651658 : ℤ) : ℝ) +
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
    (1,![498,167,225,-72,-420,235,305]),
    (1,![0,470,-333,352,150,33,86]),
    (1,![0,0,295,332,-217,-427,377]),
    (1,![0,0,0,96,-10,-77,56]),
    (1,![0,0,0,0,51,3,-19]),
    (1,![0,0,0,0,0,58,-14]),
    (1,![0,0,0,0,0,0,47])]
  floor := ![652650,613342,365240,652650,652650,652650,613342,613342,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far2_valid : far2.Valid := by decide +kernel

theorem Expansion.far2_bound (h : Expansion x w) (hle : 5 * w 2 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far2_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((613342 : ℤ) : ℝ) +
    w 2 * ((365240 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((652650 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((613342 : ℤ) : ℝ) +
    w 7 * ((613342 : ℤ) : ℝ) +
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
    (1,![199,48,117,-73,-175,72,122]),
    (1,![0,193,-103,160,61,-37,67]),
    (1,![0,0,124,83,-67,-174,137]),
    (1,![0,0,0,43,3,-39,24]),
    (1,![0,0,0,0,27,3,-9]),
    (1,![0,0,0,0,0,35,-11]),
    (1,![0,0,0,0,0,0,27])]
  floor := ![104424,111844,104424,47014,104424,104424,111844,111844,104424]
  ceiling := ![40000,40000,40000,40000,40000,40000,40000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far3_valid : far3.Valid := by decide +kernel

theorem Expansion.far3_bound (h : Expansion x w) (hle : 5 * w 3 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far3_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((104424 : ℤ) : ℝ) +
    w 1 * ((111844 : ℤ) : ℝ) +
    w 2 * ((104424 : ℤ) : ℝ) +
    w 3 * ((47014 : ℤ) : ℝ) +
    w 4 * ((104424 : ℤ) : ℝ) +
    w 5 * ((104424 : ℤ) : ℝ) +
    w 6 * ((111844 : ℤ) : ℝ) +
    w 7 * ((111844 : ℤ) : ℝ) +
    w 8 * ((104424 : ℤ) : ℝ) ≤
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

def far4 : Receipt where
  rows := [
    (1,![498,127,327,-162,-382,134,312]),
    (1,![0,482,-301,335,103,-4,142]),
    (1,![0,0,225,312,-294,-461,349]),
    (1,![0,0,0,115,-45,-116,76]),
    (1,![0,0,0,0,55,22,-25]),
    (1,![0,0,0,0,0,61,-15]),
    (1,![0,0,0,0,0,0,48])]
  floor := ![652650,653008,652650,652650,332185,652650,653008,653008,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far4_valid : far4.Valid := by decide +kernel

theorem Expansion.far4_bound (h : Expansion x w) (hle : 5 * w 4 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far4_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((653008 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((332185 : ℤ) : ℝ) +
    w 5 * ((652650 : ℤ) : ℝ) +
    w 6 * ((653008 : ℤ) : ℝ) +
    w 7 * ((653008 : ℤ) : ℝ) +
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
    (1,![198,41,125,-54,-154,109,118]),
    (1,![0,194,-128,146,33,-38,83]),
    (1,![0,0,85,99,-110,-137,120]),
    (1,![0,0,0,73,-33,-73,52]),
    (1,![0,0,0,0,37,11,-17]),
    (1,![0,0,0,0,0,40,-8]),
    (1,![0,0,0,0,0,0,32])]
  floor := ![104424,124894,104424,104424,104424,36139,124894,124894,104424]
  ceiling := ![40000,40000,40000,40000,40000,40000,40000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far5_valid : far5.Valid := by decide +kernel

theorem Expansion.far5_bound (h : Expansion x w) (hle : 5 * w 5 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far5_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((104424 : ℤ) : ℝ) +
    w 1 * ((124894 : ℤ) : ℝ) +
    w 2 * ((104424 : ℤ) : ℝ) +
    w 3 * ((104424 : ℤ) : ℝ) +
    w 4 * ((104424 : ℤ) : ℝ) +
    w 5 * ((36139 : ℤ) : ℝ) +
    w 6 * ((124894 : ℤ) : ℝ) +
    w 7 * ((124894 : ℤ) : ℝ) +
    w 8 * ((104424 : ℤ) : ℝ) ≤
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

def far8 : Receipt where
  rows := [
    (1,![198,-36,126,-85,-166,99,75]),
    (1,![0,195,-87,141,-29,0,69]),
    (1,![0,0,126,99,-97,-162,162]),
    (1,![0,0,0,49,-13,-37,33]),
    (1,![0,0,0,0,35,2,-15]),
    (1,![0,0,0,0,0,42,-14]),
    (1,![0,0,0,0,0,0,32])]
  floor := ![104424,124864,104424,104424,104424,104424,124864,124864,36164]
  ceiling := ![40000,40000,40000,40000,40000,40000,40000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem far8_valid : far8.Valid := by decide +kernel

theorem Expansion.far8_bound (h : Expansion x w) (hle : 5 * w 8 ≤ 6 * charge w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * charge w := by
  have hq := far8_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((104424 : ℤ) : ℝ) +
    w 1 * ((124864 : ℤ) : ℝ) +
    w 2 * ((104424 : ℤ) : ℝ) +
    w 3 * ((104424 : ℤ) : ℝ) +
    w 4 * ((104424 : ℤ) : ℝ) +
    w 5 * ((104424 : ℤ) : ℝ) +
    w 6 * ((124864 : ℤ) : ℝ) +
    w 7 * ((124864 : ℤ) : ℝ) +
    w 8 * ((36164 : ℤ) : ℝ) ≤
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
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far0_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far2_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far3_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far4_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far5_bound e.le)).not_ge ha
  · exact le_of_not_gt fun e => (h.score hp le_rfl hc (h.far8_bound e.le)).not_ge ha

end

end QubitSettings.Seven.Census.Thirteen.SharedPair
