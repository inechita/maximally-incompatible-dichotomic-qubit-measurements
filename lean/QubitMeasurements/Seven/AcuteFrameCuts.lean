import QubitMeasurements.Seven.AcuteFrameLoss

/-! The six integer cuts test a minimum of the main coordinates. A tie at the auxiliary mass is included. -/

namespace QubitSettings.Seven.Census.Thirteen.AcuteFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def cut0 : Receipt where
  rows := [
    (1,![498,224,283,-154,-439,211,245]),
    (1,![0,445,-338,371,-36,143,88]),
    (1,![0,0,231,256,-218,-401,400]),
    (1,![0,0,0,142,-44,-123,118]),
    (1,![0,0,0,0,64,14,-32]),
    (1,![0,0,0,0,0,78,-30]),
    (1,![0,0,0,0,0,0,60])]
  floor := ![268450,652650,652650,652650,652650,652650,652650,652650,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut0_valid : cut0.Valid := by decide +kernel

theorem Expansion.cut0_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 0 := by
  have hq := cut0_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((268450 : ℤ) : ℝ) +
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
    ((250000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((250000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((250000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  linarith only [hq]

def cut2 : Receipt where
  rows := [
    (1,![198,84,80,6,-167,92,122]),
    (1,![0,180,-152,134,79,54,7]),
    (1,![0,0,100,127,-65,-153,145]),
    (1,![0,0,0,73,-4,-55,48]),
    (1,![0,0,0,0,33,-1,-11]),
    (1,![0,0,0,0,0,39,-11]),
    (1,![0,0,0,0,0,0,31])]
  floor := ![104424,104424,42952,104424,104424,104424,104424,104424,104424]
  ceiling := ![40000,40000,40000,40000,40000,40000,40000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut2_valid : cut2.Valid := by decide +kernel

theorem Expansion.cut2_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 2 := by
  have hq := cut2_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((104424 : ℤ) : ℝ) +
    w 1 * ((104424 : ℤ) : ℝ) +
    w 2 * ((42952 : ℤ) : ℝ) +
    w 3 * ((104424 : ℤ) : ℝ) +
    w 4 * ((104424 : ℤ) : ℝ) +
    w 5 * ((104424 : ℤ) : ℝ) +
    w 6 * ((104424 : ℤ) : ℝ) +
    w 7 * ((104424 : ℤ) : ℝ) +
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
  linarith only [hq]

def cut3 : Receipt where
  rows := [
    (1,![498,231,246,-186,-410,232,267]),
    (1,![0,441,-364,351,225,99,40]),
    (1,![0,0,234,262,-158,-402,397]),
    (1,![0,0,0,144,-2,-129,110]),
    (1,![0,0,0,0,62,12,-27]),
    (1,![0,0,0,0,0,75,-30]),
    (1,![0,0,0,0,0,0,62])]
  floor := ![652650,652650,652650,268450,652650,652650,652650,652650,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut3_valid : cut3.Valid := by decide +kernel

theorem Expansion.cut3_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 3 := by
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

def cut4 : Receipt where
  rows := [
    (1,![199,89,107,-64,-133,68,114]),
    (1,![0,178,-156,120,73,86,10]),
    (1,![0,0,62,117,-116,-145,142]),
    (1,![0,0,0,87,-49,-77,73]),
    (1,![0,0,0,0,29,12,-16]),
    (1,![0,0,0,0,0,28,-7]),
    (1,![0,0,0,0,0,0,24])]
  floor := ![104424,104424,104424,104424,42952,104424,104424,104424,104424]
  ceiling := ![40000,40000,40000,40000,40000,40000,40000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut4_valid : cut4.Valid := by decide +kernel

theorem Expansion.cut4_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 4 := by
  have hq := cut4_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((104424 : ℤ) : ℝ) +
    w 1 * ((104424 : ℤ) : ℝ) +
    w 2 * ((104424 : ℤ) : ℝ) +
    w 3 * ((104424 : ℤ) : ℝ) +
    w 4 * ((42952 : ℤ) : ℝ) +
    w 5 * ((104424 : ℤ) : ℝ) +
    w 6 * ((104424 : ℤ) : ℝ) +
    w 7 * ((104424 : ℤ) : ℝ) +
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
  linarith only [hq]

def cut5 : Receipt where
  rows := [
    (1,![198,67,124,-56,-152,117,117]),
    (1,![0,187,-142,115,61,43,43]),
    (1,![0,0,61,107,-94,-116,121]),
    (1,![0,0,0,108,-51,-95,88]),
    (1,![0,0,0,0,35,9,-17]),
    (1,![0,0,0,0,0,37,-7]),
    (1,![0,0,0,0,0,0,31])]
  floor := ![104424,104424,104424,104424,104424,42952,104424,104424,104424]
  ceiling := ![40000,40000,40000,40000,40000,40000,40000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut5_valid : cut5.Valid := by decide +kernel

theorem Expansion.cut5_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 5 := by
  have hq := cut5_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((104424 : ℤ) : ℝ) +
    w 1 * ((104424 : ℤ) : ℝ) +
    w 2 * ((104424 : ℤ) : ℝ) +
    w 3 * ((104424 : ℤ) : ℝ) +
    w 4 * ((104424 : ℤ) : ℝ) +
    w 5 * ((42952 : ℤ) : ℝ) +
    w 6 * ((104424 : ℤ) : ℝ) +
    w 7 * ((104424 : ℤ) : ℝ) +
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
  linarith only [hq]

def cut8 : Receipt where
  rows := [
    (1,![198,37,116,-82,-159,105,79]),
    (1,![0,195,-142,96,25,105,-20]),
    (1,![0,0,77,127,-104,-114,162]),
    (1,![0,0,0,85,-37,-54,71]),
    (1,![0,0,0,0,35,4,-18]),
    (1,![0,0,0,0,0,36,-12]),
    (1,![0,0,0,0,0,0,32])]
  floor := ![104424,104424,104424,104424,104424,104424,104424,104424,42952]
  ceiling := ![40000,40000,40000,40000,40000,40000,40000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut8_valid : cut8.Valid := by decide +kernel

theorem Expansion.cut8_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 8 := by
  have hq := cut8_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((104424 : ℤ) : ℝ) +
    w 1 * ((104424 : ℤ) : ℝ) +
    w 2 * ((104424 : ℤ) : ℝ) +
    w 3 * ((104424 : ℤ) : ℝ) +
    w 4 * ((104424 : ℤ) : ℝ) +
    w 5 * ((104424 : ℤ) : ℝ) +
    w 6 * ((104424 : ℤ) : ℝ) +
    w 7 * ((104424 : ℤ) : ℝ) +
    w 8 * ((42952 : ℤ) : ℝ) ≤
    ((40000 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((40000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  rw [SplitPair.sum7,mass,sum9]
  linarith only [hq]

def core : Finset (Fin 9) := {0,2,3,4,5,8}

theorem Expansion.cut (h : Expansion x w) (j : Fin 9) (hj : j ∈ core) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w j := by
  simp only [core,Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.cut0_bound
  · exact h.cut2_bound
  · exact h.cut3_bound
  · exact h.cut4_bound
  · exact h.cut5_bound
  · exact h.cut8_bound

theorem Expansion.full_charge (h : Expansion x w) (ha : benchmark ≤ normSum x) :
    Floor w (charge w) := by
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image core w (by decide)
  have hl : Floor w (w j) :=
    ⟨hmin 0 (by decide),
     hmin 2 (by decide),
     hmin 3 (by decide),
     hmin 4 (by decide),
     hmin 5 (by decide),
     hmin 8 (by decide)⟩
  have hd : charge w < w j :=
    lt_of_not_ge fun he => (h.score (h.pos j) he hl (h.cut j hj)).not_ge ha
  exact ⟨hd.le.trans hl.m0,
         hd.le.trans hl.m2,
         hd.le.trans hl.m3,
         hd.le.trans hl.m4,
         hd.le.trans hl.m5,
         hd.le.trans hl.m8⟩

end

end QubitSettings.Seven.Census.Thirteen.AcuteFrame
