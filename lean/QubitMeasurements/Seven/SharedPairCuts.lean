import QubitMeasurements.Seven.SharedPairLoss

/-! The six integer cuts test a minimum of the main coordinates. A tie at the auxiliary mass is included. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def cut0 : Receipt where
  rows := [
    (1,![497,116,319,-173,-441,208,272]),
    (1,![0,484,-206,418,-112,-36,213]),
    (1,![0,0,322,182,-189,-434,346]),
    (1,![0,0,0,98,-14,-82,55]),
    (1,![0,0,0,0,66,5,-26]),
    (1,![0,0,0,0,0,88,-27]),
    (1,![0,0,0,0,0,0,62])]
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
    (1,![199,80,47,-31,-154,110,108]),
    (1,![0,182,-142,147,67,2,34]),
    (1,![0,0,132,124,-104,-161,160]),
    (1,![0,0,0,42,-6,-30,25]),
    (1,![0,0,0,0,25,1,-10]),
    (1,![0,0,0,0,0,27,-7]),
    (1,![0,0,0,0,0,0,23])]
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
    (1,![496,101,339,-161,-445,149,324]),
    (1,![0,486,-220,394,163,-107,175]),
    (1,![0,0,288,212,-120,-430,313]),
    (1,![0,0,0,142,7,-122,72]),
    (1,![0,0,0,0,81,-8,-19]),
    (1,![0,0,0,0,0,111,-35]),
    (1,![0,0,0,0,0,0,77])]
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
    (1,![497,131,319,-167,-359,124,304]),
    (1,![0,480,-302,335,108,-25,149]),
    (1,![0,0,233,294,-312,-451,344]),
    (1,![0,0,0,144,-62,-145,95]),
    (1,![0,0,0,0,72,31,-34]),
    (1,![0,0,0,0,0,77,-18]),
    (1,![0,0,0,0,0,0,62])]
  floor := ![652650,652650,652650,652650,268450,652650,652650,652650,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut4_valid : cut4.Valid := by decide +kernel

theorem Expansion.cut4_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 4 := by
  have hq := cut4_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((652650 : ℤ) : ℝ) +
    w 2 * ((652650 : ℤ) : ℝ) +
    w 3 * ((652650 : ℤ) : ℝ) +
    w 4 * ((268450 : ℤ) : ℝ) +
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
    (1,![198,41,145,-47,-161,94,132]),
    (1,![0,194,-117,120,45,-3,66]),
    (1,![0,0,68,91,-76,-138,102]),
    (1,![0,0,0,120,-63,-62,74]),
    (1,![0,0,0,0,41,-30,-7]),
    (1,![0,0,0,0,0,82,-20]),
    (1,![0,0,0,0,0,0,33])]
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
    (1,![198,-6,138,-76,-168,90,92]),
    (1,![0,198,-98,110,-1,60,27]),
    (1,![0,0,104,108,-83,-153,157]),
    (1,![0,0,0,98,-51,-29,63]),
    (1,![0,0,0,0,40,-18,-9]),
    (1,![0,0,0,0,0,55,-19]),
    (1,![0,0,0,0,0,0,33])]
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

end QubitSettings.Seven.Census.Thirteen.SharedPair
