import QubitMeasurements.Seven.MarkedPairLoss

/-! Each of the six main weights alone is already a sufficient frame loss. -/

namespace QubitSettings.Seven.Census.Thirteen.MarkedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

def cut0 : Receipt where
  rows := [
    (1,![499,-27,406,-29,-410,29,330]),
    (1,![0,498,-25,387,26,-389,371]),
    (1,![0,0,289,-307,275,-304,1]),
    (1,![0,0,0,62,-42,24,20]),
    (1,![0,0,0,0,57,-32,-6]),
    (1,![0,0,0,0,0,49,-13]),
    (1,![0,0,0,0,0,0,41])]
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
    (1,![497,5,375,195,-454,13,405]),
    (1,![0,497,-159,409,164,-308,244]),
    (1,![0,0,285,-188,89,-374,136]),
    (1,![0,0,0,84,-33,37,16]),
    (1,![0,0,0,0,76,-56,3]),
    (1,![0,0,0,0,0,91,-29]),
    (1,![0,0,0,0,0,0,60])]
  floor := ![652650,652650,268450,652650,652650,652650,652650,652650,652650]
  ceiling := ![250000,250000,250000,250000,250000,250000,250000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut2_valid : cut2.Valid := by decide +kernel

theorem Expansion.cut2_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 2 := by
  have hq := cut2_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((652650 : ℤ) : ℝ) +
    w 1 * ((652650 : ℤ) : ℝ) +
    w 2 * ((268450 : ℤ) : ℝ) +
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

def cut3 : Receipt where
  rows := [
    (1,![99,4,83,-12,-88,8,71]),
    (1,![0,99,-23,77,37,-64,55]),
    (1,![0,0,49,-18,4,-69,34]),
    (1,![0,0,0,59,-19,-2,18]),
    (1,![0,0,0,0,20,-16,1]),
    (1,![0,0,0,0,0,28,-9]),
    (1,![0,0,0,0,0,0,15])]
  floor := ![26106,26106,26106,10738,26106,26106,26106,26106,26106]
  ceiling := ![10000,10000,10000,10000,10000,10000,10000]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem cut3_valid : cut3.Valid := by decide +kernel

theorem Expansion.cut3_bound (h : Expansion x w) :
    13053 * mass w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w 3 := by
  have hq := cut3_valid.bound h
  rw [sum9,SplitPair.sum7] at hq
  change w 0 * ((26106 : ℤ) : ℝ) +
    w 1 * ((26106 : ℤ) : ℝ) +
    w 2 * ((26106 : ℤ) : ℝ) +
    w 3 * ((10738 : ℤ) : ℝ) +
    w 4 * ((26106 : ℤ) : ℝ) +
    w 5 * ((26106 : ℤ) : ℝ) +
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

def cut4 : Receipt where
  rows := [
    (1,![497,3,454,-13,-374,-195,403]),
    (1,![0,497,-164,307,159,-408,250]),
    (1,![0,0,122,-320,211,-162,-97]),
    (1,![0,0,0,226,-178,101,96]),
    (1,![0,0,0,0,78,-33,-14]),
    (1,![0,0,0,0,0,76,-19]),
    (1,![0,0,0,0,0,0,60])]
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
    (1,![99,4,87,-9,-82,14,71]),
    (1,![0,99,-37,64,23,-77,54]),
    (1,![0,0,29,-15,4,-44,10]),
    (1,![0,0,0,74,-47,5,38]),
    (1,![0,0,0,0,20,-19,-2]),
    (1,![0,0,0,0,0,38,-9]),
    (1,![0,0,0,0,0,0,16])]
  floor := ![26106,26106,26106,26106,26106,10738,26106,26106,26106]
  ceiling := ![10000,10000,10000,10000,10000,10000,10000]

set_option maxHeartbeats 10000000 in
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

def cut8 : Receipt where
  rows := [
    (1,![198,-91,179,-31,-180,33,116]),
    (1,![0,177,22,151,-24,-154,155]),
    (1,![0,0,82,-103,56,-108,12]),
    (1,![0,0,0,71,-45,27,27]),
    (1,![0,0,0,0,36,-17,-5]),
    (1,![0,0,0,0,0,44,-15]),
    (1,![0,0,0,0,0,0,31])]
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

set_option maxHeartbeats 2000000 in
theorem Expansion.full_charge (h : Expansion x w) (ha : benchmark ≤ normSum x) :
    charge w ≤ reserve w := by
  have h0 : reserve w < w 0 := lt_of_not_ge fun e => (h.score (h.pos 0) e h.cut0_bound).not_ge ha
  have h2 : reserve w < w 2 := lt_of_not_ge fun e => (h.score (h.pos 2) e h.cut2_bound).not_ge ha
  have h3 : reserve w < w 3 := lt_of_not_ge fun e => (h.score (h.pos 3) e h.cut3_bound).not_ge ha
  have h4 : reserve w < w 4 := lt_of_not_ge fun e => (h.score (h.pos 4) e h.cut4_bound).not_ge ha
  have h5 : reserve w < w 5 := lt_of_not_ge fun e => (h.score (h.pos 5) e h.cut5_bound).not_ge ha
  have h8 : reserve w < w 8 := lt_of_not_ge fun e => (h.score (h.pos 8) e h.cut8_bound).not_ge ha
  have hp (i j k) : 0 ≤ least w i j k := le_min (h.pos i) (le_min (h.pos j) (h.pos k))
  have a := hp 0 5 7
  have b := hp 1 2 8
  have c := hp 4 6 3
  unfold reserve at h0 h2 h3 h4 h5 h8 ⊢
  have h7 : least w 0 5 7 = w 7 := by
    rcases min_choice (w 0) (min (w 5) (w 7)) with e|e
    · change least w 0 5 7 = w 0 at e
      linarith only [e,h0,b,c]
    rcases min_choice (w 5) (w 7) with f|f
    · have he : least w 0 5 7 = w 5 := e.trans f
      linarith only [he,h5,b,c]
    exact e.trans f
  have h1 : least w 1 2 8 = w 1 := by
    rcases min_choice (w 1) (min (w 2) (w 8)) with e|e
    · exact e
    rcases min_choice (w 2) (w 8) with f|f
    · have he : least w 1 2 8 = w 2 := e.trans f
      linarith only [he,h2,a,c]
    have he : least w 1 2 8 = w 8 := e.trans f
    linarith only [he,h8,a,c]
  have h6 : least w 4 6 3 = w 6 := by
    rcases min_choice (w 4) (min (w 6) (w 3)) with e|e
    · change least w 4 6 3 = w 4 at e
      linarith only [e,h4,a,b]
    rcases min_choice (w 6) (w 3) with f|f
    · exact e.trans f
    have he : least w 4 6 3 = w 3 := e.trans f
    linarith only [he,h3,a,b]
  rw [h7,h1,h6,charge]
  exact le_of_eq (by ring)

end

end QubitSettings.Seven.Census.Thirteen.MarkedPair
