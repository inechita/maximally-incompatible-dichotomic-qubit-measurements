import QubitMeasurements.Seven.SplitGramChecker

/-! The first two trace certificates cover the small east component and the short C branch. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def Cap (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop :=
  13053 * (2*firstMass w + 2*lastMass w) ≤ 10000 * (∑ i, ‖x i‖^2)

theorem sum7 (f : Fin 7 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ,add_assoc]

def cut0 : Receipt where
  rows := [
    (1,![117570,11060,71310,-12067,-93469,11112,71930]),
    (1,![0,77559,-45894,92385,32969,-23640,32365]),
    (1,![0,0,52809,34845,-11183,-95607,60737]),
    (1,![0,0,0,9237,1681,-9037,5571]),
    (1,![0,0,0,0,5375,-622,-935]),
    (1,![0,0,0,0,0,8665,-3036]),
    (1,![0,0,0,0,0,0,5346])]
  floor := ![26106000000,26106000000,26106000000,13622759700,26106000000,26106000000,31723458135,31723458135,26106000000,39728759700]
  ceiling := ![13842453200,6157546800,10000000000,10000000000,10000000000,10000000000,10000000000]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem valid0 : cut0.Valid := by decide +kernel

theorem Expansion.cap0 (h : Expansion x w) (ha : ‖x 0‖^2 ≤ ‖x 1‖^2)
    (hb : 20 * east w ≤ 9 * (west w + loss w)) : Cap x w := by
  have hq := valid0.bound h
  rw [sum10,sum7] at hq
  change w 0 * ((26106000000 : ℤ) : ℝ) +
    w 1 * ((26106000000 : ℤ) : ℝ) +
    w 2 * ((26106000000 : ℤ) : ℝ) +
    w 3 * ((13622759700 : ℤ) : ℝ) +
    w 4 * ((26106000000 : ℤ) : ℝ) +
    w 5 * ((26106000000 : ℤ) : ℝ) +
    w 6 * ((31723458135 : ℤ) : ℝ) +
    w 7 * ((31723458135 : ℤ) : ℝ) +
    w 8 * ((26106000000 : ℤ) : ℝ) +
    w 9 * ((39728759700 : ℤ) : ℝ) ≤
    ((13842453200 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((6157546800 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  unfold Cap firstMass lastMass
  rw [sum7]
  simp only [axis,left,right,gap,loss,west,east] at *
  linarith only [hq,ha,hb]

def cut1 : Receipt where
  rows := [
    (1,![116965,983,102861,11849,-92981,-21716,88027]),
    (1,![0,78653,-54026,82455,28524,-22021,32908]),
    (1,![0,0,19885,39993,-18122,-26608,26115]),
    (1,![0,0,0,37354,-7209,-20394,17917]),
    (1,![0,0,0,0,9730,1543,-2426]),
    (1,![0,0,0,0,0,9414,-1761]),
    (1,![0,0,0,0,0,0,9502])]
  floor := ![35465656700,26106000000,26106000000,26106000000,12534497785,35465656700,26106000000,26106000000,26106000000,52212000000]
  ceiling := ![13746728300,6253271700,13960518600,10000000000,10000000000,2237383544,10000000000]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem valid1 : cut1.Valid := by decide +kernel

theorem Expansion.cap1 (h : Expansion x w) (ha : ‖x 0‖^2 ≤ ‖x 1‖^2)
    (hb : 29 * right w ≤ 20 * gap w)
    (hc : 25*‖x 2‖^2 ≤ 49*‖x 5‖^2) : Cap x w := by
  have hq := valid1.bound h
  rw [sum10,sum7] at hq
  change w 0 * ((35465656700 : ℤ) : ℝ) +
    w 1 * ((26106000000 : ℤ) : ℝ) +
    w 2 * ((26106000000 : ℤ) : ℝ) +
    w 3 * ((26106000000 : ℤ) : ℝ) +
    w 4 * ((12534497785 : ℤ) : ℝ) +
    w 5 * ((35465656700 : ℤ) : ℝ) +
    w 6 * ((26106000000 : ℤ) : ℝ) +
    w 7 * ((26106000000 : ℤ) : ℝ) +
    w 8 * ((26106000000 : ℤ) : ℝ) +
    w 9 * ((52212000000 : ℤ) : ℝ) ≤
    ((13746728300 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((6253271700 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((13960518600 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((2237383544 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  unfold Cap firstMass lastMass
  rw [sum7]
  simp only [axis,left,right,gap,loss,west,east] at *
  linarith only [hq,ha,hb,hc]

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
