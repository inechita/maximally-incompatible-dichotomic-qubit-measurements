import QubitMeasurements.Seven.SplitGramCuts

/-! The other two trace certificates retain the positive missing-row correction. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def cut2 : Receipt where
  rows := [
    (1,![114874,1532,97845,4043,-94561,-10487,75408]),
    (1,![0,82097,-45637,87365,22273,-61913,50119]),
    (1,![0,0,28810,45066,-21889,-65339,40066]),
    (1,![0,0,0,17003,-2569,-19046,10702]),
    (1,![0,0,0,0,6747,1355,-1769]),
    (1,![0,0,0,0,0,9116,-2425]),
    (1,![0,0,0,0,0,0,6475])]
  floor := ![32328996000,26106000000,26106000000,26106000000,17082655800,32328996000,26106000000,44231133120,26106000000,52212000000]
  ceiling := ![13226867100,6773132900,12517379600,10000000000,10000000000,8690962608,10000000000]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem valid2 : cut2.Valid := by decide +kernel

theorem Expansion.cap2 (h : Expansion x w) (ha : ‖x 0‖^2 ≤ ‖x 1‖^2)
    (hb : 29 * right w ≤ 20 * gap w)
    (hc : 25*‖x 2‖^2 ≤ 13*‖x 5‖^2 + 180*loss w) : Cap x w := by
  have hq := valid2.bound h
  rw [sum10,sum7] at hq
  change w 0 * ((32328996000 : ℤ) : ℝ) +
    w 1 * ((26106000000 : ℤ) : ℝ) +
    w 2 * ((26106000000 : ℤ) : ℝ) +
    w 3 * ((26106000000 : ℤ) : ℝ) +
    w 4 * ((17082655800 : ℤ) : ℝ) +
    w 5 * ((32328996000 : ℤ) : ℝ) +
    w 6 * ((26106000000 : ℤ) : ℝ) +
    w 7 * ((44231133120 : ℤ) : ℝ) +
    w 8 * ((26106000000 : ℤ) : ℝ) +
    w 9 * ((52212000000 : ℤ) : ℝ) ≤
    ((13226867100 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((6773132900 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((12517379600 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((8690962608 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  unfold Cap firstMass lastMass
  rw [sum7]
  simp only [axis,left,right,gap,loss,west,east] at *
  linarith only [hq,ha,hb,hc]

def cut3 : Receipt where
  rows := [
    (1,![111791,3729,95765,-21,-95000,6862,62897]),
    (1,![0,85061,-40175,89910,12870,-111941,63880]),
    (1,![0,0,36250,33262,-22181,-81109,36427]),
    (1,![0,0,0,26136,-2955,-41890,17160]),
    (1,![0,0,0,0,13488,2953,-3446]),
    (1,![0,0,0,0,0,24819,-6051]),
    (1,![0,0,0,0,0,0,12909])]
  floor := ![28312033900,26106000000,26106000000,26106000000,22907250845,28312033900,26106000000,63498586560,26106000000,52212000000]
  ceiling := ![12623896100,7376103900,12225749200,10000000000,10000000000,21662925808,10000000000]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem valid3 : cut3.Valid := by decide +kernel

theorem Expansion.cap3 (h : Expansion x w) (ha : ‖x 0‖^2 ≤ ‖x 1‖^2)
    (hb : 29 * right w ≤ 20 * gap w)
    (hc : 25*‖x 2‖^2 + 131*‖x 5‖^2 ≤ 420*loss w) : Cap x w := by
  have hq := valid3.bound h
  rw [sum10,sum7] at hq
  change w 0 * ((28312033900 : ℤ) : ℝ) +
    w 1 * ((26106000000 : ℤ) : ℝ) +
    w 2 * ((26106000000 : ℤ) : ℝ) +
    w 3 * ((26106000000 : ℤ) : ℝ) +
    w 4 * ((22907250845 : ℤ) : ℝ) +
    w 5 * ((28312033900 : ℤ) : ℝ) +
    w 6 * ((26106000000 : ℤ) : ℝ) +
    w 7 * ((63498586560 : ℤ) : ℝ) +
    w 8 * ((26106000000 : ℤ) : ℝ) +
    w 9 * ((52212000000 : ℤ) : ℝ) ≤
    ((12623896100 : ℤ) : ℝ) * ‖x 0‖^2 +
    ((7376103900 : ℤ) : ℝ) * ‖x 1‖^2 +
    ((12225749200 : ℤ) : ℝ) * ‖x 2‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 3‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 4‖^2 +
    ((21662925808 : ℤ) : ℝ) * ‖x 5‖^2 +
    ((10000000000 : ℤ) : ℝ) * ‖x 6‖^2 at hq
  push_cast at hq
  unfold Cap firstMass lastMass
  rw [sum7]
  simp only [axis,left,right,gap,loss,west,east] at *
  linarith only [hq,ha,hb,hc]

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
