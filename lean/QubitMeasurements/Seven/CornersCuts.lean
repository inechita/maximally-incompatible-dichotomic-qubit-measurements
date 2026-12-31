import QubitMeasurements.Seven.CornersGram

/-! Each cut covers the branch in which a specified main weight is small. -/

namespace QubitSettings.Seven.Census.Fourteen.Corners

open Thirteen
open SixContacts A4
open Interpolation
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Fin 9 → ℝ}


def Pays (r : List (SixContacts.Row 7)) (j : Fin 9) : Prop :=
  (∀ i, entry r i i ≤ 100000000) ∧
    ∀ t, 261060000 * (multiplicity t : ℤ) ≤ price r t +
      (if t = j then 153680000 else 0)

instance (r : List (SixContacts.Row 7)) (j : Fin 9) :
    Decidable (Pays r j) := by unfold Pays; infer_instance

theorem Pays.bound {r : List (SixContacts.Row 7)} {j : Fin 9} (hr : Pays r j)
    (h : Expansion x w) :
    26106 * total w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * w j := by
  have ht : (∑ i, (entry r i i : ℝ) * ‖x i‖^2) ≤
      100000000 * ∑ i, ‖x i‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast hr.1 i
  have hs : 261060000 * total w ≤ (∑ t, w t * (price r t : ℝ)) + w j * 153680000 := by
    have hv (t) : 261060000 * (multiplicity t : ℝ) ≤ (price r t : ℝ) +
        (if t = j then (153680000 : ℝ) else 0) := by
      exact_mod_cast hr.2 t
    have he := Finset.sum_le_sum (s := Finset.univ)
      (fun t _ => mul_le_mul_of_nonneg_left (hv t) (h.pos t).le)
    simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] at he
    rw [total,Finset.mul_sum]
    refine le_trans (le_of_eq ?_) he
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  linarith only [ht,hs,h.cross_bound r]

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def cut1 : List (SixContacts.Row 7) := [
    (1,![9985,3318,6882,-5098,-6882,5098,5219]),
    (1,![0,9418,-5472,-3618,5472,3618,-4664]),
    (1,![0,0,4731,-23,-61,-7643,4990]),
    (1,![0,0,0,7786,-4644,-18,5001]),
    (1,![0,0,0,0,901,-737,-85]),
    (1,![0,0,0,0,0,1292,-508]),
    (1,![0,0,0,0,0,0,737])]

theorem cut1_valid : Pays cut1 1 := by decide +kernel

def cut3 : List (SixContacts.Row 7) := [
    (1,![9985,5011,6724,-4663,-5174,2571,7424]),
    (1,![0,8636,-6830,-1755,6578,5388,-3038]),
    (1,![0,0,2799,-730,271,-7600,2443]),
    (1,![0,0,0,8622,-5357,43,5340]),
    (1,![0,0,0,0,942,-1340,-16]),
    (1,![0,0,0,0,0,2120,-583]),
    (1,![0,0,0,0,0,0,729])]

theorem cut3_valid : Pays cut3 3 := by decide +kernel

def cut4 : List (SixContacts.Row 7) := [
    (1,![9985,5108,6490,-4830,-6053,6717,7143]),
    (1,![0,8579,-7291,-1194,5982,5236,-2875]),
    (1,![0,0,2102,722,-694,-4649,2551]),
    (1,![0,0,0,8627,-5091,-134,5746]),
    (1,![0,0,0,0,943,-1309,-45]),
    (1,![0,0,0,0,0,1957,-555]),
    (1,![0,0,0,0,0,0,756])]

theorem cut4_valid : Pays cut4 4 := by decide +kernel

def cut5 : List (SixContacts.Row 7) := [
    (1,![9985,5108,6052,-6716,-6490,4831,7143]),
    (1,![0,8579,-5982,-5236,7291,1194,-2875]),
    (1,![0,0,5224,511,-279,-8503,5947]),
    (1,![0,0,0,5187,-1857,-30,2046]),
    (1,![0,0,0,0,946,-966,101]),
    (1,![0,0,0,0,0,1305,-523]),
    (1,![0,0,0,0,0,0,756])]

theorem cut5_valid : Pays cut5 5 := by decide +kernel

def cut6 : List (SixContacts.Row 7) := [
    (1,![9985,5011,5174,-2571,-6725,4663,7424]),
    (1,![0,8636,-6578,-5388,6830,1755,-3038]),
    (1,![0,0,5446,-653,140,-8517,5134]),
    (1,![0,0,0,7977,-2656,46,2871]),
    (1,![0,0,0,0,874,-843,81]),
    (1,![0,0,0,0,0,1270,-466]),
    (1,![0,0,0,0,0,0,729])]

theorem cut6_valid : Pays cut6 6 := by decide +kernel

def cut7 : List (SixContacts.Row 7) := [
    (1,![9985,6471,6725,-3832,-6724,3831,7231]),
    (1,![0,7604,-5682,-4966,5687,4957,-6415]),
    (1,![0,0,4710,-6765,3929,-7627,651]),
    (1,![0,0,0,3820,-2431,528,2251]),
    (1,![0,0,0,0,894,-680,-125]),
    (1,![0,0,0,0,0,1238,-460]),
    (1,![0,0,0,0,0,0,736])]

theorem cut7_valid : Pays cut7 7 := by decide +kernel

end

end QubitSettings.Seven.Census.Fourteen.Corners
