import QubitMeasurements.Seven.NineExtraGram

/-! Each cut covers the branch in which a specified main weight is small. -/

namespace QubitSettings.Seven.Census.Thirteen.NineExtra

open SixContacts A4
open Interpolation
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Fin 14 → ℝ}

def Pays (r : List (SixContacts.Row 7)) (j : Fin 14) : Prop :=
  (∀ i, entry r i i ≤ 100000000) ∧
    ∀ t, 261060000 * (multiplicity t : ℤ) ≤ price r t +
      (if t = j then 153680000 else 0)

instance (r : List (SixContacts.Row 7)) (j : Fin 14) :
    Decidable (Pays r j) := by unfold Pays; infer_instance

theorem Pays.bound {r : List (SixContacts.Row 7)} {j : Fin 14} (hr : Pays r j)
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
      (fun t _ => mul_le_mul_of_nonneg_left (hv t) (h.pos t))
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
    (1,![9995,4210,4957,-4088,-5945,4108,6057]),
    (1,![0,9065,-6691,-3607,7005,3575,-7946]),
    (1,![0,0,5527,-8377,3937,-8381,-271]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0])]

theorem cut1_valid : Pays cut1 1 := by decide +kernel

def cut3 : List (SixContacts.Row 7) := [
    (1,![9995,5308,6017,-4233,-4741,1572,8079]),
    (1,![0,8469,-7542,-2067,7097,6876,-4882]),
    (1,![0,0,2610,-8815,5202,-7082,-3286]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0])]

theorem cut3_valid : Pays cut3 3 := by decide +kernel

def cut4 : List (SixContacts.Row 7) := [
    (1,![9995,5061,5456,-3704,-6111,5121,7980]),
    (1,![0,8619,-8004,-336,6058,6562,-4501]),
    (1,![0,0,2465,-9277,5085,-5532,-3996]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0])]

def cut5 : List (SixContacts.Row 7) := [
    (1,![9995,6260,3359,-4762,-6176,5555,7457]),
    (1,![0,7792,-8511,-68,7194,5475,-6652]),
    (1,![0,0,4022,-8787,3164,-6250,213]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0])]

theorem cut5_valid : Pays cut5 5 := by decide +kernel

def cut6 : List (SixContacts.Row 7) := [
    (1,![9995,5773,2225,-1695,-5486,4344,7682]),
    (1,![0,8159,-6895,-5938,8125,818,-5632]),
    (1,![0,0,6885,-7859,1946,-8964,3029]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0])]

theorem cut6_valid : Pays cut6 6 := by decide +kernel

def cut7 : List (SixContacts.Row 7) := [
    (1,![9995,7098,5066,-3749,-6214,4195,6687]),
    (1,![0,7037,-7239,-2065,5645,5881,-7228]),
    (1,![0,0,4673,-9032,5424,-6907,-1717]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0]),
    (1,![0,0,0,0,0,0,0])]

theorem cut7_valid : Pays cut7 7 := by decide +kernel

/-- The ordinary pool controls the five other weights first. For row 4,
a mixed comparison also uses the full high mass. -/
def rebate : Fin 14 → ℤ := ![46416000,0,46416000,0,115000000,0,0,0,46416000,46416000,46416000,0,0,0]

theorem cut4_valid :
    (∀ i, entry cut4 i i ≤ 100000000) ∧
    ∀ t, 261060000 * (multiplicity t : ℤ) ≤ price cut4 t + rebate t := by decide +kernel

theorem Expansion.mixed_cut (h : Expansion x w) (hw : 5 * w 4 ≤ 6 * high w) :
    26106 * total w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * (6 * high w / 5) := by
  have ht : (∑ i, (entry cut4 i i : ℝ) * ‖x i‖^2) ≤
      100000000 * ∑ i, ‖x i‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast cut4_valid.1 i
  have hs : 261060000 * total w ≤ (∑ t, w t * (price cut4 t : ℝ)) +
      ∑ t, w t * (rebate t : ℝ) := by
    rw [total,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← mul_add,mul_left_comm (261060000 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cut4_valid.2 t) (h.pos t)
  have hh : ∑ t, w t * (rebate t : ℝ) = 115000000 * w 4 + 46416000 * high w := by
    rw [sum14,high]
    simp only [rebate,Matrix.cons_val]
    norm_num
    ring
  linarith only [hs,ht,hh,hw,h.cross_bound cut4]

end

end QubitSettings.Seven.Census.Thirteen.NineExtra
