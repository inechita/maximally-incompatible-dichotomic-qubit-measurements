import QubitMeasurements.Seven.CornersGrants
import QubitMeasurements.Seven.CornersCuts

/-! Pooling the three excess rays against the least of the six main coefficients. -/

namespace QubitSettings.Seven.Census.Fourteen.Corners

open Thirteen
open Thirteen.MarkedPair (sum9)
open SixContacts A4
open Interpolation
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Fin 9 → ℝ}


def core : Finset (Fin 9) := {1,3,4,5,6,7}
def high (w : Fin 9 → ℝ) := w 0 + w 2 + w 8
def main (v : Fin 9 → ℝ) := v 1 + v 3 + v 4 + v 5 + v 6 + v 7

def UnitPrice (v : Fin 9 → ℝ) : Prop :=
  (∀ j ∈ core, 0 ≤ v j) ∧
  (∀ j ∈ ({0,2,8} : Finset (Fin 9)), 0 ≤ v j ∧ 2 ≤ 5 * v j + 6 * main v)

def ScaledPrice (v : Fin 9 → ℝ) : Prop :=
  (∀ j ∈ core, 0 ≤ v j) ∧
  (∀ j ∈ ({0,2,8} : Finset (Fin 9)), 0 ≤ 5 * v j + 6 * main v)

def ordinary (u : Idx → V3) (j : Fin 9) := q u j + 3 * (multiplicity j : ℝ)

def bodyWeight : Fin 9 → ℕ := ![0,1,0,1,1,1,1,1,2]

def premium (u : Idx → V3) (j : Fin 9) :=
  4*q (scaled u) j + 37*(multiplicity j : ℝ) + 3*(bodyWeight j : ℝ)

set_option maxHeartbeats 2000000

theorem ordinary_paid {u : Idx → V3} (hu : Directions x u) :
    UnitPrice (ordinary u) := by
  have sz : ∀ i, ‖u i‖^2 = ((![1,1,1,1,1,1,1] i : ℤ) : ℝ) := by
    intro i
    rw [hu.unit]
    fin_cases i <;> norm_num
  constructor
  · intro j hj
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · have h := Payment.bound plain1_valid sz
      simp only [sum9,ordinary,multiplicity,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound plain3_valid sz
      simp only [sum9,ordinary,multiplicity,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound plain4_valid sz
      simp only [sum9,ordinary,multiplicity,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound plain5_valid sz
      simp only [sum9,ordinary,multiplicity,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound plain6_valid sz
      simp only [sum9,ordinary,multiplicity,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound plain7_valid sz
      simp only [sum9,ordinary,multiplicity,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · have h := Payment.bound plain0_valid sz
      have g := Payment.bound loss0_valid sz
      simp only [sum9,main,ordinary,multiplicity,Matrix.cons_val] at h g ⊢
      norm_num at h g ⊢
      constructor <;> linarith only [h,g]
    · have h := Payment.bound plain2_valid sz
      have g := Payment.bound loss2_valid sz
      simp only [sum9,main,ordinary,multiplicity,Matrix.cons_val] at h g ⊢
      norm_num at h g ⊢
      constructor <;> linarith only [h,g]
    · have h := Payment.bound plain8_valid sz
      have g := Payment.bound loss8_valid sz
      simp only [sum9,main,ordinary,multiplicity,Matrix.cons_val] at h g ⊢
      norm_num at h g ⊢
      constructor <;> linarith only [h,g]

theorem premium_paid {u : Idx → V3} (hu : Directions x u) :
    ScaledPrice (premium u) := by
  have sz := scaled_unit hu
  constructor
  · intro j hj
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · have h := Payment.bound base1_valid sz
      simp only [sum9,premium,multiplicity,bodyWeight,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound base3_valid sz
      simp only [sum9,premium,multiplicity,bodyWeight,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound base4_valid sz
      simp only [sum9,premium,multiplicity,bodyWeight,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound base5_valid sz
      simp only [sum9,premium,multiplicity,bodyWeight,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound base6_valid sz
      simp only [sum9,premium,multiplicity,bodyWeight,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound base7_valid sz
      simp only [sum9,premium,multiplicity,bodyWeight,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · have h := Payment.bound scaled0_valid sz
      simp only [sum9,main,premium,multiplicity,bodyWeight,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound scaled2_valid sz
      simp only [sum9,main,premium,multiplicity,bodyWeight,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]
    · have h := Payment.bound scaled8_valid sz
      simp only [sum9,main,premium,multiplicity,bodyWeight,Matrix.cons_val] at h ⊢
      norm_num at h ⊢
      linarith only [h]

theorem pool {v : Fin 9 → ℝ} (hv : ∀ j ∈ core, 0 ≤ v j) {r : ℝ}
    (hw : ∀ j ∈ core, r ≤ w j) :
    r * main v + w 0*v 0 + w 2*v 2 + w 8*v 8 ≤ ∑ j, w j*v j := by
  rw [sum9,main]
  have h j (hj : j ∈ core) := mul_le_mul_of_nonneg_right (hw j hj) (hv j hj)
  linarith only [h 1 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

theorem Expansion.first (h : Expansion x w) {v : Fin 9 → ℝ} (hv : UnitPrice v)
    {r : ℝ} (hr : 0 ≤ r) (hw : ∀ j ∈ core, r ≤ w j) (hd : 5*r ≤ 6*high w) :
    r ≤ 3 * ∑ j, w j*v j := by
  have hp := pool hv.1 hw
  have e j (hj : j ∈ ({0,2,8} : Finset (Fin 9))) :=
    mul_le_mul_of_nonneg_left (hv.2 j hj).2 (h.pos j).le
  rcases le_total 1 (3*main v) with h1|h1
  · have ht j (hj : j ∈ ({0,2,8} : Finset (Fin 9))) :=
      mul_nonneg (h.pos j).le (hv.2 j hj).1
    linarith only [hp,mul_le_mul_of_nonneg_left h1
      hr,ht 0 (by decide),
      ht 2 (by decide),ht 8 (by decide)]
  · unfold high at hd
    linarith only [hp,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr h1),
      e 0 (by decide),e 2 (by decide),e 8 (by decide)]

theorem Expansion.second (h : Expansion x w) {v : Fin 9 → ℝ} (hv : ScaledPrice v)
    (hw : ∀ j ∈ core, 6*high w ≤ 5*w j) : 0 ≤ ∑ j, w j*v j := by
  have hp := pool hv.1 (w := w) (r := 6*high w/5)
    (fun j hj => by linarith only [hw j hj])
  have e j (hj : j ∈ ({0,2,8} : Finset (Fin 9))) :=
    mul_nonneg (h.pos j).le (hv.2 j hj)
  unfold high at hp
  linarith only [hp,e 0 (by decide),e 2 (by decide),e 8 (by decide)]

end

end QubitSettings.Seven.Census.Fourteen.Corners
