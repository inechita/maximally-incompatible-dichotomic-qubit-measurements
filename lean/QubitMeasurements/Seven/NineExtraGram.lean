import QubitMeasurements.Seven.CornersBound

/-! Use the Gram cone twice, first with physical vectors and then with scaled directions. -/

namespace QubitSettings.Seven.Census.Thirteen.NineExtra

open SixContacts A4
open Interpolation
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Fin 14 → ℝ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Common signed frame for five omission charts. Slot 8 has trace multiplicity
four and slot 12 has trace multiplicity two. Unused slots have zero coefficient. -/
def mixedTable : Fin 14 → Idx → Idx → ℤ :=
  ![Fourteen.Corners.mixedTable 0, Fourteen.Corners.mixedTable 1, Fourteen.Corners.mixedTable 2,
    Fourteen.Corners.mixedTable 3, Fourteen.Corners.mixedTable 4, Fourteen.Corners.mixedTable 5,
    Fourteen.Corners.mixedTable 6, Fourteen.Corners.mixedTable 7, Fourteen.Corners.mixedTable 8,
    ![
      ![0,0,0,0,0,0,0],
      ![0,0,-1,0,0,1,0],
      ![0,-1,0,0,0,-1,0],
      ![0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0],
      ![0,1,-1,0,0,0,0],
      ![0,0,0,0,0,0,0]],
    ![
      ![0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0],
      ![0,0,0,-1,0,-1,0],
      ![0,0,-1,0,0,1,0],
      ![0,0,0,0,0,0,0],
      ![0,0,-1,1,0,0,0],
      ![0,0,0,0,0,0,0]],
    ![
      ![0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0],
      ![0,0,0,0,-1,0,1],
      ![0,0,0,0,0,0,0],
      ![0,0,-1,0,0,0,-1],
      ![0,0,0,0,0,0,0],
      ![0,0,1,0,-1,0,0]],
    ![
      ![0,1,0,0,-1,1,1],
      ![1,0,0,0,-1,1,1],
      ![0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0],
      ![-1,-1,0,0,0,-1,-1],
      ![1,1,0,0,-1,0,1],
      ![1,1,0,0,-1,1,0]],
    ![
      ![0,0,1,0,-1,0,0],
      ![0,0,0,0,0,0,0],
      ![1,0,0,0,-1,0,0],
      ![0,0,0,0,0,0,0],
      ![-1,0,-1,0,0,0,0],
      ![0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0]]]

def multiplicity : Fin 14 → ℕ := ![1,1,1,1,1,1,1,1,4,1,1,1,2,1]

def total (w : Fin 14 → ℝ) := ∑ a, w a * (multiplicity a : ℝ)

def high (w : Fin 14 → ℝ) := w 0 + w 2 + w 8 + w 9 + w 10

theorem sum14 (f : Fin 14 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 +
      f 11 + f 12 + f 13 := by
  simp [Fin.sum_univ_succ,add_assoc]

structure Expansion (x : Idx → V3) (w : Fin 14 → ℝ) : Prop where
  pos : ∀ a, 0 ≤ w a
  special : 0 < w 2
  trace : (∑ i, ‖x i‖ ^ 2) + 2 * total w = 1
  offdiag : ∀ {i j : Idx}, i ≠ j → inner ℝ (x i) (x j) =
    -∑ a, w a * (mixedTable a i j : ℝ)

def q (u : Idx → V3) (a : Fin 14) : ℝ :=
  ∑ i, ∑ j, (mixedTable a i j : ℝ) * inner ℝ (u i) (u j)

def correction (w : Fin 14 → ℝ) (i j : Idx) := ∑ a, w a * (mixedTable a i j : ℝ)

theorem diagonal : ∀ a i, mixedTable a i i = 0 := by decide +kernel

theorem collect (w : Fin 14 → ℝ) (u : Idx → V3) :
    (∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j)) = ∑ a, w a * q u a := by
  simp only [correction,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 7)) (t := Finset.univ (α := Fin 14))]
  simp only [q,Finset.mul_sum,mul_assoc]

structure Payment where
  den : ℤ
  rows : List (SixContacts.Row 7)

def Payment.Valid (p : Payment) (l : Fin 14 → ℤ) (sz : Idx → ℤ) (z : ℤ) : Prop :=
  0 < p.den ∧
  (∀ i j, i ≠ j → entry p.rows i j = p.den * ∑ a, l a * mixedTable a i j) ∧
  ∑ i, entry p.rows i i * sz i ≤ p.den * z

instance (p : Payment) (l : Fin 14 → ℤ) (sz : Idx → ℤ) (z : ℤ) :
    Decidable (p.Valid l sz z) := by unfold Payment.Valid; infer_instance

theorem Payment.bound {p : Payment} {l : Fin 14 → ℤ} {sz : Idx → ℤ} {z : ℤ}
    (hp : p.Valid l sz z) {u : Idx → V3} (hu : ∀ i, ‖u i‖^2 = (sz i : ℝ)) :
    0 ≤ (z : ℝ) + ∑ a, (l a : ℝ) * q u a := by
  have hd : 0 < (p.den : ℝ) := by exact_mod_cast hp.1
  have hh : ∑ i, (entry p.rows i i : ℝ) * (sz i : ℝ) ≤ (p.den : ℝ) * z := by
    exact_mod_cast hp.2.2
  have he (i j : Idx) :
      (entry p.rows i j : ℝ) * inner ℝ (u i) (u j) =
      (if j = i then (entry p.rows i i : ℝ) * (sz i : ℝ) else 0) +
        (p.den : ℝ) * (correction (fun a => l a) i j * inner ℝ (u i) (u j)) := by
    by_cases h : j = i
    · subst j
      simp [correction,diagonal,hu]
    · rw [if_neg h,hp.2.1 i j (Ne.symm h),zero_add]
      push_cast
      simp only [correction,mul_assoc]
  have hb := entry_nonneg p.rows u
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Finset.mul_sum] at hb
  rw [collect] at hb
  apply nonneg_of_mul_nonneg_right _ hd
  rw [mul_add]
  linarith only [hb,hh]

def crossEntry (l : List (SixContacts.Row 7)) (i j : Fin 7) (a : Fin 14) : ℤ :=
  if j = i then 0 else entry l i j * mixedTable a i j

def price (l : List (SixContacts.Row 7)) (a : Fin 14) : ℤ :=
  ∑ i, ∑ j, crossEntry l i j a

theorem Expansion.quadratic_entry (h : Expansion x w)
    (l : List (SixContacts.Row 7)) (i j : Fin 7) :
    (entry l i j : ℝ) * inner ℝ (x i) (x j) =
      (if j = i then (entry l i i : ℝ) * ‖x i‖^2 else 0) -
      ∑ a, w a * (crossEntry l i j a : ℝ) := by
  by_cases he : j = i
  · subst j
    simp [crossEntry]
  rw [if_neg he,h.offdiag (Ne.symm he),zero_sub,mul_neg,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [crossEntry,if_neg he,Int.cast_mul]
  ring

theorem collect_price (l : List (SixContacts.Row 7)) (w : Fin 14 → ℝ) :
    (∑ i, ∑ j, ∑ a, w a * (crossEntry l i j a : ℝ)) =
      ∑ a, w a * (price l a : ℝ) := by
  have hin (i : Fin 7) :
      (∑ j, ∑ a, w a * (crossEntry l i j a : ℝ)) =
        ∑ a, w a * (∑ j, (crossEntry l i j a : ℝ)) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp_rw [hin]
  rw [Finset.sum_comm]
  simp only [price,Int.cast_sum,Finset.mul_sum]

theorem Expansion.cross_bound (h : Expansion x w) (l : List (SixContacts.Row 7)) :
    (∑ a, w a * (price l a : ℝ)) ≤ ∑ i, (entry l i i : ℝ) * ‖x i‖^2 := by
  have hp := entry_nonneg l x
  simp_rw [h.quadratic_entry,Finset.sum_sub_distrib] at hp
  rw [collect_price] at hp
  simpa using sub_nonneg.mp hp

end

end QubitSettings.Seven.Census.Thirteen.NineExtra
