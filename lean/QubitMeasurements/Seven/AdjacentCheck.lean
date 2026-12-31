import QubitMeasurements.Seven.AdjacentFrame

/-! Integer sums of squares for far regions and the allocation alternatives. -/

namespace QubitSettings.Seven.Census.Fourteen.Adjacent

open Thirteen
open SixContacts A4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 8 → ℝ}

def crossEntry (l : List (SixContacts.Row 7)) (i j : Fin 7) (a : Fin 8) : ℤ :=
  if j = i then 0 else entry l i j * mixedTable a i j

def price (l : List (SixContacts.Row 7)) (a : Fin 8) : ℤ :=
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

theorem collect_price (l : List (SixContacts.Row 7)) (w : Fin 8 → ℝ) :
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


def Valid (l : List (SixContacts.Row 7)) (floor : Fin 8 → ℤ) : Prop :=
  (∀ a, 100000000 * floor a ≤ price l a) ∧ (∀ i, entry l i i ≤ 1000000000000)

instance (l : List (SixContacts.Row 7)) (floor : Fin 8 → ℤ) : Decidable (Valid l floor) := by
  unfold Valid
  infer_instance

theorem Expansion.receipt (h : Expansion x w) {l : List (SixContacts.Row 7)} {f : Fin 8 → ℤ}
    (hv : Valid l f) :
    (∑ a, w a * (f a : ℝ)) ≤ 10000 * ∑ i, ‖x i‖ ^ 2 := by
  have hh : (∑ a, w a * (100000000 * (f a : ℝ))) ≤ ∑ i, 1000000000000 * ‖x i‖^2 := by
    refine le_trans ?_ ((h.cross_bound l).trans ?_)
    · refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (h.pos a)
      exact_mod_cast hv.1 a
    · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast hv.2 i
  have e (i : Fin 8) : w i * (100000000 * (f i : ℝ)) = 100000000 * (w i * (f i : ℝ)) := by ring
  simp only [e, ← Finset.mul_sum] at hh
  linarith only [hh]

def pairFloor (a b i : Fin 8) : ℤ :=
  26105 - (if i = a then 15368 else 0) - (if i = b then 15368 else 0)

def farFloor (a : Fin 8) (k : ℤ) (i : Fin 8) : ℤ :=
  26105 - (if i = a then 20 * k else 0) -
    (if i = 6 then 15368 - 9 * k else 0) - (if i = 7 then 15368 - 22 * k else 0)

def Cut (x : Fin 7 → V3) (w : Fin 8 → ℝ) (r : ℝ) : Prop :=
  26105 * (∑ i, w i) ≤ 10000 * (∑ i, ‖x i‖ ^ 2) + 15368 * r

theorem Expansion.pair (h : Expansion x w) {l : List (SixContacts.Row 7)} {a b : Fin 8}
    (hv : Valid l (pairFloor a b)) : Cut x w (w a + w b) := by
  have he (i : Fin 8) : w i * (pairFloor a b i : ℝ) = w i * 26105 -
      (if i = a then w i * 15368 else 0) - (if i = b then w i * 15368 else 0) := by
    unfold pairFloor
    split_ifs <;> push_cast <;> ring
  have ht := h.receipt hv
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at ht
  rw [← Finset.sum_mul] at ht
  unfold Cut
  linarith only [ht]

theorem Expansion.far (h : Expansion x w) {l : List (SixContacts.Row 7)} {a : Fin 8} {k : ℤ}
    (hv : Valid l (farFloor a k)) (hk : 0 ≤ k) (hle : 20 * w a ≤ 9 * w 6 + 22 * w 7) :
    Cut x w (w 6 + w 7) := by
  have he (i : Fin 8) : w i * (farFloor a k i : ℝ) = w i * 26105 -
      (if i = a then w i * (20 * (k : ℝ)) else 0) -
      (if i = 6 then w i * (15368 - 9 * (k : ℝ)) else 0) -
      (if i = 7 then w i * (15368 - 22 * (k : ℝ)) else 0) := by
    unfold farFloor
    split_ifs <;> push_cast <;> ring
  have ht := h.receipt hv
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at ht
  rw [← Finset.sum_mul] at ht
  unfold Cut
  linarith only [ht,mul_le_mul_of_nonneg_left hle (show 0 ≤ (k : ℝ) by exact_mod_cast hk)]

end

end QubitSettings.Seven.Census.Fourteen.Adjacent
