import QubitMeasurements.Seven.SplitGramEnergy

/-! An integer certificate for linear inequalities in the seven squared lengths and the ten ray weights. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def crossEntry (l : List (SixContacts.Row 7)) (i j : Fin 7) (a : Fin 10) : ℤ :=
  if j = i then 0 else entry l i j * (factors a i * factors a j)

def price (l : List (SixContacts.Row 7)) (a : Fin 10) : ℤ :=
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

theorem collect_price (l : List (SixContacts.Row 7)) (w : Fin 10 → ℝ) :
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

structure Receipt where
  rows : List (SixContacts.Row 7)
  floor : Fin 10 → ℤ
  ceiling : Fin 7 → ℤ

def Receipt.Valid (r : Receipt) : Prop :=
  (∀ a, r.floor a ≤ price r.rows a) ∧ (∀ i, entry r.rows i i ≤ r.ceiling i)

instance (r : Receipt) : Decidable r.Valid := by unfold Receipt.Valid; infer_instance

theorem Receipt.Valid.bound {r : Receipt} (hr : r.Valid) (h : Expansion x w) :
    (∑ a, w a * (r.floor a : ℝ)) ≤ ∑ i, (r.ceiling i : ℝ) * ‖x i‖^2 := by
  refine le_trans ?_ ((h.cross_bound r.rows).trans ?_)
  · refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (h.pos a)
    exact_mod_cast hr.1 a
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast hr.2 i

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
