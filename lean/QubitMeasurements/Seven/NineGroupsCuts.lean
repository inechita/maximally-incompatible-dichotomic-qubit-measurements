import QubitMeasurements.Seven.NineGroupsFrame

/-! The same Gram test pays the trace for every choice of three minima. -/

namespace QubitSettings.Seven.Census.Thirteen.NineGroups

open SixContacts A4 Interpolation
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {n : ℕ} {x : Idx → V3} {w : Fin n → ℝ}

variable (A : Data n)

def crossEntry (l : List (SixContacts.Row 7)) (i j : Fin 7) (a : Fin n) : ℤ :=
  if j = i then 0 else entry l i j * A.form a i j

def price (l : List (SixContacts.Row 7)) (a : Fin n) : ℤ :=
  ∑ i, ∑ j, crossEntry A l i j a

variable {A}

theorem Expansion.quadratic_entry (h : Expansion A x w)
    (l : List (SixContacts.Row 7)) (i j : Fin 7) :
    (entry l i j : ℝ) * inner ℝ (x i) (x j) =
      (if j = i then (entry l i i : ℝ) * ‖x i‖^2 else 0) -
      ∑ a, w a * (crossEntry A l i j a : ℝ) := by
  by_cases he : j = i
  · subst j
    simp [crossEntry]
  rw [if_neg he,h.offdiag (Ne.symm he),zero_sub,mul_neg,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [crossEntry,if_neg he,Int.cast_mul]
  ring

theorem collect_price (l : List (SixContacts.Row 7)) (w : Fin n → ℝ) :
    (∑ i, ∑ j, ∑ a, w a * (crossEntry A l i j a : ℝ)) =
      ∑ a, w a * (price A l a : ℝ) := by
  have hin (i : Fin 7) :
      (∑ j, ∑ a, w a * (crossEntry A l i j a : ℝ)) =
        ∑ a, w a * (∑ j, (crossEntry A l i j a : ℝ)) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp_rw [hin]
  rw [Finset.sum_comm]
  simp only [price,Int.cast_sum,Finset.mul_sum]

theorem Expansion.cross_bound (h : Expansion A x w) (l : List (SixContacts.Row 7)) :
    (∑ a, w a * (price A l a : ℝ)) ≤ ∑ i, (entry l i i : ℝ) * ‖x i‖^2 := by
  have hp := entry_nonneg l x
  simp_rw [h.quadratic_entry,Finset.sum_sub_distrib] at hp
  rw [collect_price] at hp
  simpa using sub_nonneg.mp hp

def Cut (A : Data n) (r : List (Row 7)) (i j k : Fin n) : Prop :=
  (∀ l, entry r l l ≤ 100000000) ∧
  ∀ t, 261060000 * (A.mass t : ℤ) ≤ price A r t + 153680000 *
    (A.credit t + (if t = i then 1 else 0) +
      (if t = j then 1 else 0) + (if t = k then 1 else 0))

instance (A : Data n) (r : List (Row 7)) (i j k : Fin n) :
    Decidable (Cut A r i j k) := by unfold Cut; infer_instance

def fees (A : Data n) (w : Fin n → ℝ) := ∑ t, w t * (A.credit t : ℝ)

theorem cut_bound {r : List (Row 7)} {i j k : Fin n} (hr : Cut A r i j k)
    (h : Expansion A x w) :
    26106 * total A w ≤ 10000 * (∑ l, ‖x l‖^2) + 15368 * (fees A w + w i + w j + w k) := by
  have ht : (∑ l, (entry r l l : ℝ) * ‖x l‖^2) ≤
      100000000 * ∑ l, ‖x l‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast hr.1 l
  have hv (t) : 261060000 * (A.mass t : ℝ) ≤ (price A r t : ℝ) + 153680000 *
      ((A.credit t : ℝ) + (if t = i then 1 else 0) +
        (if t = j then 1 else 0) + (if t = k then 1 else 0)) := by
    exact_mod_cast hr.2 t
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_left (hv t) (h.pos t))
  simp only [mul_left_comm (w _) 261060000,mul_left_comm (w _) 153680000,
    mul_add,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,← Finset.mul_sum] at hs
  unfold total fees
  linarith only [hs,ht,h.cross_bound r]

end

end QubitSettings.Seven.Census.Thirteen.NineGroups
