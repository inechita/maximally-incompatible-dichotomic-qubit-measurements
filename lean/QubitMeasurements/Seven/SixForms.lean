import QubitMeasurements.Seven.A4Exclude

/-!
# A scaled sum-of-squares certificate for the frame bound

The input matrix is a sum of nonnegative integer multiples of outer
products. The only scalar test on its diagonal compares the trace
with the value at the all-positive contact. The same test works on a
restricted sign cube, including rays which vanish on that cube.
-/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

abbrev Row (n : ℕ) := ℕ × (Fin n → ℤ)

def entry : List (Row n) → Fin n → Fin n → ℤ
  | [], _, _ => 0
  | (a,v) :: l, i, j => a * v i * v j + entry l i j

structure Form (n : ℕ) where
  den : ℕ
  rows : List (Row n)

def cheap (l : List (Row n)) : Prop :=
  3 * (∑ i, ∑ j, entry l i j) ≤ ∑ i, entry l i i

instance (l : List (Row n)) : Decidable (cheap l) := by unfold cheap; infer_instance

theorem entry_nonneg (l : List (Row n)) (u : Fin n → V3) :
    0 ≤ ∑ i, ∑ j, (entry l i j : ℝ) * inner ℝ (u i) (u j) := by
  induction l with
  | nil => simp [entry]
  | cons head l ih =>
    obtain ⟨a,v⟩ := head
    have h : 0 ≤ (a : ℝ) * ‖∑ i, (v i : ℝ) • u i‖ ^ 2 := by positivity
    rw [← real_inner_self_eq_norm_sq, sum_inner] at h
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum] at h
    simp only [entry, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul,
      Finset.sum_add_distrib, mul_assoc]
    exact add_nonneg (by simpa only [mul_left_comm] using h) ih

noncomputable section

open A4

def Bound (z : Fin n → V3) : Prop :=
  (∑ i, ‖z i‖ ^ 2) + 2 / 3 * (normSum z) ^ 2 ≤ 3

/-- A single corrected Gram matrix suffices. Its diagonal is free. -/
theorem corrected (z : Fin n → V3) (C : Fin n → Fin n → ℝ)
    (hplus : ‖∑ i, z i‖ ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → inner ℝ (z i) (z j) = -C i j)
    (hcost : 3 * (∑ i, ∑ j, C i j) ≤ ∑ i, C i i)
    (hpos : ∀ u : Fin n → V3, 0 ≤ ∑ i, ∑ j, C i j * inner ℝ (u i) (u j)) :
    Bound z := by
  have aux (H : Fin n → Fin n → ℝ) (h : ∀ i, H i i = 1) :
      (∑ i, ∑ j, inner ℝ (z i) (z j) * H i j) + (∑ i, ∑ j, C i j * H i j) =
        (∑ i, ‖z i‖ ^ 2) + ∑ i, C i i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp [h]
    · intro j _ hj
      simp [hoff _ _ hj.symm]
    · simp
  have ht := aux (fun _ _ => 1) (fun _ => rfl)
  rw [← real_inner_self_eq_norm_sq, sum_inner] at hplus
  simp only [inner_sum] at hplus
  simp only [mul_one, hplus] at ht
  obtain ⟨u, hu⟩ := directions_exist z
  have hf := aux (fun i j => inner ℝ (u i) (u j)) (fun i => by
    rw [real_inner_self_eq_norm_sq, hu.unit, one_pow])
  rw [frame_square hu] at hf
  have he := error_nonneg z u
  rw [trace_free hu] at he
  unfold Bound
  linarith only [he, ht, hf, hcost, hpos u]

variable {r : ℕ}

theorem weighted (z : Fin n → V3) (A : Fin r → Form n) (w : Fin r → ℝ)
    (hw : ∀ a, 0 ≤ w a) (ht : ∀ a, cheap (A a).rows)
    (hplus : ‖∑ i, z i‖ ^ 2 = 1)
    (hoff : ∀ i j, i ≠ j → inner ℝ (z i) (z j) =
      -∑ a, w a * (entry (A a).rows i j : ℝ)) : Bound z := by
  refine corrected z (fun i j => ∑ a, w a * (entry (A a).rows i j : ℝ)) hplus hoff ?_ ?_
  · have h (i : Fin n) : (∑ j, ∑ a, w a * (entry (A a).rows i j : ℝ)) =
        ∑ a, w a * ∑ j, (entry (A a).rows i j : ℝ) := by
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    simp_rw [h]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin n)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hw a)
    unfold cheap at ht
    exact_mod_cast ht a
  · intro u
    simp only [Finset.sum_mul, mul_assoc]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin n)) (t := Finset.univ (α := Fin r))]
    exact Finset.sum_nonneg fun a _ => by
      simpa only [Finset.mul_sum] using mul_nonneg (hw a) (entry_nonneg (A a).rows u)

end

end QubitSettings.Seven.Census.Thirteen.SixContacts
