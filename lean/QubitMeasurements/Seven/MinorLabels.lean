import QubitMeasurements.Seven.MinorRank

/-!
# Prime labels for independent Gram entries

Each ray coefficient has its own label. The squared lengths have seven
further labels. Values may vanish or agree even when the labels differ.
-/

namespace QubitSettings.Seven.Census.Minor

structure Labels (n : ℕ) where
  ray : Fin n → ℕ
  diag : Fin 7 → ℕ

def Labels.Good {n : ℕ} (t : Labels n) : Prop :=
  (∀ i, Nat.Prime (t.ray i)) ∧ (∀ i, Nat.Prime (t.diag i)) ∧
  (∀ i j, t.ray i = t.ray j → i = j) ∧ (∀ i j, t.diag i = t.diag j → i = j) ∧
  (∀ i j, t.ray i ≠ t.diag j)

instance {n : ℕ} (t : Labels n) : Decidable t.Good := by
  unfold Labels.Good
  infer_instance

/-- Every nonnegative choice of ray and diagonal values extends to a
single nonnegative valuation on the labels. -/
theorem Labels.Good.assign {n : ℕ} {t : Labels n} (h : t.Good)
    (c : Fin n → ℝ) (d : Fin 7 → ℝ) (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) :
    ∃ v : ℕ → ℝ, (∀ k, 0 ≤ v k) ∧ (∀ i, v (t.ray i) = c i) ∧
      (∀ j, v (t.diag j) = d j) := by
  obtain ⟨_, _, hr, he, hne⟩ := h
  have hr' : Function.Injective t.ray := fun _ _ => hr _ _
  have he' : Function.Injective t.diag := fun _ _ => he _ _
  refine ⟨fun k => (∑ i, if t.ray i = k then c i else 0) +
    ∑ j, if t.diag j = k then d j else 0, ?_, ?_, ?_⟩
  · intro k
    exact add_nonneg (Finset.sum_nonneg fun i _ => ite_nonneg (hc i) le_rfl)
      (Finset.sum_nonneg fun j _ => ite_nonneg (hd j) le_rfl)
  · intro i
    have hn (j) := (hne i j).symm
    simp [hr'.eq_iff, hn]
  · intro j
    simp [he'.eq_iff, hne]

/-- The ray table uses its first n primes for n at most eight. -/
def labels (n : ℕ) : Labels n where
  ray i := ![2, 3, 5, 7, 11, 13, 17, 19] (Fin.ofNat 8 i.val)
  diag := ![23, 29, 31, 37, 41, 43, 47]

theorem good6 : (labels 6).Good := by decide +kernel

theorem good7 : (labels 7).Good := by decide +kernel

theorem good8 : (labels 8).Good := by decide +kernel

end QubitSettings.Seven.Census.Minor
