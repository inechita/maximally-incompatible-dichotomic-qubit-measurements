import QubitMeasurements.Basic

/-!
# Deletion and strict slack

The vector comparison in Proposition 2.1 of Amos J. Maley,
*Seven Binary Qubit Measurements: Exact White-Noise Threshold and Uniqueness*.
The smaller radius is applied to the actual tuple obtained by deleting a
column. The estimate is uniform over the entire feasible set.
-/

namespace QubitSettings.Seven

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {x : Fin (n + 1) → V}

/-- A signed sum after deletion is the midpoint of its two extensions. -/
lemma delete_cap_le (x : Fin (n + 1) → V) (j : Fin (n + 1)) :
    maxSignedSum (fun k : Fin n => x (j.succAbove k)) ≤ maxSignedSum x := by
  refine maxSignedSum_le_iff.mpr fun ε => ?_
  let z := ∑ k, ε k • x (j.succAbove k)
  have h (s : ℤˣ) : ‖s • x j + z‖ ≤ maxSignedSum x := by
    have hu := maxSignedSum_le_iff.mp (le_refl (maxSignedSum x)) (j.insertNth s ε)
    rw [Fin.sum_univ_succAbove _ j] at hu
    simpa [z] using hu
  have hp := h 1
  have hm := h (-1)
  simp only [Units.smul_def, Units.val_one, Units.val_neg, neg_smul, one_smul] at hp hm
  have h2 : ‖(2 : ℝ) • z‖ ≤ maxSignedSum x + maxSignedSum x := by
    rw [show (2 : ℝ) • z = (x j + z) + (-x j + z) by rw [two_smul]; abel]
    exact (norm_add_le _ _).trans (add_le_add hp hm)
  rw [norm_smul] at h2
  norm_num at h2
  change ‖z‖ ≤ maxSignedSum x
  linarith only [h2]

lemma deletion_le_R (hx : maxSignedSum x ≤ 1) (j : Fin (n + 1)) :
    normSum x - ‖x j‖ ≤ R n := by
  refine (isGreatest_R n).2 ⟨_, (delete_cap_le x j).trans hx, ?_⟩
  unfold normSum
  rw [Fin.sum_univ_succAbove _ j]
  abel

/-- Every column of every maximizer has length at least the deletion gap. -/
lemma column_gap (hx : maxSignedSum x ≤ 1) (hl : normSum x = R (n + 1))
    (j : Fin (n + 1)) : R (n + 1) - R n ≤ ‖x j‖ := by
  linarith only [deletion_le_R hx j, hl]

lemma ne_zero_of_gap (hgap : R n < R (n + 1)) (hx : maxSignedSum x ≤ 1)
    (hl : normSum x = R (n + 1)) (j : Fin (n + 1)) : x j ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hgap).trans_le (column_gap hx hl j))

/-- Discounting one slot gives an explicit interpolation of the two radii. -/
lemma weighted_deletion (hx : maxSignedSum x ≤ 1) {t : Fin (n + 1) → ℝ}
    (ht : ∀ i, t i ≤ 1) (j : Fin (n + 1)) (hj : 0 ≤ t j) :
    ∑ i, t i * ‖x i‖ ≤ t j * R (n + 1) + (1 - t j) * R n := by
  have hfull : normSum x ≤ R (n + 1) := (isGreatest_R _).2 ⟨x, hx, rfl⟩
  calc
    _ ≤ t j * ‖x j‖ + (normSum x - ‖x j‖) := by
      unfold normSum
      rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove (fun i => ‖x i‖) j,
        add_sub_cancel_left]
      exact add_le_add le_rfl (Finset.sum_le_sum fun k _ =>
        mul_le_of_le_one_left (norm_nonneg _) (ht _))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hfull hj,
        mul_le_mul_of_nonneg_left (deletion_le_R hx j) (sub_nonneg.mpr (ht j))]

lemma weighted_lt_of_gap (hgap : R n < R (n + 1)) (hx : maxSignedSum x ≤ 1)
    {t : Fin (n + 1) → ℝ} (ht : ∀ i, t i ≤ 1) (j : Fin (n + 1))
    (hj : 0 ≤ t j) (hstrict : t j < 1) :
    ∑ i, t i * ‖x i‖ < R (n + 1) := by
  refine (weighted_deletion hx ht j hj).trans_lt ?_
  linarith only [mul_pos (sub_pos.mpr hstrict) (sub_pos.mpr hgap)]

end QubitSettings.Seven
