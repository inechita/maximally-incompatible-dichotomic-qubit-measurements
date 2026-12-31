import QubitMeasurements.Seven.ActiveRankRow
import QubitMeasurements.Seven

/-! Merging a pair with either relative sign bounds the off-diagonal Gram entries. This retains the full triangle loss in the merging construction of Five/Exclusion.lean. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.ContactRank

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → E}

theorem merge (hf : maxSignedSum x ≤ 1) {i j : Fin 7} (hij : i ≠ j) (σ : ℤˣ) :
    normSum x - ‖x i‖ - ‖x j‖ + ‖σ • x i + x j‖ ≤ R 6 := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  let y := fun l : Fin 6 => (if l = k then σ • x i else 0) + x (i.succAbove l)
  refine (isGreatest_R 6).2 ⟨y, maxSignedSum_le_iff.mpr ?_, ?_⟩
  · intro ε
    have h := maxSignedSum_le_iff.mp hf (i.insertNth (ε k * σ) ε)
    rw [Fin.sum_univ_succAbove _ i] at h
    simpa [y, smul_add, smul_ite_zero, Finset.sum_add_distrib, mul_smul] using h
  · have hy (l : Fin 6) : ‖y l‖ =
        (if l = k then ‖σ • x i + x j‖ - ‖x j‖ else 0) + ‖x (i.succAbove l)‖ := by
      by_cases h : l = k
      · subst l
        simp [y, hk]
      · simp [y, h]
    unfold normSum
    rw [Fin.sum_univ_succAbove (fun r => ‖x r‖) i]
    simp only [hy, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    abel

theorem six_short : R 6 < 19/10 := by
  rw [R_six, div_lt_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem floor_length (hf : maxSignedSum x ≤ 1) (hl : 2 ≤ normSum x) (i : Fin 7) :
    normSum x / 20 ≤ ‖x i‖ := by
  linarith only [deletion_le_R hf i,hl,six_short]

theorem pair_bound (hf : maxSignedSum x ≤ 1) (hl : 2 ≤ normSum x)
    {i j : Fin 7} (hij : i ≠ j) :
    |⟪x i, x j⟫| ≤ (‖x i‖ - normSum x / 20) * (‖x j‖ - normSum x / 20) := by
  have aux (σ : ℤˣ) : ‖σ • x i + x j‖ ^ 2 ≤
      (‖x i‖ + ‖x j‖ - normSum x / 20) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith only [merge hf hij σ,hl,six_short]) 2
  have hp := aux 1
  have hn := aux (-1)
  rw [one_smul,norm_add_sq_real] at hp
  simp only [Units.smul_def,Units.val_neg,Units.val_one,neg_smul,one_smul,
    norm_add_sq_real,norm_neg,inner_neg_left] at hn
  exact abs_le.mpr ⟨by linarith only [hn,sq_nonneg (normSum x)],
    by linarith only [hp,sq_nonneg (normSum x)]⟩

end QubitSettings.Seven.Census.ContactRank
