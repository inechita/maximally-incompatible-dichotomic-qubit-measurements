import QubitMeasurements.Basic

/-!
# Symmetries of the six-column vector problem

A common orthogonal transformation, a permutation, and six independent
sign choices preserve both the objective and the signed cap.
-/

namespace QubitSettings.SixOrbit

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- An oriented tuple represents a configuration of unoriented lines,
with the actual lengths retained. -/
def Related (x y : Fin 6 → E) : Prop :=
  ∃ (O : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm (Fin 6)) (d : Fin 6 → ℤˣ),
    ∀ i, O (x i) = d i • y (σ i)

variable {x y : Fin 6 → E}

lemma Related.symm (h : Related x y) : Related y x := by
  obtain ⟨O,σ,d,hd⟩ := h
  refine ⟨O.symm, σ.symm, fun j => (d (σ.symm j))⁻¹, fun j => ?_⟩
  apply O.injective
  rw [O.apply_symm_apply, Units.smul_def, map_zsmul, hd, σ.apply_symm_apply]
  exact (inv_smul_smul (d (σ.symm j)) (y j)).symm

lemma Related.length (h : Related x y) : normSum x = normSum y := by
  obtain ⟨O,σ,d,hd⟩ := h
  have hn (i) : ‖x i‖ = ‖y (σ i)‖ := by
    rw [← O.norm_map (x i), hd, norm_units_zsmul]
  unfold normSum
  simp_rw [hn]
  exact Equiv.sum_comp σ (fun j => ‖y j‖)

private lemma Related.cap_le (h : Related x y) : maxSignedSum x ≤ maxSignedSum y := by
  obtain ⟨O,σ,d,hd⟩ := h
  refine maxSignedSum_le_iff.mpr fun ε => ?_
  let η := fun j => ε (σ.symm j) * d (σ.symm j)
  have he : O (∑ i, ε i • x i) = ∑ j, η j • y j := by
    rw [map_sum, ← Equiv.sum_comp σ (fun j => η j • y j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [η, σ.symm_apply_apply, mul_smul, Units.smul_def, map_zsmul, hd]
  rw [← O.norm_map, he]
  exact maxSignedSum_le_iff.mp (le_refl _) η

lemma Related.cap (h : Related x y) : maxSignedSum x = maxSignedSum y :=
  le_antisymm h.cap_le h.symm.cap_le

/-- Equal ordered Gram matrices give the same cap and objective, even
when the columns do not span the ambient space. -/
lemma cap_length_of_gram (h : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (y i) (y j)) :
    maxSignedSum x = maxSignedSum y ∧ normSum x = normSum y := by
  have he (ε : Fin 6 → ℤˣ) : ‖∑ i, ε i • x i‖ = ‖∑ i, ε i • y i‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, Units.smul_def,
      ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right, h]
  constructor
  · unfold maxSignedSum
    simp_rw [he]
  · refine Finset.sum_congr rfl fun i _ => ?_
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]

/-- The sign factors in the Gram matrix act on both indices. -/
lemma signed_inner (d e : ℤˣ) (a b : E) :
    inner ℝ (d • a) (e • b) = ((d : ℤ) : ℝ) * ((e : ℤ) : ℝ) * inner ℝ a b := by
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
    real_inner_smul_right, mul_assoc]
  exact mul_left_comm _ _ _

/-- The induced Gram relation includes both column signs. -/
lemma Related.gram (h : Related x y) :
    ∃ (σ : Equiv.Perm (Fin 6)) (d : Fin 6 → ℤˣ), ∀ i j,
      inner ℝ (x i) (x j) = ((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ) *
        inner ℝ (y (σ i)) (y (σ j)) := by
  obtain ⟨O,σ,d,hd⟩ := h
  refine ⟨σ,d,fun i j => ?_⟩
  rw [← O.inner_map_map (x i) (x j), hd, hd]
  exact signed_inner _ _ _ _

end QubitSettings.SixOrbit
