import QubitMeasurements.SixOrbit.Symmetry

/-!
# Converting between the upstream and unit length normalizations

At the optimum the six lengths sum to 6 / √10. The scale √10 makes
their sum six. The final coordinate classification uses the additional
factor √2, hence the common denominator √20 of the upstream example.
-/

namespace QubitSettings.SixOrbit

local notation "E" => EuclideanSpace ℝ (Fin 3)

lemma rescale {x : Fin 6 → E} (hf : maxSignedSum x ≤ 1) (hl : normSum x = 6 / √10) :
    let u := fun i => √10 • x i
    normSum u = 6 ∧ ∀ ε : Fin 6 → ℤˣ, ‖∑ i, ε i • u i‖ ≤ √10 := by
  intro u
  have hp : (0 : ℝ) < √10 := by positivity
  constructor
  · unfold normSum at hl ⊢
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos hp, ← Finset.mul_sum, hl,
      mul_div_cancel₀ _ hp.ne']
  intro ε
  have he : (∑ i, ε i • u i) = √10 • ∑ i, ε i • x i := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  exact mul_le_of_le_one_right hp.le (maxSignedSum_le_iff.mp hf ε)

lemma related_of_labels {x : Fin 6 → E} (T : Fin 6 → Fin 3 → ℤ)
    (O : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm (Fin 6)) (d : Fin 6 → ℤˣ)
    (h : ∀ i a, √2 * O (√10 • x i) a = ((d i : ℤ) : ℝ) * (T (σ i) a : ℝ)) :
    Related x (fun k => WithLp.toLp 2 fun a => (√20)⁻¹ * (T k a : ℝ)) := by
  refine ⟨O, σ, d, fun i => ?_⟩
  have h20 : √(2 : ℝ) * √10 = √20 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  ext a
  have he := h i a
  simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ← mul_assoc, h20] at he
  change O (x i) a = ((d i : ℤ) : ℝ) * ((√20)⁻¹ * (T (σ i) a : ℝ))
  rw [mul_left_comm, ← he, inv_mul_cancel_left₀ (by positivity : √(20 : ℝ) ≠ 0)]

end QubitSettings.SixOrbit
