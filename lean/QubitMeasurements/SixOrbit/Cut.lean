import QubitMeasurements.SixOrbit.Equality
import QubitMeasurements.CutSix.Contraction

/-!
# The supporting functional at unit scale

The only input from the six-point cut certificate used here is its
hypermetric implication applied to the supporting functional.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.SixOrbit

local notation "E" => EuclideanSpace ℝ (Fin 3)

lemma support_of_cut {u : Fin 6 → E}
    (hcap : ∀ ε : Fin 6 → ℤˣ, ‖∑ i, ε i • u i‖ ≤ √10) :
    Supports u := by
  let L : (Fin 6 → Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun C => ∑ i, ∑ j, ⟪u i, u j⟫ * C i j
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r C
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring }
  intro C hd hs hh
  have hconv : Convex ℝ (L ⁻¹' Set.Iic 10) := (convex_Iic _).linear_preimage L
  suffices h : C ∈ L ⁻¹' Set.Iic 10 from h
  refine convexHull_min ?_ hconv (CutSix.mem_convexHull_of_hypermetric hd hs hh)
  rintro _ ⟨ε, rfl⟩
  have he := pow_le_pow_left₀ (norm_nonneg _) (hcap ε) 2
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10), ← real_inner_self_eq_norm_sq, sum_inner] at he
  refine le_trans (le_of_eq ?_) he
  change (∑ i, ∑ j, ⟪u i, u j⟫ * (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ))) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
    real_inner_smul_right]
  ring

end QubitSettings.SixOrbit
