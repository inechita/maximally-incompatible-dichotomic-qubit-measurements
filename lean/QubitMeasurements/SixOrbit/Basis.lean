import QubitMeasurements.Basic

/-!
# Orthogonal coordinates and distinct lines

An orthogonal unit pair can be sent to the two normalized diagonals in
the first coordinate plane. The three allowed off-diagonal inner products
rule out any repetition of a line up to sign.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.SixOrbit

local notation "E" => EuclideanSpace ℝ (Fin 3)

private lemma extend_pair {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u, v⟫ = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = u ∧ b 1 = v := by
  let s : Set (Fin 3) := {0, 1}
  let f : Fin 3 → E := ![u, v, 0]
  have h : Orthonormal ℝ (s.domRestrict f) := by
    constructor
    · rintro ⟨i, hi⟩
      change ‖f i‖ = 1
      simp [s] at hi
      rcases hi with rfl | rfl
      · exact hu
      · exact hv
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hne : i ≠ j := fun e => hij (Subtype.ext e)
      change ⟪f i, f j⟫ = 0
      simp [s] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hne rfl).elim
      · exact ho
      · exact (real_inner_comm u v).trans ho
      · exact (hne rfl).elim
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) h
  exact ⟨b, hb 0 (by simp [s]), hb 1 (by simp [s])⟩

/-- Fix the first two coordinates using an orthogonal unit pair. -/
theorem align_pair {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a, b⟫ = 0) :
    ∃ O : E ≃ₗᵢ[ℝ] E, ∀ v : E,
      √2 * O v 0 = ⟪a, v⟫ + ⟪b, v⟫ ∧ √2 * O v 1 = ⟪a, v⟫ - ⟪b, v⟫ := by
  have h₂ : 0 < √(2 : ℝ) := by positivity
  have unit (x : E) (hx : ‖x‖ ^ 2 = 2) : ‖(√2)⁻¹ • x‖ = 1 := by
    have hn : ‖x‖ = √2 := (sq_eq_sq₀ (norm_nonneg _) h₂.le).mp
      (hx.trans (Real.sq_sqrt (by norm_num)).symm)
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h₂).le, hn, inv_mul_cancel₀ h₂.ne']
  have hp := unit (a + b) (by rw [norm_add_sq_real, ha, hb, ho]; norm_num)
  have hm := unit (a - b) (by rw [norm_sub_sq_real, ha, hb, ho]; norm_num)
  have hpm : ⟪(√2)⁻¹ • (a + b), (√2)⁻¹ • (a - b)⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_sub_right, inner_sub_right, real_inner_comm a b, ho,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha, hb]
    ring
  obtain ⟨B, h₀, h₁⟩ := extend_pair hp hm hpm
  refine ⟨B.repr, fun v => ?_⟩
  rw [B.repr_apply_apply, B.repr_apply_apply, h₀, h₁, real_inner_smul_left,
    real_inner_smul_left, inner_add_left, inner_sub_left,
    mul_inv_cancel_left₀ h₂.ne', mul_inv_cancel_left₀ h₂.ne']
  exact ⟨rfl, rfl⟩

/-- Distinct indices give distinct unoriented lines. -/
theorem no_repeated {u : Fin 6 → E} (hu : ∀ i, ‖u i‖ = 1)
    (hc : ∀ i j, i ≠ j → ⟪u i, u j⟫ = 0 ∨ ⟪u i, u j⟫ = 1 / 2 ∨ ⟪u i, u j⟫ = -(1 / 2))
    {i j : Fin 6} (d : ℤˣ) (h : u i = d • u j) : i = j := by
  by_contra hij
  have he := hc i j hij
  rw [h] at he
  rcases Int.units_eq_one_or d with hd | hd <;>
    norm_num [hd, Units.smul_def, real_inner_self_eq_norm_sq, hu] at he

end QubitSettings.SixOrbit
