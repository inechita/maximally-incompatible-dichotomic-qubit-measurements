import QubitMeasurements.Seven.Witness

/-!
# Necessary visibility bounds in Bloch coordinates

We write the signed observable 2Eᵢ − I as aᵢ I + rᵢ · σ and each joint
effect as pₛ I + vₛ · σ. The equations below are the real coordinate
constraints in Maley §2. We do not assume a matrix correspondence theorem.
-/

namespace QubitSettings.Seven.Bloch

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Word" => Fin 7 → ℤˣ

/-- Bias and the full Bloch vector, including its radius. -/
def Binary (a : Fin 7 → ℝ) (r : Fin 7 → V) : Prop :=
  ∀ i, |a i| + ‖r i‖ ≤ 1

/-- Positive parent effects, normalization, and both signed marginal equations
after fair-coin noise. The parameter range is imposed by the caller. -/
def Compatible (η : ℝ) (a : Fin 7 → ℝ) (r : Fin 7 → V) : Prop :=
  ∃ (p : Word → ℝ) (v : Word → V),
    (∀ s, ‖v s‖ ≤ p s) ∧ (∑ s, p s) = 1 ∧ (∑ s, v s) = 0 ∧
    ∀ i, (∑ s, ((s i : ℤ) : ℝ) * p s) = η * a i ∧
      (∑ s, s i • v s) = η • r i

/-- The necessary half of the support-function test, valid also with bias. -/
theorem support {η : ℝ} {a : Fin 7 → ℝ} {r x : Fin 7 → V}
    (h : Compatible η a r) (hx : maxSignedSum x ≤ 1) :
    η * ∑ i, inner ℝ (r i) (x i) ≤ 1 := by
  obtain ⟨p, v, hp, hsum, _, hm⟩ := h
  calc
    _ = ∑ s, inner ℝ (v s) (∑ i, s i • x i) := by
      rw [Finset.mul_sum]
      have he (i) := (hm i).2
      simp_rw [← real_inner_smul_left, ← he, sum_inner]
      rw [Finset.sum_comm]
      simp only [inner_sum, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
        real_inner_smul_left, real_inner_smul_right]
    _ ≤ ∑ s, p s := by
      refine Finset.sum_le_sum fun s _ => ?_
      exact (real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (maxSignedSum_le_iff.mp hx s)).trans (hp s))
    _ = 1 := hsum

noncomputable def direction (x : Fin 7 → V) (i : Fin 7) : V :=
  ‖x i‖⁻¹ • x i

theorem direction_unit {x : Fin 7 → V} {i : Fin 7} (hi : x i ≠ 0) :
    ‖direction x i‖ = 1 := by
  simp [direction, norm_smul, hi]

/-- Every feasible tuple is a visibility obstruction for its own directions. -/
theorem direction_bound {x : Fin 7 → V} (hx : maxSignedSum x ≤ 1)
    {η : ℝ} (h : Compatible η 0 (direction x)) :
    η * normSum x ≤ 1 := by
  have hi (i) : inner ℝ (direction x i) (x i) = ‖x i‖ := by
    by_cases hz : x i = 0
    · simp [hz]
    rw [direction, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)]
  simpa only [hi, normSum] using support h hx

theorem cube_sharp : (∀ i, ‖direction witness i‖ = 1) ∧ Binary 0 (direction witness) := by
  have hu : ∀ i, ‖direction witness i‖ = 1 :=
    fun i => direction_unit (norm_pos_iff.mp (witness_pos i))
  exact ⟨hu, fun i => by simp [hu]⟩

/-- No compatible parent for the sharp cube can exceed the benchmark visibility. -/
theorem cube_visibility_le {η : ℝ} (h : Compatible η 0 (direction witness)) :
    η ≤ 3 / (4 + √3) := by
  have hb := direction_bound witness_cap.le h
  rw [witness_length, benchmark] at hb
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Universal visibility in the stated Bloch model has this upper bound. -/
theorem universal_le {η : ℝ}
    (h : ∀ a r, Binary a r → Compatible η a r) : η ≤ 3 / (4 + √3) :=
  cube_visibility_le (h _ _ cube_sharp.2)

end QubitSettings.Seven.Bloch
