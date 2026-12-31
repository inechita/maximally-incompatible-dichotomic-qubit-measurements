import QubitMeasurements.Seven.Moments
import QubitMeasurements.Seven.Bloch

/-!
# An explicit parent at the benchmark visibility

Each word carries half the mass of its antipodal pair. In the real
coordinates of §2, the vector part of its effect is its mass times the
signed sum of X₀. The parent is specific to the sharp cube tuple.
-/

namespace QubitSettings.Seven.Parent

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Word" => Fin 7 → ℤˣ

def mix : ℝ := (10 * √3 - 14) / (4 + √3)
def a : ℝ := (1 - mix) / 24
def b : ℝ := mix / 8
def prob (s : Word) := a * (mark false s : ℝ) + b * (mark true s : ℝ)
def point (s : Word) : V := ∑ i, s i • witness i

theorem mix_bounds : 0 ≤ mix ∧ mix ≤ 1 := by
  have h : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg _
  unfold mix
  constructor
  · exact div_nonneg (by nlinarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem nonneg (s : Word) : 0 ≤ prob s := by
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr mix_bounds.2) (by norm_num)
  have hb : 0 ≤ b := div_nonneg mix_bounds.1 (by norm_num)
  have hm (j) : (0 : ℝ) ≤ mark j s := by unfold mark; split <;> norm_num
  exact add_nonneg (mul_nonneg ha (hm false)) (mul_nonneg hb (hm true))

private lemma average (f : Word → ℤ) :
    ∑ s, (f s : ℝ) * prob s =
      a * ((∑ s, f s * mark false s : ℤ) : ℝ) +
      b * ((∑ s, f s * mark true s : ℤ) : ℝ) := by
  simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold prob
  ring

theorem total : ∑ s, prob s = 1 := by
  have h := average (fun _ => 1)
  norm_num [one_mul, totals, size] at h
  rw [h]
  unfold a b
  ring

theorem balanced (i : Fin 7) : ∑ s : Word, ((s i : ℤ) : ℝ) * prob s = 0 := by
  simpa only [unbiased, Int.cast_zero, mul_zero, add_zero] using average (fun s => (s i : ℤ))

theorem centered : ∑ s, prob s • point s = 0 := by
  simp only [point, Finset.smul_sum, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [mul_comm (prob _), ← Finset.sum_smul, balanced, zero_smul]

private lemma point_apply (s : Word) (k : Fin 3) :
    point s k = (√27)⁻¹ * (raw s k : ℝ) := by
  simp only [point, raw, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, witness,
    Finset.mul_sum, Int.cast_sum, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private lemma coefficient (i : Fin 7) :
    a * (coeff false i : ℝ) + b * (coeff true i : ℝ) =
    3 / (4 + √3) * ‖witness i‖⁻¹ := by
  have h : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h27 : √(27 : ℝ) = 3 * √3 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num), h]
    norm_num
  rw [witness_norm, h27]
  unfold coeff a b mix
  by_cases hi : i.val < 3 <;> norm_num [hi] <;> field_simp <;> nlinarith

theorem marginal (i : Fin 7) :
    ∑ s : Word, s i • (prob s • point s) =
      (3 / (4 + √3) : ℝ) • Bloch.direction witness i := by
  ext k
  have ht := average (fun s => (s i : ℤ) * raw s k)
  have hu (j : Bool) :
      ∑ s : Word, (s i : ℤ) * raw s k * mark j s = coeff j i * cube i k := by
    rw [← moments]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hu, hu] at ht
  push_cast at ht
  simp only [WithLp.ofLp_sum, Finset.sum_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, point_apply, Bloch.direction]
  calc
    _ = (√27)⁻¹ * ∑ s : Word, ((s i : ℤ) : ℝ) * (raw s k : ℝ) * prob s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    _ = _ := by
      rw [ht]
      change _ = 3 / (4 + √3) * (‖witness i‖⁻¹ * ((√27)⁻¹ * (cube i k : ℝ)))
      linear_combination (√27)⁻¹ * (cube i k : ℝ) * coefficient i

/-- Fair-noise compatibility of this specific sharp tuple at the endpoint. -/
theorem cube_parent :
    Bloch.Compatible (3 / (4 + √3)) 0 (Bloch.direction witness) := by
  refine ⟨prob, fun s => prob s • point s, fun s => ?_, total, centered, fun i => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (nonneg s)]
    exact mul_le_of_le_one_right (nonneg s) (maxSignedSum_le_iff.mp witness_cap.le s)
  · exact ⟨by rw [balanced, Pi.zero_apply, mul_zero], marginal i⟩

/-- Greatest compatible visibility for the fixed tuple, with both endpoints allowed. -/
theorem cube_visibility :
    IsGreatest {η : ℝ | η ∈ Set.Icc (0 : ℝ) 1 ∧
      Bloch.Compatible η 0 (Bloch.direction witness)} (3 / (4 + √3)) := by
  refine ⟨⟨⟨by positivity, ?_⟩, cube_parent⟩, fun _ h => Bloch.cube_visibility_le h.2⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [Real.sqrt_nonneg 3]

end

end QubitSettings.Seven.Parent
