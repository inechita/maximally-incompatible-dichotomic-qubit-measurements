import QubitMeasurements.Basic

/-!
# The seven-column cube witness

Amos J. Maley, *Seven Binary Qubit Measurements*, §2.1. The four final
columns are the transposed rows of B in manuscript order. We use the
Nechita–Laurent cap and their integer method for checking a signed sum.
-/

namespace QubitSettings.Seven

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- Three axes and four cube diagonals before the common scaling. -/
def cube : Fin 7 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

def energy (ε : Fin 7 → ℤˣ) : ℤ :=
  ∑ a, (∑ i, (ε i : ℤ) * cube i a) ^ 2

set_option maxHeartbeats 1800000 in
theorem energy_le : ∀ ε, energy ε ≤ 27 := by
  decide +kernel

/-- Fix the first sign to count each antipodal pair exactly once. -/
def tight : Finset (Fin 7 → ℤˣ) :=
  Finset.univ.filter fun ε => ε 0 = 1 ∧ energy ε = 27

set_option maxHeartbeats 2200000 in
theorem tight_card : tight.card = 16 := by
  decide +kernel

/-- The normalized tuple X₀. -/
noncomputable def witness (i : Fin 7) : E :=
  WithLp.toLp 2 fun a => (√27)⁻¹ * (cube i a : ℝ)

noncomputable def benchmark : ℝ := (4 + √3) / 3

/-- Relate the integer test to the squared real signed norm, including ties. -/
theorem signed_sq (ε : Fin 7 → ℤˣ) :
    ‖∑ i, ε i • witness i‖ ^ 2 = (27 : ℝ)⁻¹ * (energy ε : ℝ) := by
  have hc : ∀ a, (∑ i, ε i • witness i) a
      = (√27)⁻¹ * ((∑ i, (ε i : ℤ) * cube i a : ℤ) : ℝ) := by
    intro a
    simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, witness, Finset.mul_sum,
      Int.cast_sum, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [hc, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27), ← Finset.mul_sum, energy,
    Int.cast_sum, Int.cast_pow]

theorem contact_iff (ε : Fin 7 → ℤˣ) :
    ‖∑ i, ε i • witness i‖ = 1 ↔ energy ε = 27 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, signed_sq, one_pow]
  have h : (energy ε : ℝ) = 27 ↔ energy ε = 27 := by norm_cast
  rw [← h]
  constructor <;> intro he <;> linarith

theorem tight_spec (ε : Fin 7 → ℤˣ) :
    ε ∈ tight ↔ ε 0 = 1 ∧ ‖∑ i, ε i • witness i‖ = 1 := by
  simp only [contact_iff, tight, Finset.mem_filter, Finset.mem_univ, true_and]

theorem witness_cap : maxSignedSum witness = 1 := by
  apply le_antisymm
  · refine maxSignedSum_le_iff.mpr fun ε => le_of_sq_le_sq ?_ zero_le_one
    rw [signed_sq]
    have h : (energy ε : ℝ) ≤ 27 := by exact_mod_cast energy_le ε
    linarith
  · obtain ⟨ε, he⟩ := Finset.card_pos.mp (show 0 < tight.card by rw [tight_card]; decide)
    exact ((tight_spec ε).mp he).2.symm.trans_le
      (maxSignedSum_le_iff.mp (le_refl (maxSignedSum witness)) ε)

theorem witness_norm (i : Fin 7) :
    ‖witness i‖ = if i.val < 3 then 1 / √27 else 1 / 3 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by split <;> positivity)).mp
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  have hc : ∀ k : Fin 7, ∑ a, cube k a ^ 2 = if k.val < 3 then (1 : ℤ) else 3 := by
    decide +kernel
  have hs : ∑ a, (cube i a : ℝ) ^ 2 = if i.val < 3 then 1 else 3 := by
    exact_mod_cast hc i
  simp only [witness, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27), ← Finset.mul_sum, hs]
  split <;> norm_num [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]

theorem witness_pos (i : Fin 7) : 0 < ‖witness i‖ := by
  rw [witness_norm]
  split <;> positivity

theorem benchmark_eq : benchmark = 4 / 3 + 1 / √3 := by
  have h : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold benchmark
  field_simp
  nlinarith

theorem witness_length : normSum witness = benchmark := by
  have h : √(27 : ℝ) = 3 * √3 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  rw [benchmark_eq]
  simp only [normSum, witness_norm, Fin.sum_univ_succ, h]
  norm_num
  ring

theorem benchmark_le_R : benchmark ≤ R 7 :=
  (isGreatest_R 7).2 ⟨witness, witness_cap.le, witness_length⟩

/-- The lower-bound direction of the exact upstream conjecture. -/
theorem lower_bound : 4 / 3 + 1 / √3 ≤ R 7 := benchmark_eq ▸ benchmark_le_R

theorem reciprocal_bound : (R 7)⁻¹ ≤ 3 / (4 + √3) := by
  have h := one_div_le_one_div_of_le (by unfold benchmark; positivity) benchmark_le_R
  simpa only [one_div, benchmark, inv_div] using h

end QubitSettings.Seven
