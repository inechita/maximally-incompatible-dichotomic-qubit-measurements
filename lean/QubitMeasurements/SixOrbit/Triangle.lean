import QubitMeasurements.Basic

/-!
# Tight triangle rows

The equality argument in §6.1, p. 20 of Amos J. Maley,
*Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut Certificates*.
An integral row of squared length three has exactly three nonzero signs.
A relation among those three unit vectors fixes their pairwise angles.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.SixOrbit

local notation "E" => EuclideanSpace ℝ (Fin 3)

private lemma split_pair {M : Type*} [AddCommMonoid M] {i j : Fin 6} (hij : i ≠ j)
    (f : Fin 6 → M) :
    ∑ k, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
    ← add_assoc]

/-- Two occupied positions contribute at least two to the squared length,
and the squared length bounds twice their absolute product. -/
theorem pair_cost {i j : Fin 6} (hij : i ≠ j) (b : Fin 6 → ℤ)
    (hi : b i ≠ 0) (hj : b j ≠ 0) :
    2 ≤ ∑ k, b k ^ 2 ∧ 2 * |(b i : ℝ) * b j| ≤ ((∑ k, b k ^ 2 : ℤ) : ℝ) := by
  have h : b i ^ 2 + b j ^ 2 ≤ ∑ k, b k ^ 2 := by
    rw [split_pair hij]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg _)
  constructor
  · have h₁ := sq_pos_of_ne_zero hi
    have h₂ := sq_pos_of_ne_zero hj
    omega
  · have h' : (b i : ℝ) ^ 2 + (b j : ℝ) ^ 2 ≤ ((∑ k, b k ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast h
    rw [abs_mul]
    apply le_trans _ h'
    have hh := sq_nonneg (|(b i : ℝ)| - |(b j : ℝ)|)
    rw [sub_sq, sq_abs, sq_abs] at hh
    linarith

private lemma int_sign {a : ℤ} (ha : a ≠ 0) (hs : a ^ 2 ≤ 2) :
    a = 1 ∨ a = -1 := by
  have h₁ : -2 < a := by linarith [sq_nonneg (a + 2)]
  have h₂ : a < 2 := by linarith [sq_nonneg (a - 2)]
  omega

/-- An integer row of squared length one selects a single unit vector up to sign. -/
lemma unit_remainder {u : Fin 6 → E} (hu : ∀ i, ‖u i‖ = 1)
    (b : Fin 6 → ℤ) (s : Finset (Fin 6)) (hs : ∑ k ∈ s, b k ^ 2 = 1) :
    ‖∑ k ∈ s, (b k : ℝ) • u k‖ ^ 2 = 1 := by
  have h : ∃ k ∈ s, b k ≠ 0 := by
    by_contra! hn
    have hz : ∑ k ∈ s, b k ^ 2 = 0 := Finset.sum_eq_zero fun k hk => by simp [hn k hk]
    omega
  obtain ⟨k, hk, hb⟩ := h
  rw [← Finset.add_sum_erase _ _ hk] at hs
  have hn : ∀ l ∈ s.erase k, 0 ≤ b l ^ 2 := fun _ _ => sq_nonneg _
  have h₁ := Finset.sum_nonneg hn
  have h₂ := sq_pos_of_ne_zero hb
  have hz : ∑ l ∈ s.erase k, b l ^ 2 = 0 := by omega
  have hunit : b k ^ 2 = 1 := by omega
  rw [← Finset.add_sum_erase _ _ hk, Finset.sum_eq_zero (s := s.erase k) ?_,
    add_zero, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  · exact_mod_cast hunit
  · intro l hl
    have h₀ := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz l hl)
    simp [h₀]

/-- Every pair in a tight triangle has absolute inner product one half. -/
theorem triangle_half {u : Fin 6 → E} (hu : ∀ i, ‖u i‖ = 1)
    {i j : Fin 6} (hij : i ≠ j) (b : Fin 6 → ℤ) (hb : ∑ k, b k ^ 2 = 3)
    (hi : b i ≠ 0) (hj : b j ≠ 0) (hv : ∑ k, (b k : ℝ) • u k = 0) :
    inner ℝ (u i) (u j) = 1 / 2 ∨ inner ℝ (u i) (u j) = -(1 / 2) := by
  let s := (Finset.univ.erase i).erase j
  rw [split_pair hij] at hb hv
  change b i ^ 2 + b j ^ 2 + (∑ k ∈ s, b k ^ 2) = 3 at hb
  have h₀ : 0 ≤ ∑ k ∈ s, b k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := sq_pos_of_ne_zero hi
  have h₂ := sq_pos_of_ne_zero hj
  have hbi := int_sign hi (by omega)
  have hbj := int_sign hj (by omega)
  have hs : ∑ k ∈ s, b k ^ 2 = 1 := by
    rcases hbi with h | h <;> rcases hbj with g | g <;> norm_num [h, g] at hb <;> omega
  have hnorm : ‖(b i : ℝ) • u i + (b j : ℝ) • u j‖ ^ 2 = 1 := by
    rw [eq_neg_of_add_eq_zero_left hv, norm_neg]
    exact unit_remainder hu b s hs
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right] at hnorm
  rcases hbi with h | h <;> rcases hbj with g | g <;>
    norm_num [h, g, hu, norm_smul] at hnorm <;>
    first | left; linarith only [hnorm] | right; linarith only [hnorm]

end QubitSettings.SixOrbit
