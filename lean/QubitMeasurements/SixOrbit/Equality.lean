import QubitMeasurements.SixOrbit.Hypermetric

/-!
# Equality in the six-vector bounds

Following Nechita and Laurent's frame and cut argument and Maley §6.1,
work with the normalization u = √10 x. Optimality forces all six lengths
to be one. The supporting functional then attains ten at the contracted
Gram matrix. Any nonzero coefficient must prevent a two-sided variation.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace QubitSettings.SixOrbit

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "M" => Fin 6 → Fin 6 → ℝ

/-- Equality in the final Cauchy bound, including tuples with an initially
unknown number of nonzero columns. -/
theorem lengths {u : Fin 6 → E} (hl : normSum u = 6)
    (hq : 2 * normSum u ^ 2 + 3 * ∑ i, ‖u i‖ ^ 2 ≤ 9 * (√10) ^ 2) :
    ∀ i, ‖u i‖ = 1 := by
  have h₁ : ∑ i, (‖u i‖ - 1) ^ 2 ≤ 0 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10), hl] at hq
    unfold normSum at hl
    simp only [sub_sq, mul_one, one_pow, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hl]
    norm_num
    linarith
  intro i
  have h₂ := (Finset.single_le_sum (f := fun i => (‖u i‖ - 1) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans h₁
  nlinarith [sq_nonneg (‖u i‖ - 1)]

/-- Upper bound supplied by the upstream hypermetric theorem. -/
def Supports (u : Fin 6 → E) : Prop :=
  ∀ C : M, (∀ k, C k k = 1) → (∀ k l, C k l = C l k) →
    (∀ b : Fin 6 → ℤ, (∃ ε : Fin 6 → ℤˣ, ∑ k, (ε k : ℤ) * b k = 1) →
      1 ≤ ∑ k, ∑ l, (b k : ℝ) * b l * C k l) →
    ∑ k, ∑ l, ⟪u k, u l⟫ * C k l ≤ 10

private lemma diag {u : Fin 6 → E} (hu : ∀ k, ‖u k‖ = 1) (k : Fin 6) :
    contracted u k k = 1 := by
  simp [contracted, hu]
  norm_num

private lemma symm (u : Fin 6 → E) (k l : Fin 6) :
    contracted u k l = contracted u l k := by
  unfold contracted
  rw [real_inner_comm (u l) (u k)]
  simp only [eq_comm (a := k) (b := l)]

/-- The frame potential attains its lower bound, and the cut functional
attains its upper bound at the same point. -/
theorem saturation {u : Fin 6 → E} (hu : ∀ k, ‖u k‖ = 1)
    (hs : Supports u) (hf : 12 ≤ ∑ i, ∑ j, ⟪u i, u j⟫ ^ 2) :
    (∑ i, ∑ j, ⟪u i, u j⟫ ^ 2) = 12 ∧
    (∑ i, ∑ j, ⟪u i, u j⟫ * contracted u i j) = 10 := by
  have hb := hs _ (diag hu) (symm u) (contracted_hyp hu)
  have he : (∑ i, ∑ j, ⟪u i, u j⟫ * contracted u i j) =
      2 + 2/3 * ∑ i, ∑ j, ⟪u i, u j⟫ ^ 2 := by
    have hx (r : ℝ) : r * (2/3 * r) = 2/3 * r ^ 2 := by ring
    simp only [contracted, mul_add, hx, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [mul_ite, hu]
    norm_num
  constructor <;> linarith

/-- At saturation a nonzero off-diagonal coefficient is a signed half. -/
theorem inner_values {u : Fin 6 → E} (hu : ∀ k, ‖u k‖ = 1)
    (hs : Supports u) (he : (∑ i, ∑ j, ⟪u i, u j⟫ * contracted u i j) = 10)
    (i j : Fin 6) (hij : i ≠ j) :
    ⟪u i, u j⟫ = 0 ∨ ⟪u i, u j⟫ = 1/2 ∨ ⟪u i, u j⟫ = -(1/2) := by
  by_cases hz : ⟪u i, u j⟫ = 0
  · exact .inl hz
  right
  by_contra hhalf
  have hc : Tendsto (fun t : ℝ => ⟪u i, u j⟫ * t) (𝓝 0) (𝓝 0) := by
    have hf : Continuous (fun t : ℝ => ⟪u i, u j⟫ * t) := by fun_prop
    simpa only [mul_zero] using hf.tendsto 0
  obtain ⟨t, ht, hb⟩ := (hc.eventually (vary_pair hu hij hhalf)).exists_gt
  let s := ⟪u i, u j⟫ * t
  have hd (k) : bump (contracted u) i j s k k = 1 := by
    by_cases h : k = i
    · subst k; simp [bump, diag hu, hij]
    · simp [bump, diag hu, h]
  have hsym (k l) : bump (contracted u) i j s k l = bump (contracted u) i j s l k := by
    unfold bump
    rw [symm u k l]
    split_ifs <;> ring
  have h := hs _ hd hsym hb
  rw [bump_eval (fun k l => ⟪u k, u l⟫), he, real_inner_comm (u i) (u j)] at h
  unfold s at h
  linarith only [h, mul_pos (sq_pos_of_ne_zero hz) ht]

end QubitSettings.SixOrbit
