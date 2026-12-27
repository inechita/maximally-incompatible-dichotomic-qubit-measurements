import QubitMeasurements.SixOrbit.Triangle

/-!
# Varying one pair of a contracted Gram matrix

The equality argument of Amos J. Maley, §6.1, uses a tight triangle.
Upstream checks all integer hypermetrics. For that formulation we give
a uniform estimate for arbitrarily large coefficients and use finiteness
only at squared norm three.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace QubitSettings.SixOrbit

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "M" => Fin 6 → Fin 6 → ℝ

/-- The same contraction used in the upstream frame bound. -/
noncomputable def contracted (u : Fin 6 → E) (i j : Fin 6) : ℝ :=
  (if i = j then 1 / 3 else 0) + 2 / 3 * ⟪u i, u j⟫

/-- Add the same increment at a pair of transposed positions. -/
noncomputable def bump (C : M) (i j : Fin 6) (s : ℝ) (k l : Fin 6) : ℝ :=
  C k l + (if k = i then if l = j then s else 0 else 0)
    + (if k = j then if l = i then s else 0 else 0)

lemma bump_eval (W C : M) (i j : Fin 6) (s : ℝ) :
    ∑ k, ∑ l, W k l * bump C i j s k l =
      (∑ k, ∑ l, W k l * C k l) + (W i j + W j i) * s := by
  simp only [bump, mul_add, Finset.sum_add_distrib]
  simp [mul_ite, Finset.sum_ite_eq', add_mul, add_assoc]

private def mass (b : Fin 6 → ℤ) := ∑ k, b k ^ 2

private lemma contracted_eval (u : Fin 6 → E) (b : Fin 6 → ℤ) :
    ∑ k, ∑ l, (b k : ℝ) * b l * contracted u k l =
      (mass b : ℝ) / 3 + 2 / 3 * ‖∑ k, (b k : ℝ) • u k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [contracted, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · simp [mass, mul_ite, sq, div_eq_mul_inv, Finset.sum_mul]
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

-- The parity argument in CutSix.contraction_mem_cut.
private lemma odd_mass {b : Fin 6 → ℤ}
    (hb : ∃ ε : Fin 6 → ℤˣ, ∑ k, (ε k : ℤ) * b k = 1) :
    mass b % 2 = 1 := by
  obtain ⟨ε, he⟩ := hb
  have h : (mass b - ∑ k, (ε k : ℤ) * b k) % 2 = 0 := by
    rw [mass, ← Finset.sum_sub_distrib]
    refine Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun k _ => ?_)
    rcases Int.units_eq_one_or (ε k) with hk | hk
    · rw [hk]
      convert (Int.even_mul_pred_self (b k)).two_dvd using 1
      push_cast
      ring
    · rw [hk]
      convert (Int.even_mul_succ_self (b k)).two_dvd using 1
      push_cast
      ring
  omega

private lemma finite_triples : {b : Fin 6 → ℤ | mass b = 3}.Finite := by
  refine (Set.finite_range (fun t : Fin 6 → Fin 3 => fun k => ((t k).val : ℤ) - 1)).subset ?_
  intro b hb
  change mass b = 3 at hb
  have bound (k : Fin 6) : -1 ≤ b k ∧ b k ≤ 1 := by
    have h : b k ^ 2 ≤ mass b :=
      Finset.single_le_sum (f := fun i => b i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
    constructor <;> by_contra! hc <;> nlinarith
  let t : Fin 6 → Fin 3 := fun k => ⟨(b k + 1).toNat, by have := bound k; omega⟩
  refine ⟨t, funext fun k => ?_⟩
  have := bound k
  change (((b k + 1).toNat : ℤ) - 1) = b k
  omega

private lemma large_mass {b : Fin 6 → ℤ} (hm : 4 ≤ mass b) {s : ℝ}
    (hs : |s| ≤ 1/12) {i j : Fin 6} (hij : i ≠ j) :
    1 ≤ (mass b : ℝ) / 3 + 2 * ((b i : ℝ) * b j) * s := by
  have hm' : (4 : ℝ) ≤ mass b := by exact_mod_cast hm
  have h : 2 * |(b i : ℝ) * b j| ≤ (mass b : ℝ) := by
    by_cases hi : b i = 0
    · simp [hi]; linarith
    by_cases hj : b j = 0
    · simp [hj]; linarith
    exact (pair_cost hij b hi hj).2
  have h' := mul_le_mul h hs (abs_nonneg s) (by linarith)
  have he := neg_le_abs (2 * ((b i : ℝ) * b j) * s)
  rw [abs_mul, abs_mul 2, abs_of_pos (show (0:ℝ) < 2 by norm_num)] at he
  linarith

/-- Hypermetric inequalities for the unperturbed point. -/
lemma contracted_hyp {u : Fin 6 → E} (hu : ∀ k, ‖u k‖ = 1)
    (b : Fin 6 → ℤ) (hb : ∃ ε : Fin 6 → ℤˣ, ∑ k, (ε k : ℤ) * b k = 1) :
    1 ≤ ∑ k, ∑ l, (b k : ℝ) * b l * contracted u k l := by
  rw [contracted_eval]
  have ho := odd_mass hb
  have hn : 0 ≤ mass b := Finset.sum_nonneg fun k _ => sq_nonneg _
  rcases (by omega : mass b = 1 ∨ 3 ≤ mass b) with h | h
  · rw [unit_remainder hu b Finset.univ h, h]
    norm_num
  · have h' : (3:ℝ) ≤ mass b := by exact_mod_cast h
    linarith only [h', sq_nonneg ‖∑ k, (b k : ℝ) • u k‖]

/-- Away from signed halves, sufficiently small changes of either sign
are feasible for the entire hypermetric system of the upstream theorem. -/
theorem vary_pair {u : Fin 6 → E} (hu : ∀ k, ‖u k‖ = 1)
    {i j : Fin 6} (hij : i ≠ j)
    (hhalf : ¬ (⟪u i, u j⟫ = 1/2 ∨ ⟪u i, u j⟫ = -(1/2))) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ b : Fin 6 → ℤ,
      (∃ ε : Fin 6 → ℤˣ, ∑ k, (ε k : ℤ) * b k = 1) →
      1 ≤ ∑ k, ∑ l, (b k : ℝ) * b l * bump (contracted u) i j s k l := by
  have htr : ∀ᶠ s : ℝ in 𝓝 0, ∀ b ∈ {b : Fin 6 → ℤ | mass b = 3},
      0 ≤ 2/3 * ‖∑ k, (b k : ℝ) • u k‖ ^ 2 + 2 * ((b i : ℝ) * b j) * s := by
    apply finite_triples.eventually_all.mpr
    intro b hb
    by_cases hi : b i = 0
    · refine Eventually.of_forall fun s => ?_
      simp only [hi, Int.cast_zero, zero_mul, mul_zero, add_zero]
      positivity
    by_cases hj : b j = 0
    · refine Eventually.of_forall fun s => ?_
      simp only [hj, Int.cast_zero, zero_mul, mul_zero, add_zero]
      positivity
    have hv : ∑ k, (b k : ℝ) • u k ≠ 0 :=
      fun h => hhalf (triangle_half hu hij b hb hi hj h)
    have hp := norm_pos_iff.mpr hv
    let f := fun s : ℝ => 2/3 * ‖∑ k, (b k : ℝ) • u k‖ ^ 2 + 2 * ((b i : ℝ) * b j) * s
    have hf : Continuous f := by unfold f; fun_prop
    have hf0 : 0 < f 0 := by
      simp only [f, mul_zero, add_zero]
      positivity
    exact ((hf.tendsto 0).eventually (lt_mem_nhds hf0)).mono fun _ h => h.le
  filter_upwards [htr, Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0:ℝ) < 1/12)]
    with s ht hs b hb
  have he : |s| ≤ 1/12 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    exact hs.le
  rw [bump_eval (fun k l => (b k : ℝ) * b l), contracted_eval,
    mul_comm (b j : ℝ) (b i : ℝ), ← two_mul]
  have ho := odd_mass hb
  have hn : 0 ≤ mass b := Finset.sum_nonneg fun k _ => sq_nonneg _
  rcases (by omega : mass b = 1 ∨ mass b = 3 ∨ 4 ≤ mass b) with hm | hm | hm
  · have hz : b i = 0 ∨ b j = 0 := by
      by_contra! h
      have hh : 2 ≤ mass b := (pair_cost hij b h.1 h.2).1
      omega
    rw [unit_remainder hu b Finset.univ hm, hm]
    rcases hz with h | h <;> norm_num [h]
  · have hh := ht b hm
    rw [hm]
    push_cast
    linarith
  · linarith only [large_mass hm he hij, sq_nonneg ‖∑ k, (b k : ℝ) • u k‖]

end QubitSettings.SixOrbit
