import QubitMeasurements.SixOrbit.Basis
import QubitMeasurements.SixOrbit.Partner

/-!
# Recovering the tetrahedral coordinate planes

For the equality case of Maley §6.1, one of the three orthogonal pairs
already determines a coordinate system. Every remaining vector has two
signed half inner products with this pair. After rotating the axes of the
pair by 45 degrees and rescaling, its coordinates are
zero or signed units. The final labeling is forced to be a permutation.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.SixOrbit

local notation "E" => EuclideanSpace ℝ (Fin 3)

private def digit (t : ℝ) : Prop := t = 0 ∨ t = 1 ∨ t = -1

private lemma last_digit {a b c : ℝ} (ha : digit a) (hb : digit b)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 2) (hn : a ≠ 0 ∨ b ≠ 0) : digit c := by
  have h' : c ^ 2 = 0 ∨ c ^ 2 = 1 := by
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp at hn
    all_goals norm_num at h
    all_goals first | left; rw [h]; norm_num | right; linarith
  rcases h' with hz | hone
  · exact .inl (sq_eq_zero_iff.mp hz)
  · exact .inr (sq_eq_one_iff.mp hone)

private lemma projection {r s : ℝ} (h : (r = 1 ∧ s = 0) ∨ (r = 0 ∧ s = 1) ∨
    ((r = 1/2 ∨ r = -(1/2)) ∧ (s = 1/2 ∨ s = -(1/2)))) :
    digit (r+s) ∧ digit (r-s) ∧ (r+s ≠ 0 ∨ r-s ≠ 0) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hr,hs⟩
  · norm_num [digit]
  · norm_num [digit]
  · rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num [digit]

/-- One orthogonal pair fixes the coordinate grid for all six vectors. -/
theorem grid {u : Fin 6 → E} (hu : ∀ i, ‖u i‖ = 1)
    (hc : ∀ i j, i ≠ j → ⟪u i, u j⟫ = 0 ∨ ⟪u i, u j⟫ = 1/2 ∨ ⟪u i, u j⟫ = -(1/2))
    (hp : ∀ i, ∃! j, i ≠ j ∧ ⟪u i, u j⟫ = 0) :
    ∃ O : E ≃ₗᵢ[ℝ] E, ∀ i,
      (∑ a : Fin 3, (√2 * O (u i) a) ^ 2) = 2 ∧
      ∀ a, √2 * O (u i) a = 0 ∨ √2 * O (u i) a = 1 ∨ √2 * O (u i) a = -1 := by
  obtain ⟨j, ⟨hj, ho⟩, hj'⟩ := hp 0
  obtain ⟨O, hO⟩ := align_pair (hu 0) (hu j) ho
  have ho' : ⟪u j, u 0⟫ = 0 := (real_inner_comm _ _).trans ho
  refine ⟨O, fun i => ?_⟩
  have hsum : (∑ a : Fin 3, (√2 * O (u i) a) ^ 2) = 2 := by
    have he : ‖O (u i)‖ = 1 := (O.norm_map _).trans (hu i)
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at he
    simp only [Real.norm_eq_abs, sq_abs] at he
    simp only [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), ← Finset.mul_sum, he, mul_one]
  refine ⟨hsum, ?_⟩
  have hproj : digit (√2 * O (u i) 0) ∧ digit (√2 * O (u i) 1) ∧
      (√2 * O (u i) 0 ≠ 0 ∨ √2 * O (u i) 1 ≠ 0) := by
    rw [(hO _).1, (hO _).2]
    apply projection
    by_cases hi : 0 = i
    · subst i
      exact .inl ⟨by rw [real_inner_self_eq_norm_sq, hu, one_pow], ho'⟩
    by_cases hi' : j = i
    · subst i
      exact .inr (.inl ⟨ho, by rw [real_inner_self_eq_norm_sq, hu, one_pow]⟩)
    refine .inr (.inr ⟨(hc 0 i hi).resolve_left ?_, (hc j i hi').resolve_left ?_⟩)
    · exact fun h => hi' (hj' i ⟨hi,h⟩).symm
    · exact fun h => hi ((hp j).unique ⟨hj.symm,ho'⟩ ⟨hi',h⟩)
  rw [Fin.sum_univ_three] at hsum
  intro a
  fin_cases a
  · exact hproj.1
  · exact hproj.2.1
  · exact last_digit hproj.1 hproj.2.1 hsum hproj.2.2

/-- A finite test on 27 triples. Entries 0,1,2 encode −1,0,1. -/
def ListsLines (T : Fin 6 → Fin 3 → ℤ) : Prop :=
  ∀ a b c : Fin 3, let w := fun k : Fin 3 => ((![a,b,c] k).val : ℤ) - 1
    (∑ k, w k ^ 2) = 2 → ∃ i : Fin 6, ∃ d : ℤˣ, ∀ k, w k = (d : ℤ) * T i k

private lemma label {T : Fin 6 → Fin 3 → ℤ} (hT : ListsLines T) (v : E)
    (hs : ∑ a : Fin 3, (√2 * v a) ^ 2 = 2)
    (hv : ∀ a, √2 * v a = 0 ∨ √2 * v a = 1 ∨ √2 * v a = -1) :
    ∃ i : Fin 6, ∃ d : ℤˣ, ∀ a, √2 * v a = ((d : ℤ) : ℝ) * (T i a : ℝ) := by
  have he (a) : ∃ t : Fin 3, √2 * v a = ((t.val : ℤ) - 1 : ℤ) := by
    rcases hv a with h | h | h
    · exact ⟨1, by norm_num [h]⟩
    · exact ⟨2, by norm_num [h]⟩
    · exact ⟨0, by norm_num [h]⟩
  choose t ht using he
  let w := fun k : Fin 3 => ((![t 0,t 1,t 2] k).val : ℤ) - 1
  have hw (a) : √2 * v a = (w a : ℝ) := by
    rw [ht]
    fin_cases a <;> rfl
  have hw' : ∑ a, w a ^ 2 = 2 := by
    simp only [hw] at hs
    exact_mod_cast hs
  obtain ⟨i, d, hd⟩ := hT (t 0) (t 1) (t 2) hw'
  refine ⟨i,d,fun a => ?_⟩
  rw [hw]
  exact_mod_cast hd a

/-- The coordinate labels are injective even after forgetting orientation. -/
theorem signed_labels {T : Fin 6 → Fin 3 → ℤ} (hT : ListsLines T)
    {u : Fin 6 → E} (hu : ∀ i, ‖u i‖ = 1)
    (hc : ∀ i j, i ≠ j → ⟪u i, u j⟫ = 0 ∨ ⟪u i, u j⟫ = 1/2 ∨ ⟪u i, u j⟫ = -(1/2))
    (hp : ∀ i, ∃! j, i ≠ j ∧ ⟪u i, u j⟫ = 0) :
    ∃ (O : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm (Fin 6)) (d : Fin 6 → ℤˣ),
      ∀ i a, √2 * O (u i) a = ((d i : ℤ) : ℝ) * (T (σ i) a : ℝ) := by
  obtain ⟨O,hO⟩ := grid hu hc hp
  choose f d hd using fun i => label hT _ (hO i).1 (hO i).2
  have hi : Function.Injective f := by
    intro i j hij
    refine no_repeated hu hc (d i * d j) (O.injective ?_)
    rw [Units.smul_def, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    ext a
    apply mul_left_cancel₀ (by positivity : (√2:ℝ) ≠ 0)
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Units.val_mul, Int.cast_mul]
    rw [mul_left_comm (√2) _ (O (u j) a), hd, hd, hij]
    rcases Int.units_eq_one_or (d j) with h | h <;> simp [h]
  exact ⟨O, Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), d, hd⟩

end QubitSettings.SixOrbit
