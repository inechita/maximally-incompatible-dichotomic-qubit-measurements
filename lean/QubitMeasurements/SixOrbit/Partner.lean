import QubitMeasurements.Basic

/-!
# The orthogonal partner of each unit vector

The frame inequality is sharp at constant weights. Varying just one
weight determines the sum of the squared inner products in its row.
The three possible off-diagonal values then force exactly one zero.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.SixOrbit

/-- At equality, the squared inner products in each row sum to two. -/
lemma frame_row_sum {u : Fin 6 → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ i, ‖u i‖ = 1)
    (he : ∑ i, ∑ j, ⟪u i, u j⟫ ^ 2 = 12)
    (hframe : ∀ l : Fin 6 → ℝ,
      (∑ i, l i) ^ 2 ≤ 3 * ∑ i, ∑ j, l i * l j * ⟪u i, u j⟫ ^ 2)
    (i : Fin 6) : ∑ j, ⟪u i, u j⟫ ^ 2 = 2 := by
  let g (a b : Fin 6) := ⟪u a, u b⟫ ^ 2
  let r := ∑ j, g i j
  have hdiag : g i i = 1 := by simp [g, hu]
  have hcol : ∑ j, g j i = r := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold g
    rw [real_inner_comm]
  have htotal : ∑ a, ∑ b, g a b = 12 := he
  have bound (t : ℝ) : (6 + t) ^ 2 ≤ 3 * (12 + 2 * t * r + t ^ 2) := by
    let l := fun j : Fin 6 => 1 + if j = i then t else 0
    have hl : ∑ j, l j = 6 + t := by simp [l, Finset.sum_add_distrib]
    have weighted (f : Fin 6 → ℝ) : ∑ j, l j * f j = (∑ j, f j) + t * f i := by
      simp [l, add_mul, ite_mul, Finset.sum_add_distrib]
    have expand (a : Fin 6) :
        ∑ b, l a * l b * g a b = l a * ((∑ b, g a b) + t * g a i) := by
      simp only [mul_assoc, ← Finset.mul_sum, weighted]
    have ht := hframe l
    rw [hl] at ht
    change (6 + t) ^ 2 ≤ 3 * ∑ a, ∑ b, l a * l b * g a b at ht
    simp only [expand] at ht
    rw [weighted, Finset.sum_add_distrib, ← Finset.mul_sum, htotal, hcol, hdiag] at ht
    change (6 + t) ^ 2 ≤ 3 * (12 + t * r + t * (r + t * 1)) at ht
    linarith only [ht]
  have hz : (r - 2) ^ 2 = 0 := by
    nlinarith only [bound (2 - r), sq_nonneg (r - 2)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- Each of the six indices has a unique distinct orthogonal partner. -/
theorem unique_partner {u : Fin 6 → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ i, ‖u i‖ = 1)
    (hc : ∀ i j, i ≠ j → ⟪u i, u j⟫ = 0 ∨ ⟪u i, u j⟫ = 1/2 ∨ ⟪u i, u j⟫ = -(1/2))
    (he : ∑ i, ∑ j, ⟪u i, u j⟫ ^ 2 = 12)
    (hframe : ∀ l : Fin 6 → ℝ,
      (∑ i, l i) ^ 2 ≤ 3 * ∑ i, ∑ j, l i * l j * ⟪u i, u j⟫ ^ 2)
    (i : Fin 6) : ∃! j, i ≠ j ∧ ⟪u i, u j⟫ = 0 := by
  classical
  let p := fun j => i ≠ j ∧ ⟪u i, u j⟫ = 0
  have indicator (j : Fin 6) : (if p j then (1 : ℝ) else 0) =
      1 + (if j = i then 3 else 0) - 4 * ⟪u i, u j⟫ ^ 2 := by
    by_cases h : j = i
    · subst j
      norm_num [p, hu]
    have hij : i ≠ j := Ne.symm h
    rcases hc i j hij with h' | h' | h' <;> norm_num [p, h, hij, h']
  have hs : ((Finset.univ.filter p).card : ℝ) = 1 := by
    rw [← Finset.sum_boole (R := ℝ) p]
    rw [Finset.sum_congr rfl (fun j _ => indicator j)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      frame_row_sum hu he hframe i]
    norm_num
  have hone : (Finset.univ.filter p).card = 1 := by exact_mod_cast hs
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hone
  have key (k : Fin 6) : p k ↔ k = j := by
    have hk : k ∈ Finset.univ.filter p ↔ k ∈ ({j} : Finset (Fin 6)) := by rw [hj]
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hk
  exact ⟨j, (key j).mpr rfl, fun k hk => (key k).mp hk⟩

end QubitSettings.SixOrbit
