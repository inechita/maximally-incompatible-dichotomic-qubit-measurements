import QubitMeasurements.Companion.Weighted

/-!
# Strict growth and full support for equal weights

Maley, *Extremal Binary Qubit Measurements*, §2, Lemma 2.2. Splitting a
nonzero column into two equal halves with opposite transverse perturbations
preserves the signed-sum bound and strictly increases the length sum.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace QubitSettings.Companion

variable {g : ℕ}

private lemma perpendicular (v : V) : ∃ w : V, ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 := by
  by_cases h : v 0 = 0
  · exact ⟨north, north_unit, by simp [PiLp.inner_apply, Fin.sum_univ_three, north, h]⟩
  let u : V := WithLp.toLp 2 ![-v 1, v 0, 0]
  have hu : u ≠ 0 := by
    intro he
    exact h (by simpa [u] using congrArg (fun y : V => y 1) he)
  have ho : ⟪v, u⟫ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, u]
    ring
  exact ⟨dir u, dir_unit hu, by rw [dir, real_inner_smul_right, ho, mul_zero]⟩

/-- The two choices of sign at the original column bound the residual sum. -/
private lemma residual {v r : V} (h : ∀ s : ℤˣ, ‖s • v + r‖ ≤ 1) :
    ‖r‖ ≤ √(1 - ‖v‖ ^ 2) := by
  have hp : ‖v + r‖ ≤ 1 := by simpa using h 1
  have hn : ‖-v + r‖ ≤ 1 := by simpa [Units.smul_def] using h (-1)
  have hp' := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hp
  have hn' := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hn
  rw [norm_add_sq_real] at hp'
  rw [norm_add_sq_real, norm_neg, inner_neg_left] at hn'
  apply Real.le_sqrt_of_sq_le
  linarith only [hp', hn']

private lemma split_column {v : V} (hv : v ≠ 0) :
    ∃ a b : V, ‖v‖ < ‖a‖ + ‖b‖ ∧
      ∀ r : V, (∀ s : ℤˣ, ‖s • v + r‖ ≤ 1) → ∀ s t : ℤˣ, ‖s • a + t • b + r‖ ≤ 1 := by
  obtain ⟨w, hw, ho⟩ := perpendicular v
  let c := (1 - √(1 - ‖v‖ ^ 2)) / 2
  have hc : 0 < c := by
    apply half_pos
    apply sub_pos.mpr
    exact (Real.sqrt_lt' one_pos).mpr (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hv)])
  let u := (2 : ℝ)⁻¹ • v
  let z := c • w
  have hz : ‖z‖ = c := by
    unfold z
    rw [norm_smul, Real.norm_of_nonneg hc.le, hw, mul_one]
  have huz : ⟪u, z⟫ = 0 := by simp [u, z, real_inner_smul_left, real_inner_smul_right, ho]
  refine ⟨u + z, u - z, ?_, ?_⟩
  · have ha : ‖u‖ < ‖u + z‖ := by
      apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_add_sq_real, huz, hz]
      nlinarith
    have hb : ‖u‖ < ‖u - z‖ := by
      apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sub_sq_real, huz, hz]
      nlinarith
    have hu : ‖u‖ = ‖v‖ / 2 := by
      unfold u
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), inv_mul_eq_div]
    linarith only [ha, hb, hu]
  · intro r h s t
    have hst : t = s ∨ t = -s := by
      rcases Int.units_eq_one_or s with hs | hs <;>
        rcases Int.units_eq_one_or t with ht | ht <;> simp [hs, ht]
    rcases hst with rfl | ht
    · have he : u + z + (u - z) = v := by
        rw [show u + z + (u - z) = u + u by abel]
        unfold u
        rw [← add_smul]
        norm_num
      rw [← smul_add, he]
      exact h _
    · have he : u + z - (u - z) = z + z := by abel
      have hneg : (-s) • (u - z) = -(s • (u - z)) := by simp [Units.smul_def]
      rw [ht, hneg, ← sub_eq_add_neg, ← smul_sub, he]
      apply (norm_add_le _ _).trans
      rw [norm_units_zsmul]
      have hzz := norm_add_le z z
      rw [hz] at hzz
      unfold c at hzz
      linarith only [hzz, residual h]

/-- Adding one setting strictly increases the equal-weight maximum. -/
theorem R_lt_succ (hg : 0 < g) : R g < R (g + 1) := by
  cases g with
  | zero => omega
  | succ g =>
    obtain ⟨x, hx, hl⟩ := (isGreatest_R (g + 1)).1
    have hpos : 0 < normSum x := by
      rw [hl, ← radius_one]
      exact radius_pos hg (fun _ => one_pos)
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! hn
      simp [normSum, hn] at hpos
    obtain ⟨a, b, hgain, hsplit⟩ := split_column hi
    let z := fun j : Fin g => x (i.succAbove j)
    let y : Fin (g + 2) → V := Fin.cons a (Fin.cons b z)
    have hy : maxSignedSum y ≤ 1 := by
      refine maxSignedSum_le_iff.mpr fun ε => ?_
      let η : Sign g := fun j => ε j.succ.succ
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [y, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
      apply hsplit
      intro s
      have h := maxSignedSum_le_iff.mp hx (i.insertNth s η)
      rw [Fin.sum_univ_succAbove _ i] at h
      simpa [z, η] using h
    refine lt_of_lt_of_le ?_ ((isGreatest_R (g + 2)).2 ⟨y, hy, rfl⟩)
    rw [← hl]
    unfold normSum
    rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [y, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
    exact add_lt_add_of_lt_of_le hgain le_rfl

/-- A zero column could be dropped without changing the length sum. -/
theorem equal_nonzero (hg : 2 ≤ g) {x : Fin g → V} (hx : maxSignedSum x ≤ 1)
    (hl : normSum x = R g) (i : Fin g) : x i ≠ 0 := by
  cases g with
  | zero => omega
  | succ g =>
    intro hi
    apply (R_lt_succ (g := g) (by omega)).not_ge
    rw [← hl]
    refine (isGreatest_R g).2 ⟨fun j => x (i.succAbove j), maxSignedSum_le_iff.mpr ?_, ?_⟩
    · intro ε
      have h := maxSignedSum_le_iff.mp hx (i.insertNth 1 ε)
      rw [Fin.sum_univ_succAbove _ i] at h
      simpa [hi] using h
    · unfold normSum
      rw [Fin.sum_univ_succAbove (fun j => ‖x j‖) i, hi, norm_zero, zero_add]

end QubitSettings.Companion
