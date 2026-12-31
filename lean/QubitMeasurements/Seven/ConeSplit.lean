import QubitMeasurements.Seven.ConeBase

/-!
# Decomposition by decreasing coordinate support

At a nonzero feasible point x whose zero coordinates leave more than
one direction, choose an independent y preserving these zeros. The
smallest and largest ratios yᵢ / xᵢ on the support give two feasible
points, each with at least one additional zero. No perturbation of
the original constraints or assumption of a strict interior is needed.
-/

namespace QubitSettings.Seven.Census.Cone

variable {L : Space} {D : Finset Word} {R : Finset Vec}

private noncomputable def supportOn (D : Finset Word) (x : Vec) : Finset Word :=
  D.filter fun i => x i ≠ 0

private theorem support_drop {x y : Vec} {i : Word}
    (h : Along D x y) (hi : i ∈ supportOn D x) (hy : y i = 0) :
    (supportOn D y).card < (supportOn D x).card := by
  have hs : supportOn D y ⊆ supportOn D x := by
    intro j hj
    obtain ⟨hjD, hjy⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjD, fun hz => hjy (h j hjD hz)⟩
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset hs).mpr
    ⟨i, hi, fun hmem => (Finset.mem_filter.mp hmem).2 hy⟩

private theorem split_support (hd : Separates L D) {x : Vec} (hx : Feasible L D x)
    (hne : x ≠ 0) (hnr : ¬ Ray L D x) :
    ∃ (u v : Vec) (a : ℝ), 0 < a ∧ a • x = u + v ∧
      Feasible L D u ∧ Feasible L D v ∧
      (supportOn D u).card < (supportOn D x).card ∧
      (supportOn D v).card < (supportOn D x).card := by
  have hdir : ¬ ∀ y ∈ L, Along D x y → ∃ c : ℝ, y = c • x :=
    fun h => hnr ⟨hx, hne, h⟩
  push Not at hdir
  obtain ⟨y, hy, halong, hn⟩ := hdir
  have hs : (supportOn D x).Nonempty := by
    by_contra hempty
    apply hne
    refine hd x hx.1 fun i hi => ?_
    by_contra h
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
  have pos (i : Word) (hi : i ∈ supportOn D x) : 0 < x i := by
    obtain ⟨hiD, hix⟩ := Finset.mem_filter.mp hi
    exact lt_of_le_of_ne (hx.2 i hiD) (Ne.symm hix)
  let ratio (i : Word) := y i / x i
  obtain ⟨j, hj, hlo⟩ := Finset.exists_min_image _ ratio hs
  obtain ⟨k, hk, hhi⟩ := Finset.exists_max_image _ ratio hs
  have bounds (i : Word) (hi : i ∈ D) :
      ratio j * x i ≤ y i ∧ y i ≤ ratio k * x i := by
    by_cases hz : x i = 0
    · simp [hz, halong i hi hz]
    have hix : i ∈ supportOn D x := Finset.mem_filter.mpr ⟨hi, hz⟩
    exact ⟨(le_div_iff₀ (pos i hix)).mp (hlo i hix),
      (div_le_iff₀ (pos i hix)).mp (hhi i hix)⟩
  have hlt : ratio j < ratio k := by
    apply lt_of_le_of_ne (hlo k hk)
    intro eq
    apply hn (ratio j)
    apply sub_eq_zero.mp
    refine hd _ (L.sub_mem hy (L.smul_mem _ hx.1)) ?_
    intro i hi
    obtain ⟨ha, hb⟩ := bounds i hi
    rw [← eq] at hb
    exact sub_eq_zero.mpr (le_antisymm hb ha)
  refine ⟨y - ratio j • x, ratio k • x - y, ratio k - ratio j,
    sub_pos.mpr hlt, ?_, ⟨L.sub_mem hy (L.smul_mem _ hx.1), ?_⟩,
    ⟨L.sub_mem (L.smul_mem _ hx.1) hy, ?_⟩, ?_, ?_⟩
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
    ring
  · intro i hi
    exact sub_nonneg.mpr (bounds i hi).1
  · intro i hi
    exact sub_nonneg.mpr (bounds i hi).2
  · refine support_drop ?_ hj ?_
    · intro i hi hz
      simp [hz, halong i hi hz]
    · simp [ratio, div_mul_cancel₀ _ (pos j hj).ne']
  · refine support_drop ?_ hk ?_
    · intro i hi hz
      simp [hz, halong i hi hz]
    · simp [ratio, div_mul_cancel₀ _ (pos k hk).ne']

/-- Covering the one-dimensional sections suffices to generate every
feasible point, including points on proper faces and the origin. -/
theorem spans_of_covers (hd : Separates L D) (hr : Covers L D R) : Spans L D R := by
  classical
  intro x hx
  generalize hcard : (supportOn D x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hz : x = 0
    · exact ⟨fun _ => 0, fun _ _ => le_rfl, by simp [hz]⟩
    by_cases h : Ray L D x
    · obtain ⟨r, hR, a, ha, hxa⟩ := hr x h
      refine ⟨fun s => if s = r then a else 0, fun s _ => ?_, ?_⟩
      · change 0 ≤ (if s = r then a else (0 : ℝ))
        split
        · exact ha.le
        · exact le_rfl
      · simp [ite_smul, hR, hxa]
    obtain ⟨u, v, a, ha, he, hu, hv, lu, lv⟩ := split_support hd hx hz h
    rw [hcard] at lu lv
    obtain ⟨c, hc, hu'⟩ := ih _ lu u hu rfl
    obtain ⟨d, hd', hv'⟩ := ih _ lv v hv rfl
    refine ⟨fun r => a⁻¹ * (c r + d r), fun r hR =>
      mul_nonneg (inv_nonneg.mpr ha.le) (add_nonneg (hc r hR) (hd' r hR)), ?_⟩
    calc
      x = a⁻¹ • (a • x) := (inv_smul_smul₀ ha.ne' x).symm
      _ = _ := by
        rw [he, hu', hv']
        simp only [mul_smul, add_smul, Finset.smul_sum, Finset.sum_add_distrib, smul_add]

end QubitSettings.Seven.Census.Cone
