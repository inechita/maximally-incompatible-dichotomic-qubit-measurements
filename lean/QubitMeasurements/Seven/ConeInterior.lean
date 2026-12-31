import QubitMeasurements.Seven.ConeBase

/-!
# Strict coefficients on every generator

Subtract a common positive multiple of the sum of the generators. Only
coordinates positive on that sum can limit the step. An exact contact,
even one of zero price, remains fixed. No full dimension or independence
of the generators is required.
-/

namespace QubitSettings.Seven.Census.Cone

/-- A small step backwards along a vector vanishing at the active
coordinates preserves feasibility, including for an empty constraint set. -/
theorem feasible_step {L : Space} {D : Finset Word} {x y : Vec}
    (hx : Feasible L D x) (hy : y ∈ L) (ha : Along D x y) :
    ∃ t : ℝ, 0 < t ∧ Feasible L D (x - t • y) := by
  let S := D.filter fun i => 0 < y i
  have hstep : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ S, t ≤ x i / y i := by
    by_cases hS : S.Nonempty
    · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S (fun i => x i / y i) hS
      obtain ⟨hjD, hyj⟩ := Finset.mem_filter.mp hj
      have hxj : 0 < x j :=
        lt_of_le_of_ne (hx.2 j hjD) (fun he => hyj.ne' (ha j hjD he.symm))
      exact ⟨x j / y j, div_pos hxj hyj, hmin⟩
    · exact ⟨1, one_pos, fun i hi => (hS ⟨i, hi⟩).elim⟩
  obtain ⟨t, ht, hb⟩ := hstep
  refine ⟨t, ht, L.sub_mem hx.1 (L.smul_mem t hy), ?_⟩
  intro i hi
  change 0 ≤ x i - t * y i
  apply sub_nonneg.mpr
  by_cases hp : 0 < y i
  · exact (le_div_iff₀ hp).mp (hb i (Finset.mem_filter.mpr ⟨hi, hp⟩))
  · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hp)).trans (hx.2 i hi)

/-- Every generator of the covered cone can be assigned a strictly positive
coefficient simultaneously at an exact contact list. -/
theorem strict_coefficients {L : Space} {R : Finset Vec} {A : Finset Word} {x : Vec}
    (hr : ∀ r ∈ R, Feasible L Finset.univ r) (hv : ∀ r ∈ R, ∀ i ∈ A, r i = 0)
    (hs : Spans L Finset.univ R) (hx : x ∈ L) (he : Strict x A) :
    ∃ c : Vec → ℝ, (∀ r ∈ R, 0 < c r) ∧ x = ∑ r ∈ R, c r • r := by
  let y : Vec := ∑ r ∈ R, r
  have hy : y ∈ L := L.sum_mem fun r h => (hr r h).1
  have ha : Along Finset.univ x y := by
    intro i _ hi
    unfold y
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun r h => hv r h i ((he i).2.mp hi)
  obtain ⟨t, ht, hsub⟩ := feasible_step ⟨hx, fun i _ => (he i).1⟩ hy ha
  obtain ⟨c, hc, h⟩ := hs _ hsub
  refine ⟨fun r => c r + t, fun r h => add_pos_of_nonneg_of_pos (hc r h) ht, ?_⟩
  have hm : t • y = ∑ r ∈ R, t • r := by unfold y; rw [Finset.smul_sum]
  simp only [add_smul, Finset.sum_add_distrib]
  rw [← h, ← hm, sub_add_cancel]

end QubitSettings.Seven.Census.Cone
