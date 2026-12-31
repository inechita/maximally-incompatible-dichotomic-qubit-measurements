import QubitMeasurements.Seven.ConeBase

/-!
# Exhaustive clipping of a coordinate cone

A point with positive new coordinate has exactly its old active equations.
At a new zero, either an old contributor already lies in the cutting plane
or two contributors straddle it. There is no generic-position assumption.
-/

namespace QubitSettings.Seven.Census.Cone

variable {L : Space} {D : Finset Word} {R : Finset Vec} {x : Vec}

def Sound (L : Space) (D : Finset Word) (R : Finset Vec) : Prop :=
  ∀ u ∈ R, Feasible L D u ∧ u ≠ 0

theorem Separates.insert (hd : Separates L D) (i : Word) : Separates L (insert i D) :=
  fun y hy h => hd y hy (fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Along.trans {u v : Vec} (h : Along D x u) (g : Along D u v) : Along D x v :=
  fun j hj e => g j hj (h j hj e)

theorem has_pos (hd : Separates L D) (h : Feasible L D x) (hne : x ≠ 0) :
    ∃ j ∈ D, 0 < x j := by
  by_contra! hn
  exact hne (hd x h.1 fun j hj => le_antisymm (hn j hj) (h.2 j hj))

theorem Ray.scale {y : Vec} (hd : Separates L D) (hx : Ray L D x)
    (hy : Feasible L D y) (hn : y ≠ 0) (ha : Along D x y) :
    ∃ b : ℝ, 0 < b ∧ x = b • y := by
  obtain ⟨c, hc⟩ := hx.2.2 y hy.1 ha
  obtain ⟨j, hj, hp⟩ := has_pos hd hy hn
  rw [hc, Pi.smul_apply, smul_eq_mul] at hp
  have hpos : 0 < c := pos_of_mul_pos_left hp (hx.1.2 j hj)
  exact ⟨c⁻¹, inv_pos.mpr hpos, by rw [hc, inv_smul_smul₀ hpos.ne']⟩

theorem coordinate {c : Vec → ℝ} (he : x = ∑ u ∈ R, c u • u) (j : Word) :
    x j = ∑ u ∈ R, c u * u j := by
  rw [he, Finset.sum_apply]
  rfl

theorem active_term {c : Vec → ℝ} (hr : Sound L D R)
    (hc : ∀ u ∈ R, 0 ≤ c u) (he : x = ∑ u ∈ R, c u • u)
    {u : Vec} (hu : u ∈ R) (hp : 0 < c u) : Along D x u := by
  intro j hj hz
  rw [coordinate he] at hz
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv =>
    mul_nonneg (hc v hv) ((hr v hv).1.2 j hj))).mp hz u hu
  exact (mul_eq_zero.mp h).resolve_left hp.ne'

theorem contributor {c : Vec → ℝ} (hc : ∀ u ∈ R, 0 ≤ c u)
    (he : x = ∑ u ∈ R, c u • u) (hne : x ≠ 0) : ∃ u ∈ R, 0 < c u := by
  by_contra! h
  apply hne
  rw [he]
  exact Finset.sum_eq_zero fun u hu => by rw [le_antisymm (h u hu) (hc u hu), zero_smul]

/-- Each old point that survives, and every cancelling positive combination
of opposite signs, suffice. Subsequent support pruning is independent. -/
noncomputable def cross (i : Word) (u v : Vec) : Vec := (-v i) • u + u i • v

theorem crossing (hd : Separates L D) {u v : Vec} {i : Word}
    (hu : Feasible L D u) (hv : Feasible L D v)
    (hp : 0 < u i) (hn : v i < 0) :
    Feasible L (insert i D) (cross i u v) ∧ cross i u v ≠ 0 := by
  have hm : cross i u v ∈ L := L.add_mem (L.smul_mem _ hu.1) (L.smul_mem _ hv.1)
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · intro j hj
    simp only [cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_of_eq (by ring)
    exact add_nonneg (mul_nonneg (neg_nonneg.mpr hn.le) (hu.2 j hj))
      (mul_nonneg hp.le (hv.2 j hj))
  · obtain ⟨j, hj, hjp⟩ := has_pos hd hu (fun h => by rw [h] at hp; exact lt_irrefl _ hp)
    have hpos : 0 < cross i u v j :=
      add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hn) hjp) (mul_nonneg hp.le (hv.2 j hj))
    intro he
    rw [he] at hpos
    exact lt_irrefl _ hpos

theorem clip_covers (hd : Separates L D) (hr : Sound L D R)
    (hc : Covers L D R) (hs : Spans L D R) (i : Word) {T : Finset Vec}
    (keep : ∀ u ∈ R, 0 ≤ u i → u ∈ T)
    (join : ∀ u ∈ R, ∀ v ∈ R, 0 < u i → v i < 0 → cross i u v ∈ T) :
    Covers L (insert i D) T := by
  intro x hx
  have hxi := hx.1.2 i (Finset.mem_insert_self _ _)
  have ho : Feasible L D x := ⟨hx.1.1, fun j hj => hx.1.2 j (Finset.mem_insert_of_mem hj)⟩
  by_cases hi : x i = 0
  case neg =>
    have hro : Ray L D x := by
      refine ⟨ho, hx.2.1, fun y hy h => hx.2.2 y hy ?_⟩
      intro j hj hj0
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hi hj0).elim
      exact h j hj hj0
    obtain ⟨u, hu, a, ha, he⟩ := hc x hro
    rw [he, Pi.smul_apply, smul_eq_mul] at hxi
    exact ⟨u, keep _ hu (nonneg_of_mul_nonneg_right hxi ha), a, ha, he⟩
  obtain ⟨c, hcn, he⟩ := hs x ho
  have hz := (coordinate he i).symm.trans hi
  by_cases hzero : ∃ u ∈ R, 0 < c u ∧ u i = 0
  · obtain ⟨u, hu, hcu, hui⟩ := hzero
    have ha := active_term hr hcn he hu hcu
    refine ⟨u, keep u hu hui.ge, hx.scale (hd.insert i) ⟨(hr u hu).1.1, ?_⟩ (hr u hu).2 ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hui.ge
      exact (hr u hu).1.2 j hj
    · intro j hj h
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hui
      exact ha j hj h
  have np : ∃ u ∈ R, 0 < c u ∧ 0 < u i := by
    by_contra! h
    have hn : ∀ u ∈ R, c u * u i ≤ 0 := by
      intro u hu
      rcases (hcn u hu).eq_or_lt with hh | hh
      · rw [← hh, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hh.le (h u hu hh)
    obtain ⟨u, hu, hcu⟩ := contributor hcn he hx.2.1
    exact hzero ⟨u, hu, hcu, (mul_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonpos hn).mp hz u hu)).resolve_left hcu.ne'⟩
  obtain ⟨u, hu, hcu, hui⟩ := np
  have nn : ∃ v ∈ R, 0 < c v ∧ v i < 0 := by
    by_contra! h
    have hn : ∀ v ∈ R, 0 ≤ c v * v i := by
      intro v hv
      rcases (hcn v hv).eq_or_lt with hh | hh
      · rw [← hh, zero_mul]
      exact mul_nonneg hh.le (h v hv hh)
    exact (mul_pos hcu hui).ne' ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hz u hu)
  obtain ⟨v, hv, hcv, hvi⟩ := nn
  have h := crossing hd (hr u hu).1 (hr v hv).1 hui hvi
  refine ⟨cross i u v, join u hu v hv hui hvi, hx.scale (hd.insert i) h.1 h.2 ?_⟩
  intro j hj hj0
  simp only [cross, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases Finset.mem_insert.mp hj with rfl | hj
  · ring
  rw [active_term hr hcn he hu hcu j hj hj0, active_term hr hcn he hv hcv j hj hj0]
  ring

end QubitSettings.Seven.Census.Cone
