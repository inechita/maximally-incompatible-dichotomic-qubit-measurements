import QubitMeasurements.Seven.ConePrune

/-!
# Finite integer clipping with exact coverage

The update keeps old generators on the boundary, forms all straddling
intersections, then discards strictly nonminimal supports. Directions
are represented up to positive scaling. No gcd or numerical rank test
is needed in the coverage proof.
-/

namespace QubitSettings.Seven.Census.Cone

abbrev ZVec := Word → ℤ

def zCross (i : Word) (u v : ZVec) : ZVec :=
  fun j => -v i * u j + u i * v j

def candidates (i : Word) (R : Finset ZVec) : Finset ZVec :=
  R.filter (fun u => 0 ≤ u i) ∪
    (((R.filter (fun u => 0 < u i)) ×ˢ (R.filter (fun v => v i < 0))).image
      fun p => zCross i p.1 p.2)

def included (D : Finset Word) (x y : ZVec) : Bool :=
  decide (∀ j ∈ D, x j = 0 → y j = 0)

def prune (D : Finset Word) (R : Finset ZVec) : Finset ZVec :=
  R.filter fun x => ∀ y ∈ R, included D x y = true → included D y x = true

def clip (D : Finset Word) (i : Word) (R : Finset ZVec) : Finset ZVec :=
  prune (insert i D) (candidates i R)

def run (D : Finset Word) (R : Finset ZVec) : List Word → Finset ZVec
  | [] => R
  | i :: is => run (insert i D) (clip D i R) is

noncomputable def liftZ (u : ZVec) : Vec := fun j => u j

noncomputable def lifted (R : Finset ZVec) : Finset Vec := R.image liftZ

structure Complete (L : Space) (D : Finset Word) (R : Finset ZVec) : Prop where
  separates : Separates L D
  rays : ∀ x ∈ lifted R, Ray L D x
  covers : Covers L D (lifted R)

variable {L : Space} {D : Finset Word} {R : Finset ZVec}

theorem Complete.sound (h : Complete L D R) : Sound L D (lifted R) :=
  fun x hx => ⟨(h.rays x hx).1, (h.rays x hx).2.1⟩

theorem Complete.spans (h : Complete L D R) : Spans L D (lifted R) :=
  spans_of_covers h.separates h.covers

theorem lift_cross (i : Word) (u v : ZVec) :
    liftZ (zCross i u v) = cross i (liftZ u) (liftZ v) := by
  funext j
  simp [liftZ, zCross, cross]

theorem included_iff (D : Finset Word) (x y : ZVec) :
    included D x y = true ↔ Along D (liftZ x) (liftZ y) := by
  simp [included, Along, liftZ]

theorem mem_prune (x : ZVec) :
    x ∈ prune D R ↔ x ∈ R ∧ Minimal D (lifted R) (liftZ x) := by
  simp [prune, included_iff, Minimal, lifted]

theorem prune_complete (hd : Separates L D) (hs : Sound L D (lifted R))
    (hc : Covers L D (lifted R)) : Complete L D (prune D R) := by
  constructor
  · exact hd
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    have hm := (mem_prune u).mp hu
    exact (ray_iff_minimal hd hs hc (Finset.mem_image_of_mem _ hm.1)).mpr hm.2
  · intro y hy
    obtain ⟨r, hr, a, ha, h⟩ := hc y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    have hh := hs _ (Finset.mem_image_of_mem liftZ hu)
    have hray : Ray L D (liftZ u) := by
      refine hy.transfer hd hh.1 hh.2 ?_
      intro j _ hj
      rw [h, Pi.smul_apply, smul_eq_mul] at hj
      exact (mul_eq_zero.mp hj).resolve_left ha.ne'
    exact ⟨_, Finset.mem_image_of_mem liftZ ((mem_prune u).mpr
      ⟨hu, hray.minimal hd hs⟩), a, ha, h⟩

theorem Complete.clip (h : Complete L D R) (i : Word) :
    Complete L (insert i D) (Cone.clip D i R) := by
  apply prune_complete (h.separates.insert i)
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_union.mp hw with hk | hj
    · obtain ⟨hu, hp⟩ := Finset.mem_filter.mp hk
      have hm := h.sound _ (Finset.mem_image_of_mem liftZ hu)
      refine ⟨⟨hm.1.1, ?_⟩, hm.2⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [liftZ]; exact_mod_cast hp
      exact hm.1.2 j hj
    · obtain ⟨⟨u,v⟩, hp, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
      obtain ⟨hu, hu'⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
      rw [lift_cross]
      exact crossing h.separates (h.sound _ (Finset.mem_image_of_mem liftZ hu)).1
        (h.sound _ (Finset.mem_image_of_mem liftZ hv)).1
        (Int.cast_pos.mpr hu') (Int.cast_lt_zero.mpr hv')
  · apply clip_covers h.separates h.sound h.covers h.spans i
    · intro x hx hxi
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image_of_mem _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hu, by unfold liftZ at hxi; exact_mod_cast hxi⟩))
    · intro x hx y hy hp hn
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      rw [← lift_cross]
      exact Finset.mem_image_of_mem _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hu, Int.cast_pos.mp hp⟩,
           Finset.mem_filter.mpr ⟨hv, Int.cast_lt_zero.mp hn⟩⟩, rfl⟩))

/-- Any order works. The statement also permits repeated inequalities. -/
theorem Complete.run (h : Complete L D R) (is : List Word) :
    Complete L (D ∪ is.toFinset) (Cone.run D R is) := by
  induction is generalizing D R with
  | nil => simpa [Cone.run]
  | cons i is ih =>
    have he : D ∪ (i :: is).toFinset = insert i D ∪ is.toFinset := by
      ext j
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rw [he, Cone.run]
    exact ih (h.clip i)

end QubitSettings.Seven.Census.Cone
