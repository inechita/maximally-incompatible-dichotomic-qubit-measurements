import QubitMeasurements.Seven.ConeClip
import QubitMeasurements.Seven.ConeSplit

/-!
# Recognizing the surviving rays by their supports

In a finite sound covering family a member is a ray precisely when no
other member has strictly smaller support on the constrained coordinates.
This replaces a test for adjacency in the previous cone.
-/

namespace QubitSettings.Seven.Census.Cone

variable {L : Space} {D : Finset Word} {R : Finset Vec} {x y : Vec}

def Minimal (D : Finset Word) (R : Finset Vec) (x : Vec) : Prop :=
  ∀ y ∈ R, Along D x y → Along D y x

theorem Ray.minimal (hd : Separates L D) (hr : Sound L D R)
    (hx : Ray L D x) : Minimal D R x := by
  intro y hy ha
  obtain ⟨b, _, he⟩ := hx.scale hd (hr _ hy).1 (hr _ hy).2 ha
  intro j _ hj
  rw [he, Pi.smul_apply, hj, smul_zero]

theorem Ray.transfer (hd : Separates L D) (hx : Ray L D x)
    (hy : Feasible L D y) (hn : y ≠ 0) (ha : Along D x y) : Ray L D y := by
  obtain ⟨b, _, he⟩ := hx.scale hd hy hn ha
  refine ⟨hy, hn, fun z hz haz => ?_⟩
  obtain ⟨c, hc⟩ := hx.2.2 z hz (ha.trans haz)
  exact ⟨c * b, by rw [hc, he, mul_smul]⟩

theorem Covers.nearest (hd : Separates L D) (hr : Sound L D R)
    (hc : Covers L D R) (hx : Feasible L D x) (hn : x ≠ 0) :
    ∃ u ∈ R, Ray L D u ∧ Along D x u := by
  classical
  let T := R.filter (Ray L D)
  have hcov : Covers L D T := by
    intro y hy
    obtain ⟨u, hu, b, hb, he⟩ := hc _ hy
    refine ⟨u, Finset.mem_filter.mpr ⟨hu, hy.transfer hd (hr _ hu).1 (hr _ hu).2 ?_⟩, b, hb, he⟩
    intro j _ hj
    rw [he, Pi.smul_apply, smul_eq_mul] at hj
    exact (mul_eq_zero.mp hj).resolve_left hb.ne'
  have hs : Sound L D T := fun u hu => hr u (Finset.mem_filter.mp hu).1
  obtain ⟨c, hu, he⟩ := spans_of_covers hd hcov x hx
  obtain ⟨u, hut, hp⟩ := contributor hu he hn
  have hh := Finset.mem_filter.mp hut
  exact ⟨u, hh.1, hh.2, active_term hs hu he hut hp⟩

theorem ray_iff_minimal (hd : Separates L D) (hr : Sound L D R)
    (hc : Covers L D R) (hx : x ∈ R) : Ray L D x ↔ Minimal D R x := by
  refine ⟨fun h => h.minimal hd hr, fun hm => ?_⟩
  obtain ⟨u, hu, hray, ha⟩ := hc.nearest hd hr (hr _ hx).1 (hr _ hx).2
  exact hray.transfer hd (hr _ hx).1 (hr _ hx).2 (hm u hu ha)

end QubitSettings.Seven.Census.Cone
