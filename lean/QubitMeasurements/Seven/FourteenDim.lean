import QubitMeasurements.Seven.ConeCoverage

/-!
# Dimension bounds for sections of the fourteen-contact cones

The eight omitted samples determine every point of the original section.
A new zero equation cuts the dimension whenever it removes a known point.
-/

namespace QubitSettings.Seven.Census.Fourteen

open Cone Interpolation

def vanish (L : Space) (t : Fin 64) : Space where
  carrier := {x | x ∈ L ∧ x t = 0}
  zero_mem' := ⟨L.zero_mem, rfl⟩
  add_mem' := by
    rintro x y ⟨hx, hxt⟩ ⟨hy, hyt⟩
    exact ⟨L.add_mem hx hy, by simp [hxt, hyt]⟩
  smul_mem' := by
    rintro c x ⟨hx, hxt⟩
    exact ⟨L.smul_mem c hx, by simp [hxt]⟩

theorem mem_vanish {L : Space} {t : Fin 64} {x : Vec} :
    x ∈ vanish L t ↔ x ∈ L ∧ x t = 0 := Iff.rfl

theorem drop {L : Space} {t : Fin 64} {r : Vec} (hr : r ∈ L) (hne : r t ≠ 0) :
    Module.finrank ℝ (vanish L t) < Module.finrank ℝ L := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact ⟨fun _ hx => (mem_vanish.mp hx).1, fun h => hne (mem_vanish.mp (h hr)).2⟩

theorem bound (a : Fin 11) (m : ℕ)
    (h : (Finset.univ.filter (fun k : Fin 22 => m.testBit k.val)).card = 8) :
    Module.finrank ℝ (sectionSpace a m) ≤ 8 := by
  let D := Finset.univ.filter (fun k : Fin 22 => m.testBit k.val)
  let f : (sectionSpace a m) →ₗ[ℝ] (D → ℝ) :=
    { toFun := fun x k => x.val (tope a k.val)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply chamber_separates a m _ ((sectionSpace a m).sub_mem x.property y.property)
    intro s hs
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
    rw [Pi.sub_apply, sub_eq_zero]
    cases hk : m.testBit k.val with
    | true => exact congrFun he ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    | false =>
      have hz : tope a k ∈ retained a m := mem_retained.mpr ⟨k, hk, rfl⟩
      rw [(mem_section.mp x.property).2 _ hz, (mem_section.mp y.property).2 _ hz]
  simpa only [Module.finrank_pi, Fintype.card_coe, show D.card = 8 from h] using
    LinearMap.finrank_le_finrank_of_injective hi

end QubitSettings.Seven.Census.Fourteen
