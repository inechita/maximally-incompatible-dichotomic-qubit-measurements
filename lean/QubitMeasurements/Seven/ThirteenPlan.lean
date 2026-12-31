import QubitMeasurements.Seven.ThirteenRay
import QubitMeasurements.Seven.FourteenDim

/-!
# Finite pivot trees for chamber cones

Every branch selects a unit pivot where the current generator can be
subtracted. Later pivots may use a row only if its nonnegativity is
preserved. Generators must vanish on all previously selected rows.
-/

namespace QubitSettings.Seven.Census.Thirteen

open Cone Interpolation

theorem bound {d : ℕ} (a : Fin 11) (m : ℕ)
    (h : (Finset.univ.filter (fun k : Fin 22 => m.testBit k.val)).card = d) :
    Module.finrank ℝ (sectionSpace a m) ≤ d := by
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
  simpa only [Module.finrank_pi, Fintype.card_coe, show D.card = d from h] using
    LinearMap.finrank_le_finrank_of_injective hi

/-- A depth-d tree chooses a generator and branches on the possible
minima among a nonempty list of rows. -/
def Plan (n : ℕ) : ℕ → Type
  | 0 => Unit
  | d + 1 => Fin n × List (Word × Plan n d)

def keep (ok : Word → Bool) (p : ℕ) (rows : List Word) (t : Word) : Bool :=
  ok t && (digit p t == 0 || rows.contains t)

def verify {n : ℕ} (p : Fin n → ℕ) :
    (d : ℕ) → Plan n d → List Word → (Word → Bool) → Bool
  | 0, _, _, _ => true
  | d + 1, (i, children), past, ok =>
    (!children.isEmpty && past.all (fun t => digit (p i) t == 0)) &&
      children.all fun b =>
        (ok b.1 && digit (p i) b.1 == 1) &&
          verify p d b.2 (b.1 :: past) (keep ok (p i) (children.map Prod.fst))

end QubitSettings.Seven.Census.Thirteen
