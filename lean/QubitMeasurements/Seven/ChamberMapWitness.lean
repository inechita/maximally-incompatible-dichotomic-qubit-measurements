import QubitMeasurements.Seven.ChamberMapSound

/-! An exact certificate identifies sorted triples after a signed placement. The permutation maps table columns back to realization columns. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

open Transport (mask)

def Matches (f : Signs) (p : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (a : Fin 11) : Prop :=
  ∀ i j k, i < j → j < k →
    chi a i j k * (d i : ℤ) * (d j : ℤ) * (d k : ℤ) = alt f (p i) (p j) (p k)

def Placed (f : Signs) : Prop := ∃ p d a, Matches f p d a

theorem placed_membership {x : Cols} {f : Signs} {S : Finset (Fin 64)}
    (hx : Fits x f) (hs : Holds x S) (h : Placed f) : Covered S := by
  obtain ⟨p,d,a,ha⟩ := h
  let y : Cols := fun i => d i • x (p i)
  have hr : Relabel x y p.symm (fun i => d (p.symm i)) := fun i => by simp [y]
  refine ⟨_,_,a,membership ?_ (hr.holds hs)⟩
  intro i j k hij hjk
  have hp := hx.distinct (p.injective.ne hij.ne) (p.injective.ne (hij.trans hjk).ne)
    (p.injective.ne hjk.ne)
  rw [← ha i j k hij hjk] at hp
  simp only [y,det_units,Int.cast_mul,mul_assoc] at hp ⊢
  exact hp

theorem listed (a : Fin 11) : Placed (chi a) := by
  refine ⟨Equiv.refl _,fun _ => 1,a,?_⟩
  intro i j k hij hjk
  simp [alt,hij,hjk]


end QubitSettings.Seven.Census.Arrangement
