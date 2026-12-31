import QubitMeasurements.Seven.TenJoint837Cuts

/-! The six remaining least-index comparisons on the two exchanged cones.
Every location of a minimum is allowed, including non-unique minima. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837
open Thirteen.Loss

def Cut (j i : Fin 11) : Prop :=
  Scarce source core (hot.erase j) (Finset.univ.erase j) i

def Rest : Prop :=
  (Cut 1 2 ∧ Cut 1 8) ∧ (Cut 3 2 ∧ Cut 3 5 ∧ Cut 3 7 ∧ Cut 3 10)

theorem strict837_of_rest (h : Rest) :
    Nine.Canonical (· < benchmark) 5570710799361 := by
  obtain ⟨⟨a,b⟩,c,d,e,f⟩ := h
  apply reduced
  · intro i hi
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact closed_1_0
    · exact a
    · exact closed_1_5
    · exact closed_1_7
    · exact b
    · exact closed_1_10
  intro i hi
  simp only [core,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_3_0
  · exact c
  · exact d
  · exact e
  · exact closed_3_8
  · exact f

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed837_of_rest (h : Rest) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5570710799361))) :
    normSum x < benchmark :=
  Nine.signed (strict837_of_rest h) σ d hc he

theorem ratio837_of_rest (h : Rest) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 5570710799361))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio (strict837_of_rest h) σ d hx he

end QubitSettings.Seven.Census.Deletion.Ten.Joint837
