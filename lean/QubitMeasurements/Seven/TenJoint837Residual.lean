import QubitMeasurements.Seven.TenJoint837Cuts
import QubitMeasurements.Seven.TenJoint837Case1n8
import QubitMeasurements.Seven.TenJoint837Case3n5
import QubitMeasurements.Seven.TenJoint837Case3n7
import QubitMeasurements.Seven.TenJoint837Case3n10

/-! The two remaining scarcity branches at ID 837 share the same least
core ray. Transport and recombination include ties. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837

def Last (j : Fin 11) : Prop :=
  Thirteen.Loss.Scarce source core (hot.erase j) (Finset.univ.erase j) 2

theorem first (h : Last 1) : remainder 1 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_1_0
  · exact h
  · exact closed_1_5
  · exact closed_1_7
  · exact Case1_8.closed_1_8
  · exact closed_1_10

theorem second (h : Last 3) : remainder 3 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_3_0
  · exact h
  · exact Case3_5.closed_3_5
  · exact Case3_7.closed_3_7
  · exact closed_3_8
  · exact Case3_10.closed_3_10

theorem strict837_of_last (h₁ : Last 1) (h₂ : Last 3) : Nine.Canonical (· < benchmark) 5570710799361 :=
  reduced (first h₁) (second h₂)

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed837_of_last (h₁ : Last 1) (h₂ : Last 3) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5570710799361))) :
    normSum x < benchmark :=
  Nine.signed (strict837_of_last h₁ h₂) σ d hc he

theorem ratio837_of_last (h₁ : Last 1) (h₂ : Last 3) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 5570710799361))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio (strict837_of_last h₁ h₂) σ d hx he

end QubitSettings.Seven.Census.Deletion.Ten.Joint837
