import QubitMeasurements.Seven.TenJoint3011Cuts
import QubitMeasurements.Seven.TenJoint3011Hard0

/-! The two exchanges at ID 3011. Each branch includes all six minimum
choices, allowing ties. Neither the reweighting nor the recombination
requires that the minimum remain positive. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011

theorem first : remainder 0 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_0_1
  · exact closed_0_4
  · exact closed_0_5
  · exact Hard0.closed_0_7
  · exact closed_0_8
  · exact closed_0_10

def Last : Prop :=
  Thirteen.Loss.Scarce source core (hot.erase 3) (Finset.univ.erase 3) 7

theorem second (h : Last) : remainder 3 := by
  intro i hi
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed_3_1
  · exact closed_3_4
  · exact closed_3_5
  · exact h
  · exact closed_3_8
  · exact closed_3_10

theorem strict3011_of_last (h : Last) : Nine.Canonical (· < benchmark) 1157442696424723229 :=
  reduced first (second h)

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed3011_of_last (h : Last) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1157442696424723229))) :
    normSum x < benchmark :=
  Nine.signed (strict3011_of_last h) σ d hc he

theorem ratio3011_of_last (h : Last) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 1157442696424723229))) :
    normSum x / maxSignedSum x < benchmark :=
  Nine.signed_ratio (strict3011_of_last h) σ d hx he

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011
