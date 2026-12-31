import QubitMeasurements.Seven.CensusWalkGap

/-! Move an exact set without losing the tuple score or the cap. The strict score gap is enough for the filters in every orientation. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open Transport (Exact mask)
open CubeWinner (key)
open ContactRank (Realized Passes)

local notation "V" => EuclideanSpace ℝ (Fin 3)

def Above (S : Finset W) : Prop :=
  ∃ x : Fin 7 → V, (maxSignedSum x ≤ 1 ∧ R 6 < normSum x) ∧ Exact x S

variable {S : Finset W}

theorem above_iff (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (A : Finset W) :
    Above A ↔ Above (mask σ d A) :=
  Transport.inputs_iff σ d A (fun c l => c ≤ 1 ∧ R 6 < l)

theorem above_benchmark : Above (unpack key) := by
  obtain ⟨σ,d,h⟩ := CubeWinner.orbit_exact (x := witness)
    (related_iff_rotated.mp
      ⟨LinearIsometryEquiv.refl ℝ _,Equiv.refl _,fun _ => 1,by intro i; exact (one_smul ℤˣ _).symm⟩)
  exact (above_iff σ d _).mpr ⟨witness,⟨witness_cap.le,witness_length.symm ▸ six_lt_benchmark⟩,h⟩

theorem Orbit.above (h : Orbit key S) : Above S := by
  obtain ⟨σ,d,rfl⟩ := h
  exact (above_iff σ d _).mp above_benchmark

theorem Above.tests (h : Above S) (hc : 12 ≤ S.card) : Passes S ∧ Realized S := by
  obtain ⟨x,⟨hf,hg⟩,he⟩ := h
  exact gap_filters hf hg he hc

theorem Orbit.sixteen (h : Orbit key S) : S.card = 16 :=
  (orbit_card h).trans CubeWinner.sixteen.2

theorem Orbit.tests (h : Orbit key S) : Passes S ∧ Realized S :=
  h.above.tests (by rw [h.sixteen]; decide)

theorem Above.identify (h : Above S) (hc : 16 ≤ S.card) : Orbit key S := by
  have ht : 12 ≤ S.card := by omega
  obtain ⟨σ,d,a,ha⟩ := Arrangement.chamber_coverage (h.tests ht).2
  have h' := (above_iff σ d _).mp h
  have he := Transport.card_mask σ d S
  exact orbit_pull (large_orbit ha (h'.tests (by omega)).1 (by omega))

theorem sixteen_iff : (Above S ∧ 16 ≤ S.card) ↔ Orbit key S :=
  ⟨fun h => h.1.identify h.2,fun h => ⟨h.above,h.sixteen.ge⟩⟩

theorem signed_iff (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) :
    Orbit key (mask σ d S) ↔ Orbit key S := by
  rw [← sixteen_iff,← sixteen_iff,Transport.card_mask,← above_iff]

end QubitSettings.Seven.Census.Deletion
