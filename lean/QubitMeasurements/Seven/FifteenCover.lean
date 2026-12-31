import QubitMeasurements.Seven.FifteenTable00
import QubitMeasurements.Seven.FifteenTable01
import QubitMeasurements.Seven.FifteenTable02
import QubitMeasurements.Seven.FifteenTable03
import QubitMeasurements.Seven.FifteenTable04
import QubitMeasurements.Seven.FifteenTable05
import QubitMeasurements.Seven.FifteenTable06
import QubitMeasurements.Seven.FifteenTable07
import QubitMeasurements.Seven.FifteenTable08
import QubitMeasurements.Seven.FifteenTable09
import QubitMeasurements.Seven.FifteenTable10

/-! Exhaustion and signed transport at exactly fifteen antipodal contact pairs. -/

namespace QubitSettings.Seven.Census.Deletion.Fifteen

open ContactRank (Passes)
open Transport (Exact mask)
local notation "W" => Fin 64
local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem complete (a : Fin 11) : Covered a := by
  fin_cases a
  · exact route0
  · exact route1
  · exact route2
  · exact route3
  · exact route4
  · exact route5
  · exact route6
  · exact route7
  · exact route8
  · exact route9
  · exact route10

theorem listed (a : Fin 11) (m : ℕ) (hp : Passes (kept a m))
    (hn : (kept a m).card = 15) : Listed (kept a m) :=
  complete a _ (subset a m) hp hn

/-- Transport the tuple to obtain all four filters in the new coordinates.
A bare combinatorial invariance assertion for the outside filter is unnecessary. -/
theorem inventory_of_gap {S : Finset W} (h : Above S) (hn : S.card = 15) : Listed S := by
  obtain ⟨σ,d,a,ha⟩ := Arrangement.chamber_coverage (h.tests (by omega)).2
  have h' := (above_iff σ d _).mp h
  have he := (Transport.card_mask σ d S).trans hn
  exact listed_pull (complete a _ ha (h'.tests (by omega)).1 he)

/-- The rank and strict-slack exclusions leave exactly two candidate orbits
in the fifteen-contact problem above the deletion value. -/
theorem two_orbits {x : Fin 7 → V} {S : Finset W} (hc : maxSignedSum x ≤ 1)
    (hg : R 6 < normSum x) (he : Exact x S) (hn : S.card = 15) :
    Orbit 613053263964668179 S ∨ Orbit 5478633404872283159 S := by
  obtain ⟨k,hk,ho⟩ := inventory_of_gap ⟨x,⟨hc,hg⟩,he⟩ hn
  have hcard := (orbit_card ho).symm.trans hn
  obtain ⟨σ,d,h⟩ := ho
  have hm := Minor.high_only_three hk σ d hc (by rwa [h]) hcard.ge
  simp only [Minor.lastThree,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact .inl ⟨σ,d,h⟩
  · have bad := CubeWinner.sixteen.2.symm.trans hcard
    exact False.elim ((by decide : (16 : ℕ) ≠ 15) bad)
  · exact .inr ⟨σ,d,h⟩

end QubitSettings.Seven.Census.Deletion.Fifteen
