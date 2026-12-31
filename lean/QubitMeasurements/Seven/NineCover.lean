import QubitMeasurements.Seven.NineTable00
import QubitMeasurements.Seven.NineTable01
import QubitMeasurements.Seven.NineTable02
import QubitMeasurements.Seven.NineTable03
import QubitMeasurements.Seven.NineTable04
import QubitMeasurements.Seven.NineTable05
import QubitMeasurements.Seven.NineTable06
import QubitMeasurements.Seven.NineTable07
import QubitMeasurements.Seven.NineTable08
import QubitMeasurements.Seven.NineTable09
import QubitMeasurements.Seven.NineTable10

/-! Exhaustion and signed transport at exactly thirteen antipodal contact pairs. -/

namespace QubitSettings.Seven.Census.Deletion.Nine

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
    (hn : (kept a m).card = 13) : Listed (kept a m) :=
  complete a _ (subset a m) hp hn

/-- Transport the tuple to obtain all four filters in the new coordinates.
A bare combinatorial invariance assertion for the outside filter is unnecessary. -/
theorem inventory_of_gap {S : Finset W} (h : Above S) (hn : S.card = 13) : Listed S := by
  obtain ⟨σ,d,a,ha⟩ := Arrangement.chamber_coverage (h.tests (by omega)).2
  have h' := (above_iff σ d _).mp h
  have he := (Transport.card_mask σ d S).trans hn
  exact listed_pull (complete a _ ha (h'.tests (by omega)).1 he)

theorem membership {x : Fin 7 → V} {S : Finset W} (hc : maxSignedSum x ≤ 1)
    (hg : R 6 < normSum x) (he : Exact x S) (hn : S.card = 13) : Listed S :=
  inventory_of_gap ⟨x,⟨hc,hg⟩,he⟩ hn

end QubitSettings.Seven.Census.Deletion.Nine
