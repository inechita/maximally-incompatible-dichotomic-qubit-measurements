import QubitMeasurements.Seven.CensusWalkLastRows

/-! Upper partition of the eleven tables. This covers all subsets with at least sixteen words, independently of how a deletion mask was chosen. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open ContactRank (Passes)
open CubeWinner (key)

theorem top (a : Fin 11) : Top a := by
  fin_cases a
  · exact top0
  · exact top1
  · exact top2
  · exact top3
  · exact top4
  · exact top5
  · exact top6
  · exact top7
  · exact top8
  · exact top9
  · exact top10

theorem shown_of_large {S : Finset W} {a : Fin 11} (hs : S ⊆ (template a).toFinset)
    (hp : Passes S) (hc : 16 ≤ S.card) : Shown S :=
  top a S hs hp (by omega)

theorem large_orbit {S : Finset W} {a : Fin 11} (hs : S ⊆ (template a).toFinset)
    (hp : Passes S) (hc : 16 ≤ S.card) : Orbit key S :=
  (shown_of_large hs hp hc).orbit

theorem card_le {S : Finset W} {a : Fin 11} (hs : S ⊆ (template a).toFinset)
    (hp : Passes S) : S.card ≤ 16 := by
  by_cases hc : 16 ≤ S.card
  · exact (orbit_card (large_orbit hs hp hc)).trans CubeWinner.sixteen.2 |>.le
  exact le_of_not_ge hc

theorem deletion_cases (a : Fin 11) (m : ℕ) (hp : Passes (kept a m)) :
    ((kept a m).card = 16 ∧ Orbit key (kept a m) ∧ Listed (kept a m)) ∨
    (12 ≤ (kept a m).card ∧ (kept a m).card ≤ 15) := by
  by_cases h : 16 ≤ (kept a m).card
  · have ho := large_orbit (subset a m) hp h
    exact .inl ⟨(orbit_card ho).trans CubeWinner.sixteen.2,ho,listed_of_winner ho⟩
  exact .inr ⟨hp.1,by omega⟩

end QubitSettings.Seven.Census.Deletion
