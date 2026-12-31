import QubitMeasurements.Seven.CensusWalkCover
import QubitMeasurements.Seven.PositiveInventory

/-! Identify the actual benchmark key in the existing strict-slack inventory. Only the indicated list path is reduced. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open CubeWinner (key)
open QubitSettings.Seven.Census.Positive (accepted inventory)

theorem benchmark_record : key ∈ accepted := by
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨⟨615305063778353427,6,665857,63,408597,809074,
    39652766920289354974312267777⟩,?_,rfl⟩
  simp only [Positive.list5934,Positive.list5240,Positive.list4600,List.mem_append]
  iterate 11 left
  right
  exact List.mem_iff_getElem?.mpr ⟨7,rfl⟩

theorem benchmark_in_inventory : key ∈ inventory :=
  Finset.mem_union.mpr (.inl benchmark_record)

def Listed (S : Finset W) : Prop := ∃ k ∈ inventory, Orbit k S

theorem listed_of_winner {S : Finset W} (h : Orbit key S) : Listed S :=
  ⟨key,benchmark_in_inventory,h⟩

theorem listed_pull {S : Finset W} {σ : Equiv.Perm (Fin 7)} {d : Fin 7 → ℤˣ}
    (h : Listed (Transport.mask σ d S)) : Listed S := by
  obtain ⟨k,hk,e⟩ := h
  exact ⟨k,hk,orbit_pull e⟩

end QubitSettings.Seven.Census.Deletion
