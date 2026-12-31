import QubitMeasurements.Seven.ChamberMapPerturb

/-! All required strict half-spaces survive together. The perturbed columns realize the prescribed signs only. They need not preserve any maximizing lengths or equalities. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

open Slack (word)

def Holds (x : Cols) (S : Finset (Fin 64)) : Prop :=
  ∀ t ∈ S, ∃ u : E, ∀ i, 0 < ⟪word t i • x i,u⟫

theorem tilt_holds {x : Cols} {S : Finset (Fin 64)} (h : Holds x S) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Holds (tilt x t) S := by
  unfold Holds
  refine eventually_all.mpr fun s => ?_
  by_cases hs : s ∈ S
  · obtain ⟨u,hu⟩ := h s hs
    have aux (i : Fin 7) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪word s i • tilt x t i,u⟫ := by
      have hc : Continuous (fun t => ⟪word s i • tilt x t i,u⟫) := by
        simp only [tilt,Units.smul_def]
        fun_prop
      exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt
        (by simpa [tilt] using hu i)
    filter_upwards [eventually_all.mpr aux] with t ht
    exact fun _ => ⟨u,ht⟩
  · exact Eventually.of_forall fun _ hm => (hs hm).elim

theorem generic_realization {S : Finset (Fin 64)} (h : ContactRank.Realized S) :
    ∃ x : Cols, Generic x ∧ Holds x S := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨t,ht,hs⟩ := ((tilt_generic x).and (tilt_holds (x := x) (S := S) hx)).exists
  exact ⟨tilt x t,ht,hs⟩

end QubitSettings.Seven.Census.Arrangement
