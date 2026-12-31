import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 2143. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2143

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 12 where
  seeds := ![seed007,seed009,seed021,seed022,seed023,seed051,seed053,seed064,seed068,seed156,seed157,seed228]
  tree := fork 7 [(57, fork 8 [(58, fork 9 [(32, fork 10 [(30, fork 11 [(1, fork 0 [(19, fork 2 [(27, fork 3 [(23, fork 4 [(43, fork 6 [(7, leaf)])]), (43, fork 5 [(23, fork 6 [(15, leaf)])])])]), (27, fork 1 [(19, fork 3 [(11, fork 5 [(55, fork 6 [(15, leaf)])]), (55, fork 4 [(11, fork 6 [(7, leaf)])])])])])])])])])]

theorem certified : pivots.Good 0 607835 := by decide +kernel

def nativeFamily : Thirteen.Family 12 0 607835 := certified.family

end

def source : Data 12 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,-1,0,1,0,0],![0,-1,0,0,-1,0,0],![0,0,0,0,0,0,0],![0,1,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,1,0,0,0],![0,-1,0,-1,0,0,0],![0,1,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,-1,1,0,0],![0,0,0,0,0,0,0],![0,-1,0,0,-1,0,0],![0,1,0,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,-1,1,0,0],![0,0,-1,0,-1,0,0],![0,0,1,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,-1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,-1,0,0,0],![-1,0,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,1,-1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,-1,0,0],![-1,0,0,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,-1,0,0],![0,0,0,0,0,0,0],![1,0,0,0,-1,0,0],![0,0,0,0,0,0,0],![-1,0,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,0,0,0],![0,0,0,1,0,0,-1],![0,0,0,-1,0,-1,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,1,0,-1],![0,0,0,0,-1,-1,0]],
    ![![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,0,0,0,1,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,0,0,0,0,1],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0]]],
    ![1,1,1,1,1,1,1,1,1,1,1,1],
    ![1,0,0,-1,1,1,1,0,1,1,0,1]⟩

def orientation : Place :=
  ⟨⟨![0,1,2,3,4,6,5], ![0,1,2,3,4,6,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,1,1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![2,0,3,5,1,6,4], ![1,4,0,2,6,3,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,1,-1,-1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 0 607835) =
      unpack 36029639369425831 := by decide +kernel

def core : Finset (Fin 12) := {0,4,5,8,9,11}

def hot : Finset (Fin 12) := {1,2,3,7,10}

def paidRow : Fin 12 → Payment :=
  ![⟨1,[(1,![0,1,-1,0,1,0,0])]⟩,
    ⟨1505797909070,[(79252521530,![19,6,12,0,-6,6,6]), (276141190,![0,287,-281,95,150,-36,78]), (41750790,![0,0,377,-584,528,34,22]), (22439095,![0,0,0,356,-12,222,-189]), (20557810,![0,0,0,0,823,750,-588]), (126667737,![0,0,0,0,0,130,-69]), (486488555238,![0,0,0,0,0,0,1])]⟩,
    ⟨7866271639669680,[(414014296824720,![19,6,12,0,-6,6,6]), (1352987898120,![0,306,-186,-95,245,-36,78]), (357038473115,![0,0,432,-461,287,54,-66]), (2599423573,![0,0,0,2335,-1285,702,-138]), (3798030384,![0,0,0,0,4435,4206,-3078]), (195489936,![0,0,0,0,0,9073,-4290]), (6474913464056112,![0,0,0,0,0,0,1])]⟩,
    ⟨661440205943748,[(34812642418092,![19,6,12,0,-6,6,6]), (1258288280172,![0,83,-62,0,50,-12,26]), (10541215751,![0,0,756,-913,721,66,-60]), (674572789,![0,0,0,1297,-385,726,-660]), (44111844,![0,0,0,0,11561,11106,-7974]), (30152829798,![0,0,0,0,0,148,-125]), (241336291357854,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,0,-1,0,0])]⟩,
    ⟨51301884170523730,[(2700099166869670,![19,6,12,0,-6,6,6]), (12796678515970,![0,211,-186,0,150,-36,78]), (2164423369170,![0,0,337,-422,334,38,-12]), (82331590210,![0,0,0,1849,-18,1913,-1757]), (6133689820,![0,0,0,0,9047,8100,-6384]), (2498060017,![0,0,0,0,0,4540,-2707]), (20407753923340497,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨131528744414760,[(5480364350615,![24,11,12,0,-6,11,6]), (16359296569,![0,335,-276,0,210,-1,78]), (1909026504,![0,0,617,-670,470,52,-36]), (1251514440,![0,0,0,511,-294,104,-72]), (3090503640,![0,0,0,0,583,636,-474]), (38385741840,![0,0,0,0,0,89,-60]), (45423007134120,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩]

theorem grants : ∀ j, Grant (paidRow j) source (band core hot j) :=
  by decide +kernel

theorem paidCore : Paid source core hot Finset.univ :=
  fun j _ => ⟨_,grants j⟩

theorem rich_bound {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} {w : Fin 12 → ℝ}
    (h : Expansion source x w) (hp : ∀ j, 0 < w j)
    (hr : Rich w core hot) : normSum x < benchmark :=
  rich_strict h body (gap_of_positive body hp) (by decide +kernel)
    (Finset.subset_univ _) (fun i hi => (hi (Finset.mem_univ i)).elim) paidCore hr

def remainder (j : Fin 12) : Prop :=
  ∀ i ∈ core, Scarce source core (hot.erase j) (Finset.univ.erase j) i

theorem reduced (h₁ : remainder 1) (h₂ : remainder 2) :
    Nine.Canonical (· < benchmark) 36029639369425831 := by
  refine Weighted.marked_canonical signs body ?_ key binding
  refine Thirteen.Loss.exchange (C := {1,2}) (D := {0,3}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 12)).erase 1,
        Grant (paidRow i) source (band core (hot.erase 1) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 1) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₁ hex hgap hs
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 12)).erase 2,
        Grant (paidRow i) source (band core (hot.erase 2) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 2) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₂ hex hgap hs

end QubitSettings.Seven.Census.Deletion.Ten.Joint2143
