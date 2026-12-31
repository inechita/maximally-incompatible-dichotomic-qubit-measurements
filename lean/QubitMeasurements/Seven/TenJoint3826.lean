import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 3826. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3826

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 13 where
  seeds := ![seed006,seed007,seed009,seed021,seed022,seed023,seed051,seed053,seed064,seed068,seed156,seed157,seed183]
  tree := fork 9 [(58, fork 11 [(30, fork 0 [(35, fork 8 [(57, fork 10 [(32, fork 1 [(19, fork 3 [(27, fork 4 [(23, fork 5 [(43, fork 7 [(7, leaf)])]), (43, fork 6 [(23, fork 7 [(15, leaf)])])])]), (27, fork 2 [(19, fork 4 [(11, fork 6 [(55, fork 7 [(15, leaf)])]), (55, fork 5 [(11, fork 7 [(7, leaf)])])])])])])]), (43, fork 1 [(19, fork 3 [(11, fork 6 [(23, fork 7 [(15, fork 8 [(41, fork 10 [(40, fork 12 [(35, leaf)])])])])])])])])])]

theorem certified : pivots.Good 0 608089 := by decide +kernel

def nativeFamily : Thirteen.Family 13 0 608089 := certified.family

end

def source : Data 13 :=
  ⟨![
    ![![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,-1,0,0],![0,0,0,0,0,0,0],![1,0,0,0,-1,0,0],![0,0,0,0,0,0,0],![-1,0,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,-1,-1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,1,0,0],![-1,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,1,0,0],![0,0,1,0,1,0,0],![0,0,1,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,-1,0,0,0],![0,-1,0,1,0,0,0],![0,-1,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,1,1,0,0],![0,0,0,0,0,0,0],![0,1,0,0,1,0,0],![0,1,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,0,1,0,0],![0,-1,0,0,-1,0,0],![0,0,0,0,0,0,0],![0,1,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-1,1],![0,0,0,0,0,0,0],![0,0,0,-1,0,0,-1],![0,0,0,1,0,-1,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,1,0,-1],![0,0,0,0,-1,-1,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,0,1],![0,-1,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,-1,0,0,0,0]],
    ![![0,1,0,0,0,0,1],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0]],
    ![![0,0,1,-1,-1,1,0],![0,0,-1,1,1,0,1],![1,-1,0,-1,-1,1,-1],![-1,1,-1,0,1,-1,1],![-1,1,-1,1,0,0,0],![1,0,1,-1,0,0,-1],![0,1,-1,1,0,-1,0]]],
    ![1,1,1,1,1,1,1,1,1,1,1,1,4],
    ![1,1,1,1,-1,0,0,1,0,1,-1,1,2]⟩

def orientation : Place :=
  ⟨⟨![1,0,2,3,4,5,6], ![1,0,2,3,4,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,1,-1,1,1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![3,2,1,4,0,5,6], ![4,2,1,0,3,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 0 608089) =
      unpack 7421932185923486983 := by decide +kernel

def core : Finset (Fin 13) := {0,2,3,7,9,11}

def hot : Finset (Fin 13) := {4,5,6,8,10,12}

def paidRow : Fin 13 → Payment :=
  ![⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨1,[(1,![1,0,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,-1,0,0])]⟩,
    ⟨661440205943748,[(34812642418092,![19,6,12,0,-6,6,6]), (1258288280172,![0,83,-62,0,50,-12,26]), (10541215751,![0,0,756,913,721,66,-60]), (674572789,![0,0,0,1297,385,-726,660]), (44111844,![0,0,0,0,11561,11106,-7974]), (30152829798,![0,0,0,0,0,148,-125]), (241336291357854,![0,0,0,0,0,0,1])]⟩,
    ⟨1505797909070,[(79252521530,![19,6,12,0,-6,6,6]), (276141190,![0,287,-281,-95,150,-36,78]), (41750790,![0,0,377,584,528,34,22]), (22439095,![0,0,0,356,12,-222,189]), (20557810,![0,0,0,0,823,750,-588]), (126667737,![0,0,0,0,0,130,-69]), (486488555238,![0,0,0,0,0,0,1])]⟩,
    ⟨7866271639669680,[(414014296824720,![19,6,12,0,-6,6,6]), (1352987898120,![0,306,-186,95,245,-36,78]), (357038473115,![0,0,432,461,287,54,-66]), (2599423573,![0,0,0,2335,1285,-702,138]), (3798030384,![0,0,0,0,4435,4206,-3078]), (195489936,![0,0,0,0,0,9073,-4290]), (6474913464056112,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,1,-1,0,1,0,0])]⟩,
    ⟨51301884170523730,[(2700099166869670,![19,6,12,0,-6,6,6]), (12796678515970,![0,211,-186,0,150,-36,78]), (2164423369170,![0,0,337,422,334,38,-12]), (82331590210,![0,0,0,1849,18,-1913,1757]), (6133689820,![0,0,0,0,9047,8100,-6384]), (2498060017,![0,0,0,0,0,4540,-2707]), (20407753923340497,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨81116873047440,[(16223374609488,![10,3,6,0,-3,3,3]), (188643890808,![0,86,-73,0,39,-9,46]), (1711832040,![0,0,551,516,363,75,-68]), (711195920,![0,0,0,621,376,-150,136]), (149739760,![0,0,0,0,2617,1767,-1718]), (24522255,![0,0,0,0,0,2528,-1239]), (89780463127665,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨3415198464216,[(126488832008,![27,6,17,-5,-11,11,6]), (2258729143,![0,168,-133,55,121,-22,87]), (76628937,![0,0,619,647,473,154,-81]), (271413,![0,0,0,5808,-4994,-9529,8931]), (22189293,![0,0,0,0,1166,901,-807]), (12401046,![0,0,0,0,0,569,-199]), (2730392113680,![0,0,0,0,0,0,1])]⟩]

theorem grants : ∀ j, Grant (paidRow j) source (band core hot j) :=
  by decide +kernel

theorem paidCore : Paid source core hot Finset.univ :=
  fun j _ => ⟨_,grants j⟩

theorem rich_bound {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} {w : Fin 13 → ℝ}
    (h : Expansion source x w) (hp : ∀ j, 0 < w j)
    (hr : Rich w core hot) : normSum x < benchmark :=
  rich_strict h body (gap_of_positive body hp) (by decide +kernel)
    (Finset.subset_univ _) (fun i hi => (hi (Finset.mem_univ i)).elim) paidCore hr

def remainder (j : Fin 13) : Prop :=
  ∀ i ∈ core, Scarce source core (hot.erase j) (Finset.univ.erase j) i

theorem reduced (h₁ : remainder 5) (h₂ : remainder 6) :
    Nine.Canonical (· < benchmark) 7421932185923486983 := by
  refine Weighted.marked_canonical signs body ?_ key binding
  refine Thirteen.Loss.exchange (C := {5,6}) (D := {4,7}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 13)).erase 5,
        Grant (paidRow i) source (band core (hot.erase 5) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 5) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₁ hex hgap hs
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 13)).erase 6,
        Grant (paidRow i) source (band core (hot.erase 6) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 6) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₂ hex hgap hs

end QubitSettings.Seven.Census.Deletion.Ten.Joint3826
