import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 3602. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 12 where
  seeds := ![seed003,seed010,seed021,seed022,seed040,seed064,seed090,seed154,seed156,seed157,seed228,seed246]
  tree := fork 2 [(39, fork 3 [(43, fork 5 [(57, fork 7 [(48, fork 0 [(31, fork 8 [(46, fork 9 [(30, fork 4 [(5, fork 6 [(60, fork 11 [(1, leaf)])]), (60, fork 10 [(5, fork 11 [(3, leaf)])])])])]), (46, fork 1 [(31, fork 9 [(14, fork 4 [(5, fork 6 [(60, fork 11 [(1, leaf)])]), (60, fork 10 [(5, fork 11 [(3, leaf)])])])])])])])])])]

theorem certified : pivots.Good 1 608871 := by decide +kernel

def nativeFamily : Thirteen.Family 12 1 608871 := certified.family

end

def source : Data 12 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,0,1],![0,-1,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,-1,0,0,0,0]],
    ![![0,-1,1,0,0,0,0],![-1,0,-1,0,0,0,0],![1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,-1,-1,0,0],![0,0,-1,0,1,0,0],![0,0,-1,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,-1,-1,0,0],![0,0,0,0,0,0,0],![0,-1,0,0,1,0,0],![0,-1,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,1,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![1,0,0,0,1,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-1,1],![0,0,0,0,0,0,0],![0,0,0,-1,0,0,-1],![0,0,0,1,0,-1,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-1,-1,0],![0,0,0,0,0,0,0],![0,0,-1,0,0,1,0],![0,0,-1,0,1,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0]],
    ![![0,1,0,0,0,0,1],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0]],
    ![![0,0,1,0,0,0,1],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0]],
    ![![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,-1,0,0],![0,0,0,0,0,0,0],![1,0,0,0,-1,0,0],![0,0,0,0,0,0,0],![-1,0,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]],
    ![1,1,1,1,1,1,1,1,1,1,1,1],
    ![-1,1,1,0,-1,0,1,1,1,1,1,1]⟩

def orientation : Place :=
  ⟨⟨![0,2,1,3,4,5,6], ![0,2,1,3,4,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,-1,1,1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![2,3,1,6,5,0,4], ![5,2,0,1,6,4,3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,-1,-1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 1 608871) =
      unpack 5188159991713890391 := by decide +kernel

def core : Finset (Fin 12) := {1,2,6,7,8,10}

def hot : Finset (Fin 12) := {0,3,4,5}

def paidRow : Fin 12 → Payment :=
  ![⟨88094565195,[(13553010030,![13,0,6,3,0,3,6]), (5872971013,![0,15,-11,0,0,0,11]), (160943,![0,0,2807,-1710,-2340,-540,-482]), (44265,![0,0,0,2127,-1226,-2874,1614]), (78195,![0,0,0,0,1589,1362,-756]), (113264440965,![0,0,0,0,0,1,0]), (101677427670,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,-1,1,0,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,-1,0,0])]⟩,
    ⟨120627390,[(180941085,![4,0,2,1,0,1,2]), (8041826,![0,15,-6,-5,-5,0,6]), (330486,![0,0,73,-55,-70,-15,-18]), (247,![0,0,0,1115,-532,-1647,1002]), (2628,![0,0,0,0,247,247,-67]), (120627390,![0,0,0,0,0,1,0]), (67395060,![0,0,0,0,0,0,1])]⟩,
    ⟨1381108344,[(49325298,![28,0,12,6,5,11,12]), (1381108344,![0,3,-2,0,0,0,2]), (1672044,![0,0,118,-60,-99,-33,-8]), (266007,![0,0,0,132,-89,-187,112]), (65667,![0,0,0,0,239,165,-104]), (72688,![0,0,0,0,0,159,-22]), (1137894296,![0,0,0,0,0,0,1])]⟩,
    ⟨142865471060,[(6211542220,![23,0,12,6,0,6,12]), (57146188424,![0,5,-3,0,0,0,3]), (27504984,![0,0,271,-175,-230,-60,-51]), (297505,![0,0,0,1772,-474,-2327,1667]), (1215435,![0,0,0,0,398,309,-181]), (5522438,![0,0,0,0,0,130,-33]), (75828596178,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,1,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨1,[(1,![1,0,1,0,-1,0,0])]⟩]

theorem grants : ∀ j, Grant (paidRow j) source (band core hot j) :=
  by decide +kernel

theorem paidCore : Paid source core hot Finset.univ :=
  fun j _ => ⟨_,grants j⟩

theorem rich_bound {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} {w : Fin 12 → ℝ}
    (h : Expansion source x w) (hp : ∀ j, 0 < w j)
    (hr : Rich w core hot) : normSum x < benchmark :=
  rich_strict h body (gap_of_positive body hp) (by decide +kernel)
    (Finset.subset_univ _) (fun i hi => (hi (Finset.mem_univ i)).elim) paidCore hr

def remainder : Prop :=
  ∀ i ∈ core, Scarce source core hot Finset.univ i

theorem reduced (h : remainder) :
    Nine.Canonical (· < benchmark) 5188159991713890391 := by
  refine Weighted.marked_canonical signs body ?_ key binding
  intro x w hex hgap hs
  exact solve (C := core) (D := hot) (E := Finset.univ) body (by decide +kernel)
    (Finset.subset_univ _) paidCore h hex hgap hs

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
