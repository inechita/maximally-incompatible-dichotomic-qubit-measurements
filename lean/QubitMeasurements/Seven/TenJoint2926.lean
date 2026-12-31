import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 2926. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 12 where
  seeds := ![seed007,seed009,seed023,seed035,seed045,seed064,seed068,seed156,seed157,seed199,seed228,seed246]
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(15, fork 7 [(32, fork 3 [(59, fork 5 [(57, fork 6 [(5, fork 8 [(28, fork 9 [(58, fork 11 [(1, leaf)])])]), (58, fork 8 [(30, fork 10 [(5, fork 11 [(3, leaf)])])])])]), (57, fork 4 [(59, fork 6 [(29, fork 8 [(28, fork 9 [(61, fork 11 [(1, leaf)])])]), (61, fork 8 [(30, fork 10 [(29, fork 11 [(3, leaf)])])])])])])])])])]

theorem certified : pivots.Good 0 722519 := by decide +kernel

def nativeFamily : Thirteen.Family 12 0 722519 := certified.family

end

def source : Data 12 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,0,-1,-1,0,0],![0,0,0,0,0,0,0],![0,-1,0,0,1,0,0],![0,-1,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,-1,0,0,0],![0,-1,0,1,0,0,0],![0,-1,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-1,0,-1],![0,0,0,0,0,0,0],![0,0,-1,0,0,0,1],![0,0,0,0,0,0,0],![0,0,-1,0,1,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-1,-1,0],![0,0,0,0,0,0,0],![0,0,-1,0,0,1,0],![0,0,-1,0,1,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,-1],![0,0,-1,0,0,-1,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,1,0,-1],![0,0,0,0,-1,-1,0]],
    ![![0,0,0,1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0]],
    ![![0,1,0,0,0,0,1],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0]],
    ![![0,1,0,0,-1,-1,1],![1,0,0,0,-1,-1,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,-1,0,0,0,1,-1],![-1,-1,0,0,1,0,-1],![1,1,0,0,-1,-1,0]],
    ![![0,1,0,0,0,1,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,0,0,-1,0,0],![1,0,0,0,-1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]],
    ![1,1,1,1,1,1,1,1,1,2,1,1],
    ![0,0,1,-1,1,-1,1,1,1,2,0,1]⟩

def orientation : Place :=
  ⟨⟨![0,1,3,2,4,5,6], ![0,1,3,2,4,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,1,-1,1,1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![2,3,0,1,5,6,4], ![2,3,0,1,6,4,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,1,1,1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 0 722519) =
      unpack 865113946510590129 := by decide +kernel

def core : Finset (Fin 12) := {2,4,6,7,8,11}

def hot : Finset (Fin 12) := {0,1,3,5,10}

def paidRow : Fin 12 → Payment :=
  ![⟨397891582,[(596837373,![4,2,1,2,-1,0,2]), (36171962,![0,11,-3,-11,-8,0,0]), (94691,![0,0,191,0,-147,-132,-66]), (7876,![0,0,0,0,529,705,-507]), (12606,![0,0,0,0,0,179,-176]), (355657280,![0,0,0,0,0,0,1])]⟩,
    ⟨397891582,[(596837373,![4,2,1,2,-1,0,2]), (36171962,![0,11,-8,-11,-3,0,0]), (94691,![0,0,191,0,-147,-132,-66]), (7876,![0,0,0,0,529,705,-507]), (12606,![0,0,0,0,0,179,-176]), (355657280,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,1,0,0,0])]⟩,
    ⟨7332,[(10998,![4,2,1,2,-1,0,2]), (10998,![0,2,-1,-2,-1,0,0]), (611,![0,0,12,0,-11,-6,-8]), (13,![0,0,0,0,47,78,-64]), (6,![0,0,0,0,0,52,-27]), (5922,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,-1,0])]⟩,
    ⟨17172,[(25758,![4,2,1,2,-1,0,2]), (25758,![0,2,-1,-2,-1,0,0]), (1908,![0,0,9,0,-6,-1,-8]), (212,![0,0,0,0,27,34,-25]), (1,![0,0,0,0,0,212,-113]), (24543,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,-1,1])]⟩,
    ⟨82496155,[(2844695,![29,17,6,12,-6,5,12]), (502005,![0,34,-17,-34,-12,10,-5]), (11785165,![0,0,7,0,-6,-6,-3]), (1015,![0,0,0,0,683,1026,-768]), (493,![0,0,0,0,0,490,-219]), (86873502,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩]

theorem grants : ∀ j, Grant (paidRow j) source (band core hot j) :=
  by decide +kernel

theorem paidCore : Paid source core hot Finset.univ :=
  fun j _ => ⟨_,grants j⟩

theorem rich_bound {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} {w : Fin 12 → ℝ}
    (h : Expansion source x w) (hp : ∀ j, 0 < w j)
    (hr : Rich w core hot) : normSum x < benchmark :=
  rich_strict h body (gap_of_positive body hp) (by decide +kernel)
    (Finset.subset_univ _) (fun i hi => (hi (Finset.mem_univ i)).elim) paidCore hr

theorem reduced (h : ∀ i ∈ core, Scarce source core hot Finset.univ i) :
    Nine.Canonical (· < benchmark) 865113946510590129 :=
  Weighted.marked_canonical signs body
    (solve body (by decide +kernel) (Finset.subset_univ _) paidCore h) key binding

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
