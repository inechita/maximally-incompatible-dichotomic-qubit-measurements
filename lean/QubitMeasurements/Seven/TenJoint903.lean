import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 903. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 13 where
  seeds := ![seed007,seed009,seed013,seed023,seed035,seed045,seed064,seed068,seed154,seed155,seed156,seed157,seed228]
  tree := fork 0 [(39, fork 12 [(1, fork 1 [(23, fork 11 [(30, fork 2 [(15, fork 8 [(48, fork 10 [(40, fork 4 [(57, fork 5 [(59, fork 7 [(61, leaf)])]), (59, fork 6 [(57, fork 7 [(58, leaf)])])])])]), (48, fork 3 [(15, fork 10 [(32, fork 4 [(57, fork 5 [(59, fork 7 [(61, leaf)])]), (59, fork 6 [(57, fork 7 [(58, leaf)])])])])])])]), (40, fork 2 [(15, fork 8 [(32, fork 9 [(23, fork 11 [(14, fork 4 [(57, fork 5 [(59, fork 7 [(61, leaf)])]), (59, fork 6 [(57, fork 7 [(58, leaf)])])])])])])])])])]

theorem certified : pivots.Good 0 724563 := by decide +kernel

def nativeFamily : Thirteen.Family 13 0 724563 := certified.family

end

def source : Data 13 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,0,1],![0,-1,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,-1,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,0,1,0,0],![0,-1,0,0,-1,0,0],![0,0,0,0,0,0,0],![0,1,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,1,-1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,-1,0],![0,-1,0,0,-1,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,0,0,1,0,0],![1,0,0,0,1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-1,-1],![0,0,0,0,-1,0,1],![0,0,0,0,-1,1,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-1,0,1],![0,0,0,-1,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,-1,0],![0,0,0,1,0,-1,0],![0,0,0,-1,-1,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-1,1],![0,0,0,0,0,0,0],![0,0,0,-1,0,0,-1],![0,0,0,1,0,-1,0]],
    ![![0,0,0,0,-1,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,0,-1,0],![1,0,0,0,-1,0,0],![0,0,0,0,0,0,0]],
    ![![0,-1,1,0,-1,1,0],![-1,0,-1,0,1,-1,0],![1,-1,0,0,-1,1,0],![0,0,0,0,0,0,0],![-1,1,-1,0,0,-1,0],![1,-1,1,0,-1,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,0,0,0,1,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]],
    ![1,1,1,1,1,1,1,1,1,2,1,1,1],
    ![-1,1,0,-1,1,1,0,0,1,2,0,1,1]⟩

def orientation : Place :=
  ⟨⟨![0,2,1,5,3,6,4], ![0,2,1,4,6,3,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,-1,1,-1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![2,6,3,1,5,4,0], ![6,3,0,2,5,4,1],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 0 724563) =
      unpack 13194140920359 := by decide +kernel

def core : Finset (Fin 13) := {1,4,5,8,11,12}

def hot : Finset (Fin 13) := {0,2,3,6,7,10}

def paidRow : Fin 13 → Payment :=
  ![⟨1610698040907515,[(94746943582795,![17,0,12,6,-6,12,0]), (94746943582795,![0,17,-11,0,6,0,5]), (2310901062995,![0,0,41,30,36,-42,-30]), (345684527,![0,0,0,6685,-3786,-1692,5082]), (3666917,![0,0,0,0,65707,-46596,-54054]), (9318890,![0,0,0,0,0,15783,3325]), (1577632960425095,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,1,-1,0,1,0,0])]⟩,
    ⟨374886603,[(160665687,![7,0,4,2,-2,4,0]), (28837431,![0,13,-6,0,11,-5,0]), (13419,![0,0,307,234,228,-288,0]), (17199,![0,0,0,426,-317,-52,307]), (195559,![0,0,0,0,135,-110,-107]), (283361,![0,0,0,0,0,49,16]), (566155278,![0,0,0,0,0,0,1])]⟩,
    ⟨263817070531102,[(11991685024141,![22,5,12,6,-1,12,0]), (34360129009,![0,349,-192,-30,247,-60,0]), (1310091574,![0,0,577,690,252,-714,0]), (3619171182,![0,0,0,758,-541,-102,577]), (157272313,![0,0,0,0,4426,-3558,-2925]), (763203670,![0,0,0,0,0,781,267]), (297089774048789,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,0,1,-1,-1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩,
    ⟨24739650397,[(49479300794,![3,0,2,1,-1,2,0]), (2249059127,![0,11,-6,0,6,0,0]), (118371533,![0,0,19,22,14,-22,0]), (6414221,![0,0,0,203,-9,-127,114]), (162602,![0,0,0,0,1499,-1200,-1191]), (169708,![0,0,0,0,0,389,135]), (29255113580,![0,0,0,0,0,0,1])]⟩,
    ⟨232923930921,[(465847861842,![3,0,2,1,-1,2,0]), (21174902811,![0,11,-6,0,6,0,0]), (1114468569,![0,0,19,22,14,-22,0]), (43939621,![0,0,0,279,-104,-127,209]), (234707,![0,0,0,0,3557,-2516,-2204]), (233244,![0,0,0,0,0,1123,373]), (169040965005,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,-1,1,0,-1,1,0])]⟩,
    ⟨49218519519221500,[(2139935631270500,![23,5,12,6,-6,17,0]), (606214059850,![0,1059,-660,-100,560,100,0]), (2359607950,![0,0,5909,7260,5940,-7260,0]), (724297049,![0,0,0,23000,-17173,-5273,17727]), (35048991231,![0,0,0,0,3297,-3203,-3203]), (2398758550,![0,0,0,0,0,1867,768]), (6946480928395750,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨1,[(1,![1,0,1,1,0,0,0])]⟩]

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

theorem reduced (h₁ : remainder 2) (h₂ : remainder 10) :
    Nine.Canonical (· < benchmark) 13194140920359 := by
  refine Weighted.marked_canonical signs body ?_ key binding
  refine Thirteen.Loss.exchange (C := {2,10}) (D := {3,8}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 13)).erase 2,
        Grant (paidRow i) source (band core (hot.erase 2) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 2) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₁ hex hgap hs
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 13)).erase 10,
        Grant (paidRow i) source (band core (hot.erase 10) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 10) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₂ hex hgap hs

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
