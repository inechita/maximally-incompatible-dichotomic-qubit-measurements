import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 534. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint534

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 14 where
  seeds := ![seed002,seed003,seed010,seed021,seed022,seed068,seed148,seed150,seed152,seed154,seed156,seed157,seed227,seed228]
  tree := fork 5 [(61, fork 6 [(48, fork 12 [(1, fork 0 [(33, fork 1 [(17, fork 3 [(38, fork 4 [(54, fork 7 [(46, fork 8 [(39, fork 11 [(6, leaf)])])])]), (39, fork 4 [(54, fork 7 [(56, fork 10 [(38, fork 11 [(28, leaf)])])])]), (54, fork 7 [(43, fork 8 [(39, fork 10 [(38, fork 11 [(20, leaf)])])])])]), (38, fork 2 [(17, fork 4 [(54, fork 7 [(46, fork 8 [(39, fork 11 [(6, leaf)])])])])]), (46, fork 2 [(17, fork 3 [(38, fork 4 [(43, fork 8 [(56, fork 11 [(6, leaf)])])])])])])]), (33, fork 13 [(1, fork 1 [(31, fork 3 [(38, fork 4 [(54, fork 7 [(46, fork 8 [(39, fork 11 [(6, leaf)])])])]), (39, fork 4 [(54, fork 7 [(56, fork 10 [(38, fork 11 [(30, leaf)])])])]), (54, fork 7 [(43, fork 8 [(39, fork 10 [(38, fork 11 [(22, leaf)])])])])]), (38, fork 2 [(31, fork 4 [(54, fork 7 [(46, fork 8 [(39, fork 11 [(6, leaf)])])])])]), (46, fork 2 [(31, fork 3 [(38, fork 4 [(43, fork 8 [(56, fork 11 [(6, leaf)])])])])])])])]), (56, fork 3 [(39, fork 4 [(43, fork 9 [(48, fork 10 [(14, fork 1 [(46, fork 0 [(30, fork 12 [(33, fork 13 [(28, leaf)])]), (33, fork 2 [(30, fork 13 [(1, leaf)])])])]), (46, fork 11 [(14, fork 0 [(31, fork 12 [(33, fork 13 [(17, leaf)])]), (33, fork 2 [(31, fork 13 [(1, leaf)])])])])])])])])])]

theorem certified : pivots.Good 0 576227 := by decide +kernel

def nativeFamily : Thirteen.Family 14 0 576227 := certified.family

end

def source : Data 14 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,-1,0],![0,-1,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,0,-1],![0,-1,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,1,0,0,0,0]],
    ![![0,1,-1,0,0,0,0],![1,0,-1,0,0,0,0],![-1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,-1,-1,0,0],![0,0,0,0,0,0,0],![0,-1,0,0,1,0,0],![0,-1,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,-1,-1,0,0],![0,0,-1,0,1,0,0],![0,0,-1,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,1,0,-1],![0,0,0,0,-1,-1,0]],
    ![![0,0,0,0,-1,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,0,0,-1],![0,0,0,0,0,0,0],![1,0,0,0,-1,0,0]],
    ![![0,0,1,-1,-1,0,1],![0,0,0,0,0,0,0],![1,0,0,-1,-1,0,1],![-1,0,-1,0,1,0,-1],![-1,0,-1,1,0,0,-1],![0,0,0,0,0,0,0],![1,0,1,-1,-1,0,0]],
    ![![0,1,0,-1,-1,0,1],![1,0,0,-1,-1,0,1],![0,0,0,0,0,0,0],![-1,-1,0,0,1,0,-1],![-1,-1,0,1,0,0,-1],![0,0,0,0,0,0,0],![1,1,0,-1,-1,0,0]],
    ![![0,0,0,1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0]],
    ![![0,0,1,0,0,0,1],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0]],
    ![![0,1,0,0,0,0,1],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0]],
    ![![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,0,0,0,1,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0]]],
    ![1,1,1,1,1,1,1,2,2,1,1,1,1,1],
    ![0,1,-1,0,1,1,1,2,2,1,1,1,1,0]⟩

def orientation : Place :=
  ⟨⟨![0,1,2,3,4,5,6], ![0,1,2,3,4,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,-1,1,1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![0,1,4,5,6,2,3], ![0,1,5,6,2,3,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,-1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 0 576227) =
      unpack 893370630555 := by decide +kernel

def core : Finset (Fin 14) := {1,4,5,9,11,12}

def hot : Finset (Fin 14) := {0,2,3,13}

def paidRow : Fin 14 → Payment :=
  ![⟨3658014328007875,[(665093514183250,![11,3,3,3,0,3,6]), (2660374056733,![0,125,-139,-18,0,-73,-36]), (22702959367,![0,0,1289,-1182,-750,248,-114]), (896075125,![0,0,0,3167,642,-996,1830]), (606957875,![0,0,0,0,5709,7718,-7198]), (510282875,![0,0,0,0,0,3767,-2558]), (4028962422857625,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,1,-1,0,0,0,-1])]⟩,
    ⟨162472200,[(6769675,![24,11,1,6,0,6,12]), (28325,![0,239,-275,-66,0,-66,-132]), (264,![0,0,2575,-2250,-1434,618,-198]), (61518600,![0,0,0,2,1,0,1]), (443106,![0,0,0,0,44,62,-57]), (1846275,![0,0,0,0,0,12,-5]), (60927075,![0,0,0,0,0,0,1])]⟩,
    ⟨4610359713722,[(1975868448738,![7,2,2,2,0,2,4]), (8336997674,![0,79,-54,-47,-35,-12,-24]), (196826252,![0,0,593,-486,-372,123,9]), (43433726,![0,0,0,358,91,-54,213]), (223319649,![0,0,0,0,346,432,-451]), (117398582,![0,0,0,0,0,227,-78]), (3056648180243,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,-1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,1,-1,-1,0,1])]⟩,
    ⟨1,[(1,![1,1,0,-1,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨4424695536170,[(170180597545,![26,11,6,6,0,11,12]), (784242385,![0,217,-222,-66,0,9,-132]), (7295278,![0,0,2795,-2166,-1302,828,-426]), (9672558,![0,0,0,982,629,244,77]), (30932265,![0,0,0,0,874,1218,-1149]), (297798865,![0,0,0,0,0,102,-79]), (1821933456070,![0,0,0,0,0,0,1])]⟩]

theorem grants : ∀ j, Grant (paidRow j) source (band core hot j) :=
  by decide +kernel

theorem paidCore : Paid source core hot Finset.univ :=
  fun j _ => ⟨_,grants j⟩

theorem rich_bound {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} {w : Fin 14 → ℝ}
    (h : Expansion source x w) (hp : ∀ j, 0 < w j)
    (hr : Rich w core hot) : normSum x < benchmark :=
  rich_strict h body (gap_of_positive body hp) (by decide +kernel)
    (Finset.subset_univ _) (fun i hi => (hi (Finset.mem_univ i)).elim) paidCore hr

def remainder (j : Fin 14) : Prop :=
  ∀ i ∈ core, Scarce source core (hot.erase j) (Finset.univ.erase j) i

theorem reduced (h₁ : remainder 0) (h₂ : remainder 13) :
    Nine.Canonical (· < benchmark) 893370630555 := by
  refine Weighted.marked_canonical signs body ?_ key binding
  refine Thirteen.Loss.exchange (C := {0,13}) (D := {2,12}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 14)).erase 0,
        Grant (paidRow i) source (band core (hot.erase 0) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 0) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₁ hex hgap hs
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 14)).erase 13,
        Grant (paidRow i) source (band core (hot.erase 13) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 13) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₂ hex hgap hs

end QubitSettings.Seven.Census.Deletion.Ten.Joint534
