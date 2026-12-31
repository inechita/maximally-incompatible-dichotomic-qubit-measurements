import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 1688. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1688

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 14 where
  seeds := ![seed002,seed003,seed010,seed021,seed022,seed051,seed052,seed068,seed154,seed156,seed157,seed227,seed228,seed242]
  tree := fork 8 [(48, fork 4 [(11, fork 5 [(39, fork 6 [(30, fork 1 [(27, fork 7 [(26, fork 9 [(14, fork 11 [(33, fork 12 [(24, fork 13 [(43, leaf)])])])])])]), (43, fork 7 [(61, fork 9 [(14, fork 1 [(46, fork 0 [(30, fork 11 [(33, fork 12 [(24, leaf)])]), (33, fork 2 [(30, fork 12 [(1, leaf)])])])]), (46, fork 10 [(14, fork 0 [(27, fork 11 [(33, fork 12 [(25, leaf)])]), (33, fork 2 [(27, fork 12 [(1, leaf)])])])])])])])]), (43, fork 3 [(11, fork 5 [(7, fork 7 [(61, fork 9 [(14, fork 1 [(46, fork 0 [(30, fork 11 [(33, fork 12 [(28, leaf)])]), (33, fork 2 [(30, fork 12 [(1, leaf)])])])]), (46, fork 10 [(14, fork 0 [(31, fork 11 [(33, fork 12 [(17, leaf)])]), (33, fork 2 [(31, fork 12 [(1, leaf)])])])])])])])])])]

theorem certified : pivots.Good 0 543467 := by decide +kernel

def nativeFamily : Thirteen.Family 14 0 543467 := certified.family

end

def source : Data 14 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,-1,0],![0,-1,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,0,-1],![0,-1,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,1,0,0,0,0]],
    ![![0,1,-1,0,0,0,0],![1,0,-1,0,0,0,0],![-1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,-1,-1,0,0],![0,0,0,0,0,0,0],![0,-1,0,0,1,0,0],![0,-1,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,-1,-1,0,0],![0,0,-1,0,1,0,0],![0,0,-1,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,1,1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,1,0,0],![1,0,0,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,-1,1,1,0,0],![1,0,-1,1,1,0,0],![-1,-1,0,-1,-1,0,0],![1,1,-1,0,1,0,0],![1,1,-1,1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,1,0,-1],![0,0,0,0,-1,-1,0]],
    ![![0,0,0,1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0]],
    ![![0,0,1,0,0,0,1],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0]],
    ![![0,1,0,0,0,0,1],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0]],
    ![![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,0,0,0,1,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,0,1,1,1,0],![1,0,-1,1,1,1,-1],![0,-1,0,-1,-1,0,1],![1,1,-1,0,1,0,0],![1,1,-1,1,0,1,-1],![1,1,0,0,1,0,-1],![0,-1,1,0,-1,-1,0]]],
    ![1,1,1,1,1,1,2,1,1,1,1,1,1,4],
    ![0,1,-1,0,1,-1,-1,1,1,1,1,1,0,2]⟩

def orientation : Place :=
  ⟨⟨![0,1,2,3,4,5,6], ![0,1,2,3,4,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,-1,1,1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![0,2,1,5,6,3,4], ![0,2,1,5,6,3,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,-1,-1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 0 543467) =
      unpack 1688875630081319 := by decide +kernel

def core : Finset (Fin 14) := {1,4,7,8,10,11}

def hot : Finset (Fin 14) := {0,2,3,5,12,13}

def paidRow : Fin 14 → Payment :=
  ![⟨3658014328007875,[(665093514183250,![11,3,3,3,0,3,6]), (2660374056733,![0,125,-139,-18,0,-73,-36]), (22702959367,![0,0,1289,-1182,-750,248,-114]), (896075125,![0,0,0,3167,642,-996,1830]), (606957875,![0,0,0,0,5709,7718,-7198]), (510282875,![0,0,0,0,0,3767,-2558]), (4028962422857625,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,1,-1,0,0,0,-1])]⟩,
    ⟨162472200,[(6769675,![24,11,1,6,0,6,12]), (28325,![0,239,-275,-66,0,-66,-132]), (264,![0,0,2575,-2250,-1434,618,-198]), (61518600,![0,0,0,2,1,0,1]), (443106,![0,0,0,0,44,62,-57]), (1846275,![0,0,0,0,0,12,-5]), (60927075,![0,0,0,0,0,0,1])]⟩,
    ⟨4610359713722,[(1975868448738,![7,2,2,2,0,2,4]), (8336997674,![0,79,-54,-47,-35,-12,-24]), (196826252,![0,0,593,-486,-372,123,9]), (43433726,![0,0,0,358,91,-54,213]), (223319649,![0,0,0,0,346,432,-451]), (117398582,![0,0,0,0,0,227,-78]), (3056648180243,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,-1,-1,0,0])]⟩,
    ⟨210760767600,[(8430430704,![25,6,6,11,5,6,12]), (157578144,![0,107,-93,-33,-15,-18,-36]), (6088800,![0,0,647,-585,-441,177,33]), (5521200,![0,0,0,236,158,-15,63]), (83074800,![0,0,0,0,129,136,-170]), (102112775,![0,0,0,0,0,48,-17]), (127334630425,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,-1,1,1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨4424695536170,[(170180597545,![26,11,6,6,0,11,12]), (784242385,![0,217,-222,-66,0,9,-132]), (7295278,![0,0,2795,-2166,-1302,828,-426]), (9672558,![0,0,0,982,629,244,77]), (30932265,![0,0,0,0,874,1218,-1149]), (297798865,![0,0,0,0,0,102,-79]), (1821933456070,![0,0,0,0,0,0,1])]⟩,
    ⟨4423668496387020,[(142698983754420,![31,11,6,11,5,11,12]), (455907296340,![0,313,-407,34,100,34,-287]), (3536818365,![0,0,3996,-3663,-2433,1658,-1052]), (13653297828355,![0,0,0,27,21,10,-4]), (400442810,![0,0,0,0,11058,11441,-11753]), (6462198,![0,0,0,0,0,20635,-18649]), (4066945240850892,![0,0,0,0,0,0,1])]⟩]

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

theorem reduced (h₁ : remainder 0) (h₂ : remainder 12) :
    Nine.Canonical (· < benchmark) 1688875630081319 := by
  refine Weighted.marked_canonical signs body ?_ key binding
  refine Thirteen.Loss.exchange (C := {0,12}) (D := {2,11}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 14)).erase 0,
        Grant (paidRow i) source (band core (hot.erase 0) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 0) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₁ hex hgap hs
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 14)).erase 12,
        Grant (paidRow i) source (band core (hot.erase 12) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 12) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₂ hex hgap hs

end QubitSettings.Seven.Census.Deletion.Ten.Joint1688
