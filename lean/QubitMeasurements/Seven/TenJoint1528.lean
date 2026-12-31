import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 1528. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 11 where
  seeds := ![seed006,seed007,seed009,seed021,seed022,seed023,seed040,seed064,seed156,seed157,seed228]
  tree := fork 0 [(35, fork 5 [(15, fork 6 [(60, fork 7 [(57, fork 8 [(32, fork 9 [(30, fork 10 [(1, fork 1 [(19, fork 3 [(27, fork 4 [(23, leaf)])]), (27, fork 2 [(19, fork 4 [(55, leaf)])])])])])])])])])]

theorem certified : pivots.Good 1 608083 := by decide +kernel

def nativeFamily : Thirteen.Family 11 1 608083 := certified.family

end

def source : Data 11 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,0,-1],![0,-1,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,1,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,-1,0,0,0],![0,-1,0,1,0,0,0],![0,-1,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,0,-1,0,0],![0,-1,0,0,1,0,0],![0,0,0,0,0,0,0],![0,-1,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0],![0,0,1,0,-1,0,0],![0,0,-1,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0],![0,0,0,0,0,0,0],![0,1,0,0,-1,0,0],![0,-1,0,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,0,0,-1,0,0],![1,0,0,0,-1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,-1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,-1,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,1,0,-1],![0,0,0,0,-1,-1,0]],
    ![![0,1,0,0,0,1,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,0,0,1],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0]]],
    ![1,1,1,1,1,1,1,1,1,1,1],
    ![1,0,-1,1,0,1,1,1,0,1,1]⟩

def orientation : Place :=
  ⟨⟨![0,2,1,4,3,6,5], ![0,2,1,4,3,6,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,1,1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![2,0,1,6,4,5,3], ![1,2,0,6,4,5,3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,1,1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 1 608083) =
      unpack 565148977811015 := by decide +kernel

def core : Finset (Fin 11) := {0,3,5,6,7,9}

def hot : Finset (Fin 11) := {1,2,4,8}

def paidRow : Fin 11 → Payment :=
  ![⟨1,[(1,![0,1,-1,0,0,0,-1])]⟩,
    ⟨3425022889194569828372004330345670743600,[(21773826377587856505861438845172732,![1573,600,600,-600,-600,600,600]), (40440714019221019729002781032,![0,1076827,-1045150,-213250,-291900,-180000,-651900]), (4915115861109713687943944,![0,0,77654214,95631225,-65628850,13371350,-38886150]), (9709719879381227639622403,![0,0,0,3270576,-1825325,38125,-1749075]), (478059114849529269306393,![0,0,0,0,262868699,243324425,-262453175]), (271586860948711116666,![0,0,0,0,0,479750954,-370970025]), (66977135496263414096673549643843926318,![0,0,0,0,0,0,1])]⟩,
    ⟨51328544373340457432843651024770230,[(29669678828520495625921185563451,![173,60,60,-60,-60,60,60]), (1057403286949659489857841889,![0,28059,-22630,3600,-15430,-3600,-13980]), (290753509264387162817477,![0,0,1258322,1369170,-857545,314370,-364530]), (3892086312355030192311,![0,0,0,2096113,-1797510,-567900,-346560]), (11449068567972981387,![0,0,0,0,213881933,175785930,-213402330]), (25606768134195675804,![0,0,0,0,0,18743905,-12407379]), (10071340460679483154532417969896215,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨353001736197109319814056167714103400,[(1845278286445945215964747348218,![1913,600,600,-600,-600,600,600]), (2736812867229636201112428,![0,1348487,-753900,658250,-872150,-180000,-753900]), (74072945054772907578,![0,0,247382233,225954600,-177534600,59064600,-5555400]), (8174905670786576777566649532,![0,0,0,1049,-550,0,-300]), (309946414042912503654,![0,0,0,0,103689192,97373425,-103540925]), (95632979702260917161,![0,0,0,0,0,8543718,-5476675]), (4167982875125444482387782291092107,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨15397498417008635632250865959860109143800,[(1033389155503935277332272883212087862,![596,275,150,-150,-150,275,150]), (57241962859576540039454544021054,![0,54159,-43550,13750,-16050,-375,-43550]), (447006214919250570094704414,![0,0,19080389,17576800,-12796800,5724300,-4623200]), (150553027178193601734318,![0,0,0,53601069,-304838400,-254407500,181871600]), (438500184526868910894,![0,0,0,0,19652969999,18071406300,-14765148800]), (28427375453616345883229,![0,0,0,0,0,102524616,-50639575]), (181802249510830211666663542582223863849,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,1])]⟩]

theorem grants : ∀ j, Grant (paidRow j) source (band core hot j) :=
  by decide +kernel

theorem paidCore : Paid source core hot Finset.univ :=
  fun j _ => ⟨_,grants j⟩

theorem rich_bound {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} {w : Fin 11 → ℝ}
    (h : Expansion source x w) (hp : ∀ j, 0 < w j)
    (hr : Rich w core hot) : normSum x < benchmark :=
  rich_strict h body (gap_of_positive body hp) (by decide +kernel)
    (Finset.subset_univ _) (fun i hi => (hi (Finset.mem_univ i)).elim) paidCore hr

def remainder (j : Fin 11) : Prop :=
  ∀ i ∈ core, Scarce source core (hot.erase j) (Finset.univ.erase j) i

theorem reduced (h₁ : remainder 1) (h₂ : remainder 4) :
    Nine.Canonical (· < benchmark) 565148977811015 := by
  refine Weighted.marked_canonical signs body ?_ key binding
  refine Thirteen.Loss.exchange (C := {1,4}) (D := {2,3}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 11)).erase 1,
        Grant (paidRow i) source (band core (hot.erase 1) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 1) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₁ hex hgap hs
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 11)).erase 4,
        Grant (paidRow i) source (band core (hot.erase 4) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 4) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₂ hex hgap hs

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
