import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 513. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint513Six

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 14 where
  seeds := ![seed002,seed003,seed010,seed012,seed021,seed022,seed024,seed051,seed052,seed054,seed068,seed154,seed156,seed157]
  tree := fork 0 [(33, fork 10 [(61, fork 7 [(7, fork 4 [(39, fork 5 [(43, fork 1 [(17, fork 12 [(46, fork 3 [(15, fork 11 [(48, fork 13 [(28, leaf)])]), (48, fork 6 [(15, fork 13 [(16, leaf)])])])]), (46, fork 2 [(17, fork 3 [(15, fork 11 [(48, fork 13 [(14, leaf)])]), (48, fork 6 [(15, fork 13 [(0, leaf)])])])])])])]), (39, fork 1 [(17, fork 5 [(43, fork 9 [(7, fork 12 [(46, fork 3 [(25, fork 11 [(48, fork 13 [(24, leaf)])]), (48, fork 6 [(25, fork 13 [(16, leaf)])])])])])]), (25, fork 5 [(11, fork 8 [(17, fork 9 [(15, fork 11 [(48, fork 12 [(46, fork 13 [(24, leaf)])])])])])]), (46, fork 11 [(0, fork 3 [(48, fork 2 [(17, fork 5 [(43, fork 6 [(24, fork 9 [(7, leaf)])])]), (24, fork 5 [(8, fork 8 [(17, fork 9 [(14, leaf)])])])])]), (48, fork 13 [(0, fork 2 [(17, fork 5 [(43, fork 6 [(25, fork 9 [(7, leaf)])])]), (25, fork 5 [(11, fork 8 [(17, fork 9 [(15, leaf)])])])])])])])])])]

theorem certified : pivots.Good 0 543481 := by decide +kernel

def nativeFamily : Thirteen.Family 14 0 543481 := certified.family

end

def source : Data 14 :=
  ⟨![
    ![![0,0,1,0,0,-1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,-1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,-1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,0,0,1],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0]],
    ![![0,1,1,0,0,0,0],![1,0,1,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,-1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,-1,0,0,0]],
    ![![0,0,0,-1,1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,-1,0,0],![1,0,0,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0],![0,0,1,0,-1,0,0],![0,0,-1,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,0,-1,0,0,0],![1,0,0,-1,0,0,0],![0,0,0,0,0,0,0],![-1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0],![0,0,0,0,0,0,0],![0,1,0,0,-1,0,0],![0,-1,0,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,1,1,-1,0,0],![1,0,1,1,-1,0,0],![1,1,0,1,-1,0,0],![1,1,1,0,-1,0,0],![-1,-1,-1,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,0,0,-1,0,0],![1,0,0,0,-1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-1,-1],![0,0,0,0,-1,0,1],![0,0,0,0,-1,1,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,1,0,0,-1],![0,0,0,0,0,0,0],![0,1,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,0,-1,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,0,-1],![0,-1,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,1,0,0,0,0]],
    ![![0,1,0,0,0,0,-1],![1,0,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,-1,0,0,0,0,0]]],
    ![1,1,1,1,1,1,1,1,2,1,1,1,1,1],
    ![1,1,1,1,-1,1,0,0,2,1,1,0,1,-1]⟩

def orientation : Place :=
  ⟨⟨![1,0,2,3,4,5,6], ![1,0,2,3,4,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,1,1,1,-1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![1,0,3,2,6,5,4], ![1,0,3,2,6,5,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,-1,-1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 0 543481) =
      unpack 687211872999 := by decide +kernel

def core : Finset (Fin 14) := {0,3,5,9,10,12}

def hot : Finset (Fin 14) := {4,6,7,11,13}

def paidRow : Fin 14 → Payment :=
  ![⟨1,[(1,![1,0,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨3898708999049655927795932572860,[(7219831479721585051473949209,![108,30,30,-55,-5,-30,30]), (41374392433934584822200282,![0,1047,-690,275,-515,150,-690]), (3361312245831065466098,![0,0,110781,115895,-99395,-33870,-7530]), (279826987809111877,![0,0,0,2096113,-496735,-724650,-1185510]), (869625024470334,![0,0,0,0,213881933,-175785930,-213402330]), (1944986723863128,![0,0,0,0,0,18743905,12407379]), (764978359817621898712552176630,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨59829745424988309818291966529298537200,[(4015419156039483880422279632838828,![596,275,150,-275,-150,-150,150]), (222423927105715608509515295676,![0,54159,-43550,375,-16050,13750,-43550]), (2560672249319396291970796,![0,0,12942369,15939300,-12796800,-4086800,-4623200]), (169613485026355215444431,![0,0,0,3270576,-1749075,38125,-1825325]), (8350938392201134313661,![0,0,0,0,262868699,-243324425,-262453175]), (4744193915490650082,![0,0,0,0,0,479750954,370970025]), (1169984871832120586319060576231062886,![0,0,0,0,0,0,1])]⟩,
    ⟨353001736197109319814056167714103400,[(1845278286445945215964747348218,![1913,600,600,-600,-600,-600,600]), (2736812867229636201112428,![0,1348487,-753900,658250,-872150,180000,-753900]), (74072945054772907578,![0,0,247382233,225954600,-177534600,-59064600,-5555400]), (8174905670786576777566649532,![0,0,0,1049,-550,0,-300]), (309946414042912503654,![0,0,0,0,103689192,-97373425,-103540925]), (95632979702260917161,![0,0,0,0,0,8543718,5476675]), (4167982875125444482387782291092107,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,-1,-1])]⟩,
    ⟨4219787971925946137603317118093455549900,[(22058483909701757122861040868235523,![1913,600,600,-600,-600,-600,600]), (32715901465422739889759472458,![0,1348487,-753900,658250,-393900,180000,-1232150]), (885469079995481950928483,![0,0,247382233,225954600,-123684600,-59064600,-59405400]), (97722943215078982665479361661602,![0,0,0,1049,-300,0,-550]), (6437276151616625920927,![0,0,0,0,2486683501,-2336962200,-2484982200]), (5033314721171627219,![0,0,0,0,0,3371444621,1508220600]), (72726564518182178139440848853708519616,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,1,-1,0,0,0,-1])]⟩,
    ⟨1963817143214981143883606080943220,[(3636698413361076192377048298043,![108,55,30,-30,-30,-30,5]), (530362901175598103015465699,![0,6857,-4890,1650,-1590,1650,-6215]), (45520298720808024595986,![0,0,629161,675120,-441120,-147720,-170430]), (148910239251691404354,![0,0,0,2096113,-346560,-567900,-1797510]), (428493192852326706,![0,0,0,0,218646449,-177823680,-213402330]), (244159934135320827,![0,0,0,0,0,36786140,23232609]), (392676785270697914400803463125415,![0,0,0,0,0,0,1])]⟩]

theorem grants : ∀ j, Grant (paidRow j) source (band core hot j) :=
  by decide +kernel

theorem paidCore : Paid source core hot Finset.univ :=
  fun j _ => ⟨_,grants j⟩

theorem rich_bound {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} {w : Fin 14 → ℝ}
    (h : Expansion source x w) (hp : ∀ j, 0 < w j)
    (hr : Rich w core hot) : normSum x < benchmark :=
  rich_strict h body (gap_of_positive body hp) (by decide +kernel)
    (Finset.subset_univ _) (fun i hi => (hi (Finset.mem_univ i)).elim) paidCore hr

/-! Keep slot 2 as an ordinary paid row outside the six-element core.
We first exchange 6 and 11 with 3 and 13. If slot 11 is erased,
exchange 6 and 7 with 4 and 9. Both possible ties are retained.
The case that erases 6 after 11 uses support monotonicity. -/
def remainder (j : Fin 14) : Prop :=
  ∀ i ∈ core, Scarce source core (hot.erase j) (Finset.univ.erase j) i

def tandem : Prop := ∀ i ∈ core, Scarce source core ((hot.erase 11).erase 7)
  ((Finset.univ.erase 11).erase 7) i

theorem reduced (ha : remainder 6) (hb : tandem) :
    Nine.Canonical (· < benchmark) 687211872999 := by
  have h6 : Ready source (Finset.univ.erase 6) := by
    have hp : ∀ i ∈ (Finset.univ : Finset (Fin 14)).erase 6,
        Grant (paidRow i) source (band core (hot.erase 6) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 6) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) ha hex hgap hs
  refine Weighted.marked_canonical signs body ?_ key binding
  refine Thirteen.Loss.exchange (C := {6,11}) (D := {3,13}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact h6
  refine Thirteen.Loss.exchange (C := {6,7}) (D := {4,9}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact Thirteen.Loss.weaken h6 (by decide +kernel)
  · have hp : ∀ i ∈ ((Finset.univ : Finset (Fin 14)).erase 11).erase 7,
        Grant (paidRow i) source (band core ((hot.erase 11).erase 7) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := (hot.erase 11).erase 7) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) hb hex hgap hs

end QubitSettings.Seven.Census.Deletion.Ten.Joint513Six
