import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 630. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint630

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 12 where
  seeds := ![seed003,seed010,seed018,seed021,seed022,seed042,seed045,seed068,seed154,seed156,seed157,seed228]
  tree := fork 3 [(39, fork 7 [(61, fork 8 [(48, fork 11 [(1, fork 0 [(31, fork 9 [(46, fork 10 [(30, fork 2 [(41, fork 5 [(51, fork 6 [(43, leaf)])]), (51, fork 4 [(41, fork 6 [(59, leaf)])])])])]), (46, fork 1 [(31, fork 10 [(14, fork 2 [(41, fork 5 [(51, fork 6 [(43, leaf)])]), (51, fork 4 [(41, fork 6 [(59, leaf)])])])])])])])])])]

theorem certified : pivots.Good 0 682595 := by decide +kernel

def nativeFamily : Thirteen.Family 12 0 682595 := certified.family

end

def source : Data 12 :=
  ⟨![
    ![![0,0,0,-1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,-1,0,0,0]],
    ![![0,1,0,-1,0,0,0],![1,0,0,-1,0,0,0],![0,0,0,0,0,0,0],![-1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0],![0,0,1,0,-1,0,0],![0,0,-1,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,1,0],![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![0,0,1,1,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-1,-1,0],![0,0,0,-1,0,1,0],![0,0,0,-1,1,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,1,0],![0,0,0,0,0,0,0],![0,0,1,0,0,1,0],![0,0,1,0,1,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,1,0,-1],![0,0,0,0,-1,-1,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,0,-1],![0,-1,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,1,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,1,0,0,-1],![0,0,0,0,0,0,0],![0,1,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,0,-1,0,0,0]],
    ![![0,1,0,0,0,0,-1],![1,0,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,-1,0,0,0,0,0]],
    ![![0,1,0,0,-1,0,0],![1,0,0,0,-1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]],
    ![1,1,1,1,1,1,1,1,1,1,1,1],
    ![1,0,1,1,0,0,-1,1,1,0,-1,1]⟩

def orientation : Place :=
  ⟨⟨![1,0,3,2,5,4,6], ![1,0,3,2,5,4,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,1,-1,1,-1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![5,1,0,4,6,3,2], ![2,1,6,5,3,0,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 0 682595) =
      unpack 1241321571375 := by decide +kernel

def core : Finset (Fin 12) := {0,2,3,7,8,11}

def hot : Finset (Fin 12) := {1,4,5,6,9,10}

def paidRow : Fin 12 → Payment :=
  ![⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨59829745424988309818291966529298537200,[(4015419156039483880422279632838828,![596,275,150,-275,-150,150,150]), (222423927105715608509515295676,![0,54159,-43550,375,-16050,-13750,-43550]), (2560672249319396291970796,![0,0,12942369,15939300,-12796800,4086800,-4623200]), (169613485026355215444431,![0,0,0,3270576,-1749075,-38125,-1825325]), (8350938392201134313661,![0,0,0,0,262868699,243324425,-262453175]), (4744193915490650082,![0,0,0,0,0,479750954,-370970025]), (1169984871832120586319060576231062886,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨13441340690111998027452081839982191868360600,[(70263150497187653044705080188093005062,![1913,600,600,-600,-600,600,600]), (39374734443831681983815434690294,![0,1784473,-1507800,360000,-787800,-360000,-1507800]), (441467676376110655958270286,![0,0,682485908,645620075,-338950950,335840075,-113389050]), (14697228312105255038287062,![0,0,0,160803207,775228350,796802625,-703319150]), (382791425806666280368278,![0,0,0,0,19652969999,18071406300,-14765148800]), (24815851773408895228587673,![0,0,0,0,0,102524616,-50639575]), (158705388870470938377592529636947421866613,![0,0,0,0,0,0,1])]⟩,
    ⟨20070078139703097176982670647102380224529349021400,[(127591087982855036090163195467910872374630318,![1573,600,600,-600,-600,600,600]), (90920036785891186261680724010559769046,![0,1403333,-1303800,360000,-583800,-360000,-1303800]), (111493880760253313185470507173702,![0,0,1282736029,1461559800,-1004719800,222439800,-559840200]), (3942872249272604119840831892,![0,0,0,79365007171,-268022015950,-252078807250,189872391300]), (159817257973883494748470564,![0,0,0,0,189879279222,201737479425,-189576866050]), (13219252321848244299094095343,![0,0,0,0,0,5757011448,-4135148725]), (392475141472587360983432373694352078319425225007,![0,0,0,0,0,0,1])]⟩,
    ⟨38348426082763157105191590,[(22166720279053848037683,![173,60,60,-60,-60,60,60]), (647203511797192643436,![0,685,-699,180,-339,-180,-699]), (7249819188093390787,![0,0,7722,6990,-1999,4655,-2964]), (161316425007112967,![0,0,0,18471,-56750,-45350,27300]), (38116589288349,![0,0,0,0,1815607,1653595,-1397076]), (563424367077,![0,0,0,0,0,3748781,-1665420]), (7524469277786648305642095,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨1,[(1,![0,1,-1,0,0,0,-1])]⟩,
    ⟨4219787971925946137603317118093455549900,[(22058483909701757122861040868235523,![1913,600,600,-600,-600,600,600]), (32715901465422739889759472458,![0,1348487,-753900,658250,-393900,-180000,-1232150]), (885469079995481950928483,![0,0,247382233,225954600,-123684600,59064600,-59405400]), (97722943215078982665479361661602,![0,0,0,1049,-300,0,-550]), (6437276151616625920927,![0,0,0,0,2486683501,2336962200,-2484982200]), (5033314721171627219,![0,0,0,0,0,3371444621,-1508220600]), (72726564518182178139440848853708519616,![0,0,0,0,0,0,1])]⟩,
    ⟨1963817143214981143883606080943220,[(3636698413361076192377048298043,![108,55,30,-30,-30,30,5]), (530362901175598103015465699,![0,6857,-4890,1650,-1590,-1650,-6215]), (45520298720808024595986,![0,0,629161,675120,-441120,147720,-170430]), (148910239251691404354,![0,0,0,2096113,-346560,567900,-1797510]), (428493192852326706,![0,0,0,0,218646449,177823680,-213402330]), (244159934135320827,![0,0,0,0,0,36786140,-23232609]), (392676785270697914400803463125415,![0,0,0,0,0,0,1])]⟩,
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

/-! Two disjoint exchanges retain both choices at each minimum.
The second exchange cannot reintroduce either of the first two erased slots. -/
def remainder (j k : Fin 12) : Prop :=
  ∀ i ∈ core, Scarce source core ((hot.erase j).erase k)
    ((Finset.univ.erase j).erase k) i

theorem reduced (h14 : remainder 1 4) (h15 : remainder 1 5)
    (h94 : remainder 9 4) (h95 : remainder 9 5) :
    Nine.Canonical (· < benchmark) 1241321571375 := by
  refine Weighted.marked_canonical signs body ?_ key binding
  refine Thirteen.Loss.exchange (C := {1,9}) (D := {0,10}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · refine Thirteen.Loss.exchange (C := {4,5}) (D := {2,6}) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) ?_
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · have hp : ∀ i ∈ ((Finset.univ : Finset (Fin 12)).erase 1).erase 4,
          Grant (paidRow i) source (band core ((hot.erase 1).erase 4) i) := by decide +kernel
      intro x w hex hgap hs
      exact solve (C := core) (D := (hot.erase 1).erase 4) body (by decide +kernel)
        (by decide +kernel) (fun i hi => ⟨_,hp i hi⟩) h14 hex hgap hs
    · have hp : ∀ i ∈ ((Finset.univ : Finset (Fin 12)).erase 1).erase 5,
          Grant (paidRow i) source (band core ((hot.erase 1).erase 5) i) := by decide +kernel
      intro x w hex hgap hs
      exact solve (C := core) (D := (hot.erase 1).erase 5) body (by decide +kernel)
        (by decide +kernel) (fun i hi => ⟨_,hp i hi⟩) h15 hex hgap hs
  · refine Thirteen.Loss.exchange (C := {4,5}) (D := {2,6}) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) ?_
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · have hp : ∀ i ∈ ((Finset.univ : Finset (Fin 12)).erase 9).erase 4,
          Grant (paidRow i) source (band core ((hot.erase 9).erase 4) i) := by decide +kernel
      intro x w hex hgap hs
      exact solve (C := core) (D := (hot.erase 9).erase 4) body (by decide +kernel)
        (by decide +kernel) (fun i hi => ⟨_,hp i hi⟩) h94 hex hgap hs
    · have hp : ∀ i ∈ ((Finset.univ : Finset (Fin 12)).erase 9).erase 5,
          Grant (paidRow i) source (band core ((hot.erase 9).erase 5) i) := by decide +kernel
      intro x w hex hgap hs
      exact solve (C := core) (D := (hot.erase 9).erase 5) body (by decide +kernel)
        (by decide +kernel) (fun i hi => ⟨_,hp i hi⟩) h95 hex hgap hs

end QubitSettings.Seven.Census.Deletion.Ten.Joint630
