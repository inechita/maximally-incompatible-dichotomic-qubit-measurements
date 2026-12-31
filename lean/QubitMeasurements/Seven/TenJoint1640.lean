import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 1640. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1640

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 12 where
  seeds := ![seed006,seed007,seed009,seed021,seed022,seed051,seed064,seed068,seed156,seed157,seed183,seed228]
  tree := fork 7 [(58, fork 9 [(30, fork 11 [(1, fork 0 [(35, fork 5 [(7, fork 6 [(57, fork 8 [(32, fork 1 [(19, fork 3 [(27, fork 4 [(43, leaf)])]), (27, fork 2 [(19, fork 4 [(11, leaf)])])])])])]), (43, fork 1 [(19, fork 3 [(11, fork 5 [(23, fork 6 [(41, fork 8 [(40, fork 10 [(35, leaf)])])])])])])])])])]

theorem certified : pivots.Good 0 608075 := by decide +kernel

def nativeFamily : Thirteen.Family 12 0 608075 := certified.family

end

def source : Data 12 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0],![0,0,1,0,-1,0,0],![0,0,-1,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,1,0,-1,0,0],![0,1,0,0,-1,0,0],![0,0,0,0,0,0,0],![0,-1,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-1,0,1],![0,0,0,0,0,0,0],![0,0,-1,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,1,0,-1,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,1,0,0,0,-1],![0,1,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,-1,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,1,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,-1,0,0,-1,0,0]],
    ![![0,-1,0,0,0,0,1],![-1,0,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,-1,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-1,-1],![0,0,0,0,0,0,0],![0,0,0,-1,0,0,1],![0,0,0,-1,0,1,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,-1,0,1,0],![0,0,0,0,0,0,0],![0,-1,0,0,0,-1,0],![0,0,0,0,0,0,0],![0,1,0,-1,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,1,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![1,0,0,0,1,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,-1,0,0,1,1,1],![-1,0,1,0,-1,0,-1],![0,1,0,1,-1,0,-1],![0,0,1,0,-1,-1,-1],![1,-1,-1,-1,0,1,1],![1,0,0,-1,1,0,1],![1,-1,-1,-1,1,1,0]],
    ![![0,0,1,1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]],
    ![1,1,1,1,1,1,1,1,1,1,4,1],
    ![1,1,1,-1,1,1,0,0,-1,1,-1,1]⟩

def orientation : Place :=
  ⟨⟨![0,4,1,5,2,6,3], ![0,2,4,6,1,3,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,1,1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![2,0,4,5,1,3,6], ![1,4,0,5,2,3,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,1,1,1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 0 608075) =
      unpack 1139111227361831 := by decide +kernel

def core : Finset (Fin 12) := {0,1,4,5,9,11}

def hot : Finset (Fin 12) := {3,6,7,8,10}

def paidRow : Fin 12 → Payment :=
  ![⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,0,1])]⟩,
    ⟨9914033650,[(19828067300,![3,-1,2,1,0,1,1]), (583178450,![0,17,15,2,0,2,-15]), (11663569,![0,0,100,53,-102,2,36]), (889151,![0,0,0,223,18,-118,-124]), (460700,![0,0,0,0,193,48,-165]), (189550,![0,0,0,0,0,271,-244]), (14450344250,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,-1,0,0,0,0,1])]⟩,
    ⟨39475667271385800,[(2322098074787400,![17,-6,12,6,0,6,6]), (45982140094800,![0,101,87,18,0,18,-84]), (330387312600,![0,0,1183,600,-1212,-6,432]), (2258026700,![0,0,0,14778,102,-8831,-8903]), (3816065123,![0,0,0,0,4200,-23,-3857]), (238232033,![0,0,0,0,0,13151,2009]), (43624049308421400,![0,0,0,0,0,0,1])]⟩,
    ⟨872805943765,[(374059690185,![7,-2,4,2,0,2,2]), (1165294985,![0,107,66,-23,0,47,-72]), (47888835,![0,0,511,378,-428,-56,104]), (21161497,![0,0,0,565,210,-300,-444]), (742045,![0,0,0,0,1487,168,-1026]), (92677515,![0,0,0,0,0,95,4]), (955492822648,![0,0,0,0,0,0,1])]⟩,
    ⟨336073168200,[(14003048675,![24,-6,12,6,5,11,6]), (2000435525,![0,42,36,6,5,11,-42]), (396780600,![0,0,121,54,-109,-13,42]), (18958800,![0,0,0,293,-29,-140,-162]), (250712,![0,0,0,0,1525,421,-756]), (1624392,![0,0,0,0,0,407,-202]), (273317490600,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨167099020628851773462,[(6426885408801991287,![26,-11,12,6,5,11,11]), (16107482227573913,![0,399,418,66,-75,121,-321]), (25918880196812746,![0,0,307,243,-342,-83,60]), (543497000046,![0,0,0,52709,7081,-30214,-45251]), (27454192766,![0,0,0,0,115473,2756,-63832]), (55956190654,![0,0,0,0,0,51722,25673]), (218047389897576735132,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,1,0,0,0])]⟩]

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

/-- The exchanging rows need not preserve credit. An initially positive
strict-deficit witness outside the decreasing group survives both choices
of the minimum. -/
theorem exchange_survivor {n k m : ℕ} {a : Fin 11} {f : Thirteen.Family n a m}
    {p : Place} {B : Data n} {C D : Finset (Fin n)} {slot : Fin n}
    (hf : Marking B f p) (hb : Body B) (mark : Place)
    (hk : Transport.mask mark.σ mark.d (Interpolation.retained a m) = unpack k)
    (hc : C.Nonempty) (hd : Disjoint C D)
    (eq : ∀ a b, ∑ j ∈ C, component B a b j = ∑ j ∈ D, component B a b j)
    (hs : slot ∉ C) (strict : B.credit slot < (B.mass slot : ℤ))
    (branches : ∀ i ∈ C, Ready B (Finset.univ.erase i)) :
    Nine.Canonical (· < benchmark) k := by
  intro x hcap he
  rw [← hk] at he
  have h := Transport.switch_related mark.σ mark.d x
  have hy := (Transport.exact_switch_iff mark.σ mark.d x (Interpolation.retained a m)).mpr he
  obtain ⟨w,hw,hh⟩ := marked hf (h.cap.trans_le hcap) hy
  rw [← h.length, ← (Transport.switch_related p.σ p.d (Transport.switch mark.σ mark.d x)).length]
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image C w hc
  have hp (j) : 0 ≤ shift w C D i j := by
    refine add_nonneg (sub_nonneg.mpr ?_) (ite_nonneg (hh.pos i) le_rfl)
    split
    · exact hmin j ‹_›
    · exact hh.pos j
  have hp' : 0 < shift w C D i slot := by
    rw [shift,if_neg hs,sub_zero]
    exact add_pos_of_pos_of_nonneg (hw slot) (ite_nonneg (hh.pos i) le_rfl)
  have hf' := carry (B' := B) hh hp hh.diagonal (fun a b => shift_sum i w _ (eq a b))
  apply branches i hi hf'
  · apply Finset.sum_lt_sum
    · exact fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hb.2.1 j) (hp j)
    · exact ⟨slot,Finset.mem_univ _,mul_lt_mul_of_pos_left (by exact_mod_cast strict) hp'⟩
  intro j hj
  by_cases e : j = i
  · subst j
    simp [shift,hi,Finset.disjoint_left.mp hd hi]
  exact (hj (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)).elim

theorem unequal_credit :
    source.credit 2 + source.credit 3 < source.credit 1 + source.credit 4 := by decide +kernel

theorem reduced (h₂ : remainder 2) (h₃ : remainder 3) :
    Nine.Canonical (· < benchmark) 1139111227361831 := by
  refine exchange_survivor (C := {2,3}) (D := {1,4}) (slot := 8) signs body key binding
    (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 12)).erase 2,
        Grant (paidRow i) source (band core (hot.erase 2) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 2) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₂ hex hgap hs
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 12)).erase 3,
        Grant (paidRow i) source (band core (hot.erase 3) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 3) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) h₃ hex hgap hs

end QubitSettings.Seven.Census.Deletion.Ten.Joint1640
