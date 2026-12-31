import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 58. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 13 where
  seeds := ![seed003,seed007,seed009,seed010,seed021,seed022,seed040,seed064,seed090,seed156,seed157,seed228,seed246]
  tree := fork 7 [(57, fork 0 [(31, fork 9 [(32, fork 10 [(30, fork 1 [(39, fork 2 [(47, fork 5 [(55, fork 6 [(5, fork 8 [(60, fork 12 [(1, leaf)])]), (60, fork 11 [(5, fork 12 [(3, leaf)])])])])]), (47, fork 4 [(39, fork 5 [(43, fork 6 [(5, fork 8 [(60, fork 12 [(1, leaf)])]), (60, fork 11 [(5, fork 12 [(3, leaf)])])])])])])])]), (32, fork 3 [(31, fork 10 [(14, fork 1 [(39, fork 2 [(47, fork 5 [(55, fork 6 [(5, fork 8 [(60, fork 12 [(1, leaf)])]), (60, fork 11 [(5, fork 12 [(3, leaf)])])])])]), (47, fork 4 [(39, fork 5 [(43, fork 6 [(5, fork 8 [(60, fork 12 [(1, leaf)])]), (60, fork 11 [(5, fork 12 [(3, leaf)])])])])])])])])])]

theorem certified : pivots.Good 1 607847 := by decide +kernel

def nativeFamily : Thirteen.Family 13 1 607847 := certified.family

end

def unscaled : Data 13 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,1,0],![0,-1,0,0,0,-1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,-1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,-1,0,0,0],![0,-1,0,1,0,0,0],![0,-1,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,0,-1,0,0],![0,-1,0,0,1,0,0],![0,0,0,0,0,0,0],![0,-1,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,-1,1,0,0,0,0],![-1,0,-1,0,0,0,0],![1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0],![0,0,1,0,-1,0,0],![0,0,-1,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0],![0,0,0,0,0,0,0],![0,1,0,0,-1,0,0],![0,-1,0,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,-1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,-1,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,1,0,-1],![0,0,0,0,-1,-1,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,0,-1],![0,0,1,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,-1,-1,0,0,0]],
    ![![0,1,0,0,0,1,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,0,0,1],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0]],
    ![![0,0,1,1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]],
    ![1,1,1,1,1,1,1,1,1,1,1,1,1],
    ![0,0,-1,1,1,0,1,1,-1,0,1,1,1]⟩

def scaleRow : Fin 13 → ℕ := ![1,1,1,1,1,1,1,1,2,1,1,1,1]

def source : Data 13 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,-1,0,0,1,0],![0,-1,0,0,0,-1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,1,-1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,-1,0,0,0],![0,-1,0,1,0,0,0],![0,-1,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,0,-1,0,0],![0,-1,0,0,1,0,0],![0,0,0,0,0,0,0],![0,-1,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,-1,1,0,0,0,0],![-1,0,-1,0,0,0,0],![1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0],![0,0,1,0,-1,0,0],![0,0,-1,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0],![0,0,0,0,0,0,0],![0,1,0,0,-1,0,0],![0,-1,0,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,-1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,-1,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,1,0,-1],![0,0,0,0,-1,-1,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,2,0,0,-2],![0,0,2,0,0,0,-2],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,-2,-2,0,0,0]],
    ![![0,1,0,0,0,1,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![1,0,0,0,0,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,0,0,1],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0]],
    ![![0,0,1,1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]],
    ![1,1,1,1,1,1,1,1,2,1,1,1,1],
    ![0,0,-1,1,1,0,1,1,-2,0,1,1,1]⟩

def orientation : Place :=
  ⟨⟨![0,2,1,4,3,6,5], ![0,2,1,4,3,6,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,1,1]⟩

theorem signs : Marking unscaled nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![1,0,2,6,3,4,5], ![1,0,2,4,5,6,3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,1,1,1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 1 607847) =
      unpack 12889399527 := by decide +kernel

def core : Finset (Fin 13) := {3,4,6,7,10,12}

def hot : Finset (Fin 13) := {0,1,2,5,8,9}

def paidRow : Fin 13 → Payment :=
  ![⟨29014284141843,[(12434693203647,![7,-2,6,0,0,2,2]), (52467059931,![0,79,-41,0,0,47,12]), (403149747,![0,0,911,948,-474,-52,-336]), (92449434,![0,0,0,689,111,312,-717]), (94207421,![0,0,0,0,1341,1274,-1828]), (347106487,![0,0,0,0,0,374,-157]), (48564015702657,![0,0,0,0,0,0,1])]⟩,
    ⟨25080,[(50160,![3,-1,3,0,0,1,1]), (5016,![0,5,-5,-5,0,2,2]), (8360,![0,0,6,6,-3,1,-2]), (3135,![0,0,0,0,8,7,-8]), (1,![0,0,0,0,0,209,-136]), (28320,![0,0,0,0,0,0,1])]⟩,
    ⟨37342416035737996,[(2196612707984588,![17,-6,18,0,0,6,6]), (14547104026388,![0,151,-79,0,-85,36,36]), (688860079244,![0,0,718,906,-273,57,-396]), (155948833532,![0,0,0,667,-516,-342,222]), (12530356141,![0,0,0,0,4468,4497,-4218]), (614675851,![0,0,0,0,0,13597,-6810]), (57712254951459752,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,-1,1,0,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨175151463560079847,[(10303027268239991,![17,-6,18,0,0,6,6]), (68231968663841,![0,151,6,85,-85,36,36]), (773811519203,![0,0,1499,1782,-876,-66,-972]), (67423854241,![0,0,0,1733,-1932,-1008,690]), (82549706649,![0,0,0,0,3673,3574,-4654]), (6668467889,![0,0,0,0,0,7151,-2934]), (259947207769980061,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨1954753614870109808585761811056260,[(1012825707186585393049617518682,![193,-60,180,0,0,60,60]), (152787103211130697397739858,![0,6629,-780,0,0,3600,3600]), (330041758106106872134889,![0,0,357384,364595,-99435,10335,-254825]), (2860330548828898232017,![0,0,0,764893,108165,-568425,-279985]), (4506790757788389189,![0,0,0,0,56705338,47908905,-78278055]), (43717078636731633,![0,0,0,0,0,78852769,-11428455]), (221150995164509896273020810643332,![0,0,0,0,0,0,1])]⟩,
    ⟨6565596024351,[(312647429731,![21,-1,18,0,0,11,6]), (6652072973,![0,94,-54,0,0,58,3]), (235570881,![0,0,593,564,-282,-12,-234]), (11766027,![0,0,0,941,-174,144,-750]), (10953303,![0,0,0,0,1911,1858,-2698]), (393399165,![0,0,0,0,0,131,-110]), (9422382080748,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,1])]⟩,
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

/-! Positive row rescaling changes the ratio at which the weighted
and ordinary frame estimates meet. It keeps the entire original cone. -/
theorem rescaled {n k m : ℕ} {a : Fin 11} {f : Thirteen.Family n a m}
    {p : Place} {A B : Data n} (hf : Marking A f p)
    (r : Fin n → ℕ) (hr : ∀ i, 0 < r i)
    (hd : ∀ i j, B.form i j j = 0)
    (hm : ∀ i j l, component B j l i = (r i : ℤ) * component A j l i)
    (hb : Body B) (hp : Ready B Finset.univ) (key : Place)
    (hk : Transport.mask key.σ key.d (Interpolation.retained a m) = unpack k) :
    Nine.Canonical (· < benchmark) k := by
  intro x hc he
  rw [← hk] at he
  have h := Transport.switch_related key.σ key.d x
  have hy := (Transport.exact_switch_iff key.σ key.d x (Interpolation.retained a m)).mpr he
  obtain ⟨w,hw,hh⟩ := marked hf (h.cap.trans_le hc) hy
  rw [← h.length, ← (Transport.switch_related p.σ p.d (Transport.switch key.σ key.d x)).length]
  have hr' (i) : (0 : ℝ) < r i := by exact_mod_cast hr i
  have positive (i) : 0 < w i / (r i : ℝ) := div_pos (hw i) (hr' i)
  refine hp (w := fun i => w i / (r i : ℝ)) ?_ (gap_of_positive hb positive)
    (fun i hi => (hi (Finset.mem_univ i)).elim)
  refine Thirteen.Loss.carry hh (fun i => (positive i).le) hd ?_
  intro j l
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hm i j l, Int.cast_mul, Int.cast_natCast, ← mul_assoc, div_mul_cancel₀ _ (hr' i).ne']

/-! After exchanging {1,5} for {2,4}, a second exchange is available
on the face missing 1. Losing slot 3 is handled directly on the eleven
ordinary rows. The other two faces retain all six core minima. -/
theorem reduced (hd : Ready source ((Finset.univ.erase 1).erase 3))
    (h19 : Ready source ((Finset.univ.erase 1).erase 9))
    (h5 : Ready source (Finset.univ.erase 5)) :
    Nine.Canonical (· < benchmark) 12889399527 := by
  refine rescaled signs scaleRow (by decide +kernel) (by decide +kernel)
    (by decide +kernel) body ?_ key binding
  refine Thirteen.Loss.exchange (C := {1,5}) (D := {2,4}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · refine Thirteen.Loss.exchange (C := {3,9}) (D := {0,10}) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) ?_
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hd
    · exact h19
  · exact h5

end QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
