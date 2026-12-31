import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 1947. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 11 where
  seeds := ![seed007,seed009,seed023,seed035,seed045,seed063,seed064,seed068,seed156,seed157,seed228]
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(15, fork 5 [(49, fork 8 [(32, fork 9 [(30, fork 10 [(1, fork 3 [(59, fork 6 [(54, fork 7 [(58, leaf)])]), (54, fork 4 [(59, fork 7 [(50, leaf)])])])])])])])])])]

theorem certified : pivots.Good 0 726611 := by decide +kernel

def nativeFamily : Thirteen.Family 11 0 726611 := certified.family

end

def unscaled : Data 11 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,0,-1,0,1,0],![0,0,0,0,0,0,0],![0,-1,0,0,0,-1,0],![0,0,0,0,0,0,0],![0,1,0,-1,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,-1,0,0,0],![0,-1,0,1,0,0,0],![0,-1,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0],![1,0,1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,1,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,1,0,0,0,-1],![0,0,-1,0,0,-1,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-1,1,0],![0,0,0,0,0,0,0],![0,0,-1,0,0,-1,0],![0,0,1,0,-1,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-1,0,1],![0,0,0,-1,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,0,-1],![0,0,0,0,0,0,0],![0,0,1,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,-1,0,-1,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-1,-1],![0,0,0,0,-1,0,1],![0,0,0,0,-1,1,0]],
    ![![0,0,0,1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0]],
    ![![0,1,0,0,0,0,1],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0]],
    ![![0,1,0,0,1,0,0],![1,0,0,0,1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]],
    ![1,1,1,1,1,1,1,1,1,1,1],
    ![0,0,1,-1,1,1,-1,1,1,1,-1]⟩

def scaleRow : Fin 11 → ℕ := ![6,4,5,5,5,5,5,5,5,5,9]

def source : Data 11 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,0,-6,0,6,0],![0,0,0,0,0,0,0],![0,-6,0,0,0,-6,0],![0,0,0,0,0,0,0],![0,6,0,-6,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-4,-4,0,0,0],![0,-4,0,4,0,0,0],![0,-4,4,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,5,5,0,0,0],![0,0,0,0,0,0,0],![5,0,0,5,0,0,0],![5,0,5,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,5,-5],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,5,0,0,0,-5],![0,0,-5,0,0,-5,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-5,5,0],![0,0,0,0,0,0,0],![0,0,-5,0,0,-5,0],![0,0,5,0,-5,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-5,0,5],![0,0,0,-5,0,0,-5],![0,0,0,0,0,0,0],![0,0,0,5,-5,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,5,0,-5],![0,0,0,0,0,0,0],![0,0,5,0,0,0,-5],![0,0,0,0,0,0,0],![0,0,-5,0,-5,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-5,-5],![0,0,0,0,-5,0,5],![0,0,0,0,-5,5,0]],
    ![![0,0,0,5,0,0,5],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![5,0,0,0,0,0,5],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![5,0,0,5,0,0,0]],
    ![![0,5,0,0,0,0,5],![5,0,0,0,0,0,5],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![5,5,0,0,0,0,0]],
    ![![0,9,0,0,9,0,0],![9,0,0,0,9,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![9,9,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]]],
    ![6,4,5,5,5,5,5,5,5,5,9],
    ![0,0,5,-5,5,5,-5,5,5,5,-9]⟩

def orientation : Place :=
  ⟨⟨![0,1,3,2,5,4,6], ![0,1,3,2,5,4,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,1,1,1,1]⟩

theorem signs : Marking unscaled nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![3,4,2,1,6,5,0], ![6,3,2,0,1,5,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 0 726611) =
      unpack 9572348234565459 := by decide +kernel

def core : Finset (Fin 11) := {2,4,5,7,8,9}

def hot : Finset (Fin 11) := {0,1,3,6,10}

def paidRow : Fin 11 → Payment :=
  ![⟨12515286200403294216850525184190241334979010,[(1401487816394545824955265978072815379057,![893,300,300,600,0,0,600]), (40102471783367868859778887805751897,![0,104843,-30000,-149300,0,89300,29300]), (3745487163204433952618239672174,![0,0,12748322,-1181775,-7863225,10113225,-4545000]), (203407755147141730450769647,![0,0,0,965273203,-2089514550,1038847950,2045856600]), (402390445388329846710482,![0,0,0,0,6444257287,-4447049025,-5876220900]), (6912663604743768413168604,![0,0,0,0,0,337134919,-57451575]), (1441156201606087109411934028384069164925185,![0,0,0,0,0,0,1])]⟩,
    ⟨1776961318437123769251600302706263740724554770,[(184907525331646594094859552831036809648757,![961,300,300,600,0,0,600]), (57206176818874050705336618764049379590,![0,32323,-28220,-37220,0,0,10830]), (458474458661117473398985634604653,![0,0,11990883,-822500,-9696900,9696900,-2874000]), (3760327117689931240453654243,![0,0,0,3940952333,-3844014900,246750000,4185535800]), (22367238774840665261063895,![0,0,0,0,50396970055,-53174673192,-52246114392]), (1467869333203491604173717,![0,0,0,0,0,12010363571,3541012260]), (160191321158439882349028558714904520151521593,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(5,![1,0,1,1,0,0,0])]⟩,
    ⟨1869641748535560916532,[(84983715842525496206,![44,15,15,30,0,0,30]), (217349656886254466,![0,391,-225,-450,0,0,210]), (149343883175014,![0,0,32018,-870,-11730,21505,-15625]), (64395079754555,![0,0,0,27204,-32888,1595,30941]), (7311612694001,![0,0,0,0,112796,-86245,-89755]), (312187250606,![0,0,0,0,0,106189,-7435]), (1824040300845996999612,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(5,![0,0,1,0,-1,1,0])]⟩,
    ⟨1,[(5,![0,0,0,1,-1,0,1])]⟩,
    ⟨1055581240218966744192,[(109198059332996559744,![29,10,10,20,0,0,20]), (284369946179678541,![0,256,-150,-300,0,0,135]), (4184032693663459,![0,0,3942,-180,-320,1920,-2575]), (838553525243616,![0,0,0,5748,-6620,300,6065]), (23984966432,![0,0,0,0,1701466,-1448160,-1458085]), (14018130432,![0,0,0,0,0,354053,36735]), (931367765341977417792,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(5,![0,0,0,0,1,-1,-1])]⟩,
    ⟨1,[(5,![1,0,0,1,0,0,1])]⟩,
    ⟨1,[(5,![1,1,0,0,0,0,1])]⟩,
    ⟨150646377486689070971,[(1099608594793350883,![137,75,30,60,45,0,60]), (95341785675724065,![0,173,-150,-300,186,0,-26]), (1251732116681763,![0,0,2087,-670,-1280,1730,-900]), (137841919914669,![0,0,0,3142,-7485,3350,8270]), (1941016313867,![0,0,0,0,49403,-29310,-46470]), (77707923577,![0,0,0,0,0,39241,1890]), (325263499374053113506,![0,0,0,0,0,0,1])]⟩]

theorem grants : ∀ j, Grant (paidRow j) source (band core hot j) :=
  by decide +kernel

theorem paidCore : Paid source core hot Finset.univ :=
  fun j _ => ⟨_,grants j⟩

theorem rich_bound {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} {w : Fin 11 → ℝ}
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

/-! The scaled rows 4+6 and 3+7 have identical components and credit.
The first possible minimum discards a core row and uses a direct cone
proof. The second discards a hot row and uses the full rich/scarce split.
Both alternatives include the equality boundary. -/

def remainder : Prop :=
  ∀ i ∈ core, Scarce source core (hot.erase 6) (Finset.univ.erase 6) i

theorem reduced (ha : Ready source (Finset.univ.erase 4)) (hb : remainder) :
    Nine.Canonical (· < benchmark) 9572348234565459 := by
  refine rescaled signs scaleRow (by decide +kernel) (by decide +kernel)
    (by decide +kernel) body ?_ key binding
  refine Thirteen.Loss.exchange (C := {4,6}) (D := {3,7}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ha
  · have hp : ∀ i ∈ (Finset.univ : Finset (Fin 11)).erase 6,
        Grant (paidRow i) source (band core (hot.erase 6) i) := by decide +kernel
    intro x w hex hgap hs
    exact solve (C := core) (D := hot.erase 6) body (by decide +kernel) (by decide +kernel)
      (fun i hi => ⟨_,hp i hi⟩) hb hex hgap hs

end QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
