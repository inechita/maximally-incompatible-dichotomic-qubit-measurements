import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 1544. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 16 where
  seeds := ![seed003,seed010,seed012,seed018,seed022,seed024,seed042,seed045,seed148,seed150,seed154,seed156,seed157,seed228,seed229,seed283]
  tree := fork 5 [(14, fork 0 [(46, fork 1 [(30, fork 2 [(15, fork 8 [(56, fork 10 [(6, fork 13 [(1, fork 3 [(55, fork 6 [(51, fork 7 [(53, leaf)])]), (51, fork 4 [(55, fork 7 [(59, leaf)])])])])])])])])]), (15, fork 13 [(1, fork 1 [(30, fork 0 [(31, fork 6 [(59, fork 3 [(51, fork 4 [(53, fork 8 [(56, fork 10 [(52, fork 11 [(14, leaf)])])]), (52, fork 8 [(48, fork 9 [(53, fork 11 [(6, leaf)])])])])]), (51, fork 7 [(59, fork 4 [(55, fork 8 [(56, fork 10 [(54, fork 11 [(14, leaf)])])]), (54, fork 8 [(48, fork 9 [(55, fork 11 [(6, leaf)])])])])])])]), (31, fork 12 [(30, fork 6 [(59, fork 3 [(51, fork 4 [(53, fork 8 [(56, fork 10 [(52, fork 11 [(46, leaf)])])]), (52, fork 8 [(48, fork 9 [(53, fork 11 [(38, leaf)])])])])]), (51, fork 7 [(59, fork 4 [(55, fork 8 [(56, fork 10 [(54, fork 11 [(46, leaf)])])]), (54, fork 8 [(48, fork 9 [(55, fork 11 [(38, leaf)])])])])])])])])]), (30, fork 11 [(6, fork 0 [(17, fork 2 [(31, fork 8 [(16, fork 9 [(46, fork 14 [(1, fork 3 [(19, fork 4 [(22, fork 7 [(59, leaf)])]), (22, fork 6 [(19, fork 7 [(20, leaf)])])])])])])]), (19, fork 2 [(31, fork 4 [(22, fork 7 [(59, fork 8 [(18, fork 9 [(46, fork 13 [(17, fork 14 [(51, leaf)])])])])])])]), (31, fork 8 [(48, fork 9 [(46, fork 13 [(17, fork 14 [(15, fork 3 [(19, fork 4 [(22, fork 7 [(59, leaf)])]), (22, fork 6 [(19, fork 7 [(52, leaf)])])])])])])]), (46, fork 2 [(31, fork 8 [(56, fork 13 [(17, fork 14 [(14, fork 3 [(19, fork 4 [(22, fork 7 [(59, leaf)])]), (22, fork 6 [(19, fork 7 [(53, leaf)])])])])])])])]), (14, fork 0 [(46, fork 2 [(15, fork 8 [(56, fork 10 [(6, fork 13 [(1, fork 3 [(55, fork 6 [(51, fork 7 [(53, leaf)])]), (51, fork 4 [(55, fork 7 [(59, leaf)])])])])])])])]), (46, fork 2 [(31, fork 8 [(56, fork 10 [(6, fork 13 [(17, fork 14 [(14, fork 3 [(19, fork 4 [(23, fork 7 [(59, leaf)])]), (23, fork 6 [(19, fork 7 [(53, leaf)])])])])])])])])]), (31, fork 13 [(17, fork 6 [(19, fork 7 [(52, fork 8 [(48, fork 9 [(23, fork 11 [(38, fork 12 [(22, fork 14 [(54, fork 15 [(59, leaf)])])])])])]), (59, fork 12 [(30, fork 14 [(15, fork 4 [(23, fork 8 [(56, fork 10 [(52, fork 11 [(46, leaf)])])]), (52, fork 8 [(48, fork 9 [(23, fork 11 [(38, leaf)])])])])])])]), (59, fork 3 [(19, fork 12 [(30, fork 14 [(15, fork 4 [(53, fork 8 [(56, fork 10 [(52, fork 11 [(46, leaf)])])]), (52, fork 8 [(48, fork 9 [(53, fork 11 [(38, leaf)])])])])])])])])])]

theorem certified : pivots.Good 0 190579 := by decide +kernel

def nativeFamily : Thirteen.Family 16 0 190579 := certified.family

end

def source : Data 16 :=
  ⟨![
    ![![0,0,0,0,0,0,0],![0,0,0,-1,0,0,-1],![0,0,0,0,0,0,0],![0,-1,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,0,1,0,0,0]],
    ![![0,1,0,-1,0,0,0],![1,0,0,-1,0,0,0],![0,0,0,0,0,0,0],![-1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,1,0,0,0,-1],![0,1,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,-1,-1,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0],![0,0,1,0,-1,0,0],![0,0,-1,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,1,0,1,0],![0,0,1,0,0,1,0],![0,0,0,0,0,0,0],![0,0,1,1,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,1,0,0,0,0],![1,0,1,0,0,0,0],![1,1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-1,-1,0],![0,0,0,-1,0,1,0],![0,0,0,-1,1,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,1,1,0],![0,0,0,0,0,0,0],![0,0,1,0,0,1,0],![0,0,1,0,1,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,1,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![1,0,0,0,0,1,0]],
    ![![0,0,1,1,0,1,1],![0,0,0,0,0,0,0],![1,0,0,1,0,1,1],![1,0,1,0,0,1,1],![0,0,0,0,0,0,0],![1,0,1,1,0,0,1],![1,0,1,1,0,1,0]],
    ![![0,0,-1,0,0,0,1],![0,0,0,0,0,0,0],![-1,0,0,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,-1,0,0,0,0]],
    ![![0,0,0,1,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,0,1,0,0,0]],
    ![![0,1,0,0,0,0,1],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0]],
    ![![0,1,0,0,-1,0,0],![1,0,0,0,-1,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,-1,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,1,1,1,-1,0,0],![1,0,1,1,-1,0,0],![1,1,0,1,-1,0,0],![1,1,1,0,-1,0,0],![-1,-1,-1,-1,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,2,2,2,-1,1,2],![2,0,1,1,-1,0,1],![2,1,0,1,0,1,1],![2,1,1,0,-1,0,1],![-1,-1,0,-1,0,1,0],![1,0,1,0,1,0,1],![2,1,1,1,0,1,0]]],
    ![1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,5],
    ![0,0,-1,1,0,1,0,-1,1,2,-1,1,1,1,2,5]⟩

def orientation : Place :=
  ⟨⟨![0,1,3,2,5,4,6], ![0,1,3,2,5,4,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,1,-1,1,1]⟩

theorem signs : Marking source nativeFamily orientation := by
  constructor <;> decide +kernel

theorem body : Body source := by decide +kernel

def key : Place :=
  ⟨⟨![4,2,1,0,5,6,3], ![3,2,1,6,0,4,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 0 190579) =
      unpack 598134325997621 := by decide +kernel

/-! All branches below use ordinary cone estimates. The fee and body
bound are needed only for the exchange interface. No ordering of
the positive expansion coefficients is assumed. -/
theorem split37 {E : Finset (Fin 16)}
    (hu : ({4,6} : Finset (Fin 16)) ⊆ E)
    (h3 : Ready source (E.erase 3)) (h7 : Ready source (E.erase 7)) :
    Ready source E := by
  refine Thirteen.Loss.exchange (C := {3,7}) (D := {4,6}) (by decide) (by decide)
    hu (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact h3
  · exact h7

theorem reduced
    (h20 : Ready source ((Finset.univ.erase 2).erase 0))
    (h212 : Ready source ((Finset.univ.erase 2).erase 12))
    (h120 : Ready source ((Finset.univ.erase 12).erase 0))
    (h125 : Ready source ((Finset.univ.erase 12).erase 5))
    (h1210 : Ready source ((Finset.univ.erase 12).erase 10)) :
    Nine.Canonical (· < benchmark) 598134325997621 := by
  refine Weighted.marked_canonical signs body ?_ key binding
  refine Thirteen.Loss.exchange (C := {2,12}) (D := {5,10}) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · refine Thirteen.Loss.exchange (C := {0,12}) (D := {1,11}) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) ?_
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact h20
    · exact h212
  · refine Thirteen.Loss.exchange (C := {0,5,10}) (D := {1,2,11}) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) ?_
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact h120
    · exact h125
    · exact h1210

end QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
