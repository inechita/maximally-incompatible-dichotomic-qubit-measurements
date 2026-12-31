import QubitMeasurements.Seven.TenWeightsRays
import QubitMeasurements.Seven.TenComparison

/-!
# A strict marked-frame inequality with no scarce branch

For twelve-contact ID 1956, reducing the body credit of row 3 by one
leaves room for its full frame payment. Its three diagonal weights sum
to nine. Every native coefficient is positive at the exact mask.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Weighted

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem marked_canonical {n k m : ℕ} {a : Fin 11} {f : Thirteen.Family n a m}
    {p : Place} {B : Data n} (hf : Marking B f p) (hb : Body B)
    (hp : Ready B Finset.univ) (key : Place)
    (hk : Transport.mask key.σ key.d (Interpolation.retained a m) = unpack k) :
    Nine.Canonical (· < benchmark) k := by
  intro x hc he
  rw [← hk] at he
  have h := Transport.switch_related key.σ key.d x
  have hy := (Transport.exact_switch_iff key.σ key.d x (Interpolation.retained a m)).mpr he
  obtain ⟨w,hw,hh⟩ := marked hf (h.cap.trans_le hc) hy
  rw [← h.length, ← (Transport.switch_related p.σ p.d (Transport.switch key.σ key.d x)).length]
  exact hp hh (gap_of_positive hb hw) (fun i hi => (hi (Finset.mem_univ i)).elim)

def source1956 : Data 16 :=
  ⟨![
    ![![0,1,0,0,0,0,1],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,1,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,-1,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,-1,0,0,0,-1],![0,0,1,0,0,-1,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-1,0,1],![0,0,0,-1,0,0,-1],![0,0,0,0,0,0,0],![0,0,0,1,-1,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,-1,0,1],![0,0,0,0,0,0,0],![0,0,-1,0,0,0,-1],![0,0,0,0,0,0,0],![0,0,1,0,-1,0,0]],
    ![![0,1,1,0,-1,0,1],![1,0,1,0,-1,0,1],![1,1,0,0,-1,0,1],![0,0,0,0,0,0,0],![-1,-1,-1,0,0,0,-1],![0,0,0,0,0,0,0],![1,1,1,0,-1,0,0]],
    ![![0,0,0,0,0,0,0],![0,0,-1,0,1,0,0],![0,-1,0,0,-1,0,0],![0,0,0,0,0,0,0],![0,1,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,-1,0,0],![0,0,0,0,0,0,0],![1,0,0,0,-1,0,0],![0,0,0,0,0,0,0],![-1,0,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,0,-1,-1,1],![0,0,0,0,0,0,0],![1,0,0,0,-1,-1,1],![0,0,0,0,0,0,0],![-1,0,-1,0,0,1,-1],![-1,0,-1,0,1,0,-1],![1,0,1,0,-1,-1,0]],
    ![![0,0,0,0,-1,1,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,0,-1,0],![1,0,0,0,-1,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,0,0,-1,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![-1,0,0,0,0,0,-1],![0,0,0,0,0,0,0],![1,0,0,0,-1,0,0]],
    ![![0,0,1,-1,0,0,0],![0,0,0,0,0,0,0],![1,0,0,-1,0,0,0],![-1,0,-1,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0]],
    ![![0,0,1,-1,-1,0,1],![0,0,0,0,0,0,0],![1,0,0,-1,-1,0,1],![-1,0,-1,0,1,0,-1],![-1,0,-1,1,0,0,-1],![0,0,0,0,0,0,0],![1,0,1,-1,-1,0,0]],
    ![![0,0,1,1,-1,0,1],![0,0,0,0,0,0,0],![1,0,0,1,-1,0,1],![1,0,1,0,-1,0,1],![-1,0,-1,-1,0,0,-1],![0,0,0,0,0,0,0],![1,0,1,1,-1,0,0]],
    ![![0,0,1,0,0,0,1],![0,0,0,0,0,0,0],![1,0,0,0,0,0,1],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![0,0,0,0,0,0,0],![1,0,1,0,0,0,0]],
    ![![0,0,1,0,-1,1,1],![0,0,0,0,0,0,0],![1,0,0,0,-1,1,1],![0,0,0,0,0,0,0],![-1,0,-1,0,0,-1,-1],![1,0,1,0,-1,0,1],![1,0,1,0,-1,1,0]],
    ![![0,-1,1,0,-1,0,1],![-1,0,-1,0,1,0,-1],![1,-1,0,0,-1,0,1],![0,0,0,0,0,0,0],![-1,1,-1,0,0,0,-1],![0,0,0,0,0,0,0],![1,-1,1,0,-1,0,0]]],
    ![1,1,1,1,2,1,1,2,1,1,1,2,2,1,2,2],
    ![1,1,1,0,2,1,1,2,1,1,1,2,2,1,2,2]⟩

def orientation1956 : Place :=
  ⟨⟨![0,1,4,6,5,3,2], ![0,1,6,5,2,4,3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,-1,-1,-1,-1]⟩

theorem signs1956 : Marking source1956 Rays.rec1956 orientation1956 := by
  constructor <;> decide +kernel

theorem body1956 : Body source1956 := by decide +kernel

def key1956 : Place :=
  ⟨⟨![5,2,6,1,4,3,0], ![6,3,1,5,4,0,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,-1,-1,-1]⟩

theorem binding1956 :
    Transport.mask key1956.σ key1956.d (Interpolation.retained 2 3774756) =
      unpack 11544911016956929 := by decide +kernel

def payment1956 : Fin 16 → Payment :=
  ![⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,1,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,-1,0,1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,0,-1,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,1,1,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,-1,1,1])]⟩,
    ⟨1,[(1,![1,-1,1,0,-1,0,1])]⟩]

theorem grants1956 :
    ∀ i, Grant (payment1956 i) source1956 (band ∅ ∅ i) := by decide +kernel

theorem paid1956 : Paid source1956 ∅ ∅ Finset.univ :=
  fun i _ => ⟨_,grants1956 i⟩

theorem ready1956 : Ready source1956 Finset.univ := by
  refine solve body1956 (by decide +kernel) (by decide +kernel) paid1956 ?_
  intro i hi
  simp at hi

theorem strict1956 : Nine.Canonical (· < benchmark) 11544911016956929 :=
  marked_canonical signs1956 body1956 ready1956 key1956 binding1956

theorem excluded1956 : Nine.Canonical (· < R 7) 11544911016956929 := by
  intro x hc he
  exact (strict1956 x hc he).trans_le benchmark_le_R

end QubitSettings.Seven.Census.Deletion.Ten.Weighted
