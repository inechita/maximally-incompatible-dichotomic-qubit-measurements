import QubitMeasurements.Seven.TenComparison
import QubitMeasurements.Seven.CoverBounds
import QubitMeasurements.Seven.DoubleData280
import QubitMeasurements.Seven.TenDoubledRays

/-! The doubled-contact comparison only requires ten marked rows.
These two twelve-contact lists supply them all under the same chart.
Each native ten-deletion family has its own seven-column frame proof. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Doubled

open Thirteen.SixContacts
open Thirteen.Doubled (Marked place280 words)

theorem via_doubled {k m n : ℕ} {a : Fin 11}
    (f : Thirteen.Family n a m) (key p : Place) (A : Fin n → Form 7)
    (hk : Transport.mask key.σ key.d (Interpolation.retained a m) = unpack k)
    (hp : Marked p (Interpolation.retained a m))
    (ha : ∀ i, Fits (A i) (ray f p i)) :
    Nine.Canonical (· < benchmark) k := by
  intro x hc he
  rw [← hk] at he
  have h := Transport.switch_related key.σ key.d x
  have hy := (Transport.exact_switch_iff key.σ key.d x (Interpolation.retained a m)).mpr he
  have hi := Thirteen.Doubled.on_retained f p A hp ha
    (h.cap.trans_le hc) (fun t ht => (hy t).mpr ht)
  rw [← h.length, ← (Transport.switch_related p.σ p.d (Transport.switch key.σ key.d x)).length]
  exact (Thirteen.Doubled.input_lt hi).trans Thirteen.A4.benchmark_lower

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/-- Reproduce the original ten probes, including the two extra corners. -/
theorem probes : (fun i => index place280 (words i)) =
    ![56,59,60,63,48,51,3,15,35,31] := Thirteen.Doubled.literal280


/- Twelve-contact ID 940. -/
def canonical940 : Place :=
  ⟨⟨![4,1,0,5,2,3,6], ![2,1,4,5,0,3,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,1]⟩

def forms940 : Fin 13 → Form 7 :=
  ![⟨1,[(1,![0,0,1,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,-1,1])]⟩,
    ⟨9200493120,[(109529680,![12,7,-7,7,-7,-7,7]), (1152944,![0,95,-35,-49,49,-35,35]), (532128,![0,0,130,-84,-49,35,98]), (105317,![0,0,0,192,-161,-210,49]), (62491,![0,0,0,0,241,210,-161]), (197600,![0,0,0,0,0,69,-77]), (838140160,![0,0,0,0,0,0,1])]⟩]

theorem binding940 :
    Transport.mask canonical940.σ canonical940.d (Interpolation.retained 0 611915) =
      unpack 17670653743363 := by decide +kernel

theorem marks940 :
    Marked place280 (Interpolation.retained 0 611915) := by decide +kernel

theorem frame940 :
    ∀ i, Fits (forms940 i) (ray DoubledRays.rec940 place280 i) := by decide +kernel

theorem bound940 : Nine.Canonical (· < benchmark) 17670653743363 :=
  via_doubled DoubledRays.rec940 canonical940 place280 forms940 binding940 marks940 frame940

/- Twelve-contact ID 1543. -/
def canonical1543 : Place :=
  ⟨⟨![2,1,0,5,6,3,4], ![2,1,0,5,6,3,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,1,1]⟩

def forms1543 : Fin 15 → Form 7 :=
  ![⟨1,[(1,![0,0,1,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,1,-1])]⟩,
    ⟨53106171338220,[(632216325455,![12,7,-7,0,0,7,-7]), (6654908689,![0,95,-35,-84,84,-49,49]), (3071496318,![0,0,130,-49,-84,49,84]), (92779698,![0,0,0,629,-322,567,-224]), (454974,![0,0,0,0,5302,1603,-5145]), (60591570,![0,0,0,0,0,307,-175]), (3855078049680,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,-1,1])]⟩,
    ⟨1350872402880,[(16081814320,![12,7,-7,7,-7,0,0]), (169282256,![0,95,-35,-49,49,-84,84]), (78130272,![0,0,130,-84,-49,84,49]), (15463283,![0,0,0,192,-161,-49,-112]), (75829,![0,0,0,0,2651,-2261,2800]), (1541280,![0,0,0,0,0,307,-175]), (98062398720,![0,0,0,0,0,0,1])]⟩]

theorem binding1543 :
    Transport.mask canonical1543.σ canonical1543.d (Interpolation.retained 0 607947) =
      unpack 598134325932615 := by decide +kernel

theorem marks1543 :
    Marked place280 (Interpolation.retained 0 607947) := by decide +kernel

theorem frame1543 :
    ∀ i, Fits (forms1543 i) (ray DoubledRays.rec1543 place280 i) := by decide +kernel

theorem bound1543 : Nine.Canonical (· < benchmark) 598134325932615 :=
  via_doubled DoubledRays.rec1543 canonical1543 place280 forms1543 binding1543 marks1543 frame1543

def keysDoubled : List ℕ := [17670653743363,598134325932615]

theorem strict {k : ℕ} (hk : k ∈ keysDoubled) : Nine.Canonical (· < benchmark) k := by
  simp only [keysDoubled,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl
  · exact bound940
  · exact bound1543

theorem excluded {k : ℕ} (hk : k ∈ keysDoubled) : Nine.Canonical (· < R 7) k := by
  intro x hc he
  exact (strict hk x hc he).trans_le benchmark_le_R

end QubitSettings.Seven.Census.Deletion.Ten.Doubled
