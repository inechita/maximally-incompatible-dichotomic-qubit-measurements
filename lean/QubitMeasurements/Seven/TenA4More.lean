import QubitMeasurements.Seven.TenA4Closed

/-! The native exceptional words at ID 2057 differ in the leading coordinate,
so normalized unsigned indices differ by 63. The full signed permutation is
checked in the same convention as the other seven. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Paired

open Thirteen.SixContacts (Place Form ray)

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/- Twelve contacts, record 2057. -/
def key2057 : Place :=
  ⟨⟨![6,3,0,2,4,5,1], ![2,6,3,1,4,5,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,1,1]⟩

def orient2057 : Place :=
  ⟨⟨![4,3,1,0,2,5,6], ![3,2,4,1,0,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,1,1]⟩

def rows2057 : Finset (Fin 64) := {7,15,35,40,42,44,46,47,48,50,51,56}

def original2057 : Fin 12 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,0,1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,-1,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,0,1,0,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩]

def reduced2057 : Fin 12 → Form 6 :=
  ![⟨1,[(1,![0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,1,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![-1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0])]⟩]

theorem binding2057 :
    Transport.mask key2057.σ key2057.d (Interpolation.retained 0 738899) =
      unpack 22522413364283959 := by decide +kernel

theorem positions2057 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient2057 (Slack.word t) ∈ Interpolation.retained 0 738899 ↔
      t ∈ rows2057 := by decide +kernel

theorem pattern2057 : Pattern rows2057 := by
  constructor <;> decide +kernel

theorem price2057 : ∀ j, ray NewRays.rec2057 orient2057 j (Slack.word 39) =
    if j = 4 then 1 else 0 := by decide +kernel

theorem longFits2057 : ∀ j, Fits (original2057 j) (ray NewRays.rec2057 orient2057 j) := by
  decide +kernel

theorem shortFits2057 : ∀ j, Fits (reduced2057 j)
    (fun s => ray NewRays.rec2057 orient2057 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound2057 : Nine.Canonical (· < R 7) 22522413364283959 :=
  paired_compare NewRays.rec2057 key2057 orient2057 rows2057 4 original2057 reduced2057
    binding2057 positions2057 pattern2057 price2057 longFits2057 rfl shortFits2057 rfl

def keysPaired : List ℕ := 22522413364283959 :: keysA4

theorem excluded_all {k : ℕ} (hk : k ∈ keysPaired) : Nine.Canonical (· < R 7) k := by
  rcases List.mem_cons.mp hk with rfl | h
  · exact bound2057
  · exact excluded h

end QubitSettings.Seven.Census.Deletion.Ten.Paired
