import QubitMeasurements.Seven.TenA4Bridge
import QubitMeasurements.Seven.TenNewRays

/-! Native placements, omitted-row prices, and integer frame payments. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Paired

open Thirteen.SixContacts (Place Form ray)

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/- Twelve contacts, record 3318. -/
def key3318 : Place :=
  ⟨⟨![4,5,0,2,1,6,3], ![2,4,3,6,0,1,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

def orient3318 : Place :=
  ⟨⟨![2,3,0,5,6,1,4], ![2,5,0,1,6,3,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,1,1,-1]⟩

def rows3318 : Finset (Fin 64) := {7,15,34,35,42,44,46,47,48,50,51,56}

def original3318 : Fin 13 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,0,1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,1,0])]⟩,
    ⟨1,[(1,![1,0,-1,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,1,0,0])]⟩,
    ⟨1,[(1,![1,1,1,0,1,1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩]

def reduced3318 : Fin 13 → Form 6 :=
  ![⟨1,[(1,![0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,0,1,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,0,1,1,-1])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![-1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,-1,0,1,0])]⟩]

theorem binding3318 :
    Transport.mask key3318.σ key3318.d (Interpolation.retained 0 609875) =
      unpack 3458799771207114813 := by decide +kernel

theorem positions3318 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient3318 (Slack.word t) ∈ Interpolation.retained 0 609875 ↔
      t ∈ rows3318 := by decide +kernel

theorem pattern3318 : Pattern rows3318 := by
  constructor <;> decide +kernel

theorem price3318 : ∀ j, ray NewRays.rec3318 orient3318 j (Slack.word 39) =
    if j = 11 then 1 else 0 := by decide +kernel

theorem longFits3318 : ∀ j, Fits (original3318 j) (ray NewRays.rec3318 orient3318 j) := by
  decide +kernel

theorem shortFits3318 : ∀ j, Fits (reduced3318 j)
    (fun s => ray NewRays.rec3318 orient3318 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound3318 : Nine.Canonical (· < R 7) 3458799771207114813 :=
  paired_compare NewRays.rec3318 key3318 orient3318 rows3318 11 original3318 reduced3318
    binding3318 positions3318 pattern3318 price3318 longFits3318 rfl shortFits3318 rfl

/- Twelve contacts, record 3673. -/
def key3673 : Place :=
  ⟨⟨![3,6,0,1,4,5,2], ![2,3,6,0,4,5,1],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

def orient3673 : Place :=
  ⟨⟨![2,1,3,5,0,4,6], ![4,1,0,2,5,3,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,-1,-1,1]⟩

def rows3673 : Finset (Fin 64) := {7,15,32,34,35,41,43,45,47,48,56,61}

def original3673 : Fin 13 → Form 7 :=
  ![⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,1,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,1,-1,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,0,0,1,0])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,1,0,1,-1])]⟩]

def reduced3673 : Fin 13 → Form 6 :=
  ![⟨1,[(1,![-1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,-1,0,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,-1,0,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,0,-1,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0])]⟩]

theorem binding3673 :
    Transport.mask key3673.σ key3673.d (Interpolation.retained 0 609891) =
      unpack 5764607592894567707 := by decide +kernel

theorem positions3673 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient3673 (Slack.word t) ∈ Interpolation.retained 0 609891 ↔
      t ∈ rows3673 := by decide +kernel

theorem pattern3673 : Pattern rows3673 := by
  constructor <;> decide +kernel

theorem price3673 : ∀ j, ray NewRays.rec3673 orient3673 j (Slack.word 39) =
    if j = 0 then 1 else 0 := by decide +kernel

theorem longFits3673 : ∀ j, Fits (original3673 j) (ray NewRays.rec3673 orient3673 j) := by
  decide +kernel

theorem shortFits3673 : ∀ j, Fits (reduced3673 j)
    (fun s => ray NewRays.rec3673 orient3673 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound3673 : Nine.Canonical (· < R 7) 5764607592894567707 :=
  paired_compare NewRays.rec3673 key3673 orient3673 rows3673 0 original3673 reduced3673
    binding3673 positions3673 pattern3673 price3673 longFits3673 rfl shortFits3673 rfl

end QubitSettings.Seven.Census.Deletion.Ten.Paired
