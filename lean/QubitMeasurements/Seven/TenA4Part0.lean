import QubitMeasurements.Seven.TenA4Bridge
import QubitMeasurements.Seven.TenNewRays

/-! Native placements, omitted-row prices, and integer frame payments. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Paired

open Thirteen.SixContacts (Place Form ray)

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/- Twelve contacts, record 435. -/
def key435 : Place :=
  ⟨⟨![3,2,1,5,6,0,4], ![5,2,1,0,6,3,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,-1,-1,-1]⟩

def orient435 : Place :=
  ⟨⟨![1,0,2,3,6,4,5], ![1,0,2,3,5,6,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,-1,1,1,1]⟩

def rows435 : Finset (Fin 64) := {7,15,34,35,40,43,44,45,47,48,50,56}

def original435 : Fin 13 → Form 7 :=
  ![⟨1,[(1,![1,1,0,0,0,1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,1,0,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,0,1,0,0])]⟩,
    ⟨1,[(1,![1,0,-1,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,1,0])]⟩,
    ⟨1,[(1,![0,0,0,1,0,1,-1])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,1,1,-1])]⟩]

def reduced435 : Fin 13 → Form 6 :=
  ![⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![-1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,-1,0])]⟩]

theorem binding435 :
    Transport.mask key435.σ key435.d (Interpolation.retained 0 674023) =
      unpack 302040547335 := by decide +kernel

theorem positions435 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient435 (Slack.word t) ∈ Interpolation.retained 0 674023 ↔
      t ∈ rows435 := by decide +kernel

theorem pattern435 : Pattern rows435 := by
  constructor <;> decide +kernel

theorem price435 : ∀ j, ray NewRays.rec435 orient435 j (Slack.word 39) =
    if j = 8 then 1 else 0 := by decide +kernel

theorem longFits435 : ∀ j, Fits (original435 j) (ray NewRays.rec435 orient435 j) := by
  decide +kernel

theorem shortFits435 : ∀ j, Fits (reduced435 j)
    (fun s => ray NewRays.rec435 orient435 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound435 : Nine.Canonical (· < R 7) 302040547335 :=
  paired_compare NewRays.rec435 key435 orient435 rows435 8 original435 reduced435
    binding435 positions435 pattern435 price435 longFits435 rfl shortFits435 rfl

/- Twelve contacts, record 905. -/
def key905 : Place :=
  ⟨⟨![4,2,0,1,5,6,3], ![2,3,1,6,0,4,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,1,1]⟩

def orient905 : Place :=
  ⟨⟨![2,3,0,5,4,1,6], ![2,5,0,1,4,3,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,-1,-1,1,1]⟩

def rows905 : Finset (Fin 64) := {7,15,33,34,35,42,46,47,48,56,58,62}

def original905 : Fin 13 → Form 7 :=
  ![⟨1,[(1,![0,0,1,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,0,1,1])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,1,0,0,1,1])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩]

def reduced905 : Fin 13 → Form 6 :=
  ![⟨1,[(1,![0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![-1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,-1,0,1,0])]⟩]

theorem binding905 :
    Transport.mask key905.σ key905.d (Interpolation.retained 0 675411) =
      unpack 13194176235095 := by decide +kernel

theorem positions905 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient905 (Slack.word t) ∈ Interpolation.retained 0 675411 ↔
      t ∈ rows905 := by decide +kernel

theorem pattern905 : Pattern rows905 := by
  constructor <;> decide +kernel

theorem price905 : ∀ j, ray NewRays.rec905 orient905 j (Slack.word 39) =
    if j = 11 then 1 else 0 := by decide +kernel

theorem longFits905 : ∀ j, Fits (original905 j) (ray NewRays.rec905 orient905 j) := by
  decide +kernel

theorem shortFits905 : ∀ j, Fits (reduced905 j)
    (fun s => ray NewRays.rec905 orient905 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound905 : Nine.Canonical (· < R 7) 13194176235095 :=
  paired_compare NewRays.rec905 key905 orient905 rows905 11 original905 reduced905
    binding905 positions905 pattern905 price905 longFits905 rfl shortFits905 rfl

/- Twelve contacts, record 2125. -/
def key2125 : Place :=
  ⟨⟨![1,2,0,3,4,6,5], ![2,0,1,3,4,6,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,1,-1]⟩

def orient2125 : Place :=
  ⟨⟨![3,2,0,5,1,4,6], ![2,4,1,0,5,3,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,-1,1,-1,1]⟩

def rows2125 : Finset (Fin 64) := {7,15,33,35,47,48,49,51,56,58,59,62}

def original2125 : Fin 13 → Form 7 :=
  ![⟨1,[(1,![0,0,1,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,0,1])]⟩,
    ⟨1,[(1,![0,1,-1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,1,0,1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,1,0])]⟩,
    ⟨1,[(1,![0,0,0,1,0,-1,1])]⟩]

def reduced2125 : Fin 13 → Form 6 :=
  ![⟨1,[(1,![0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![-1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,1,-1,1,0,0])]⟩]

theorem binding2125 :
    Transport.mask key2125.σ key2125.d (Interpolation.retained 0 544595) =
      unpack 36029089078838247 := by decide +kernel

theorem positions2125 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient2125 (Slack.word t) ∈ Interpolation.retained 0 544595 ↔
      t ∈ rows2125 := by decide +kernel

theorem pattern2125 : Pattern rows2125 := by
  constructor <;> decide +kernel

theorem price2125 : ∀ j, ray NewRays.rec2125 orient2125 j (Slack.word 39) =
    if j = 3 then 1 else 0 := by decide +kernel

theorem longFits2125 : ∀ j, Fits (original2125 j) (ray NewRays.rec2125 orient2125 j) := by
  decide +kernel

theorem shortFits2125 : ∀ j, Fits (reduced2125 j)
    (fun s => ray NewRays.rec2125 orient2125 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound2125 : Nine.Canonical (· < R 7) 36029089078838247 :=
  paired_compare NewRays.rec2125 key2125 orient2125 rows2125 3 original2125 reduced2125
    binding2125 positions2125 pattern2125 price2125 longFits2125 rfl shortFits2125 rfl

end QubitSettings.Seven.Census.Deletion.Ten.Paired
