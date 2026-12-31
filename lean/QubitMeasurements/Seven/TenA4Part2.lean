import QubitMeasurements.Seven.TenA4Bridge
import QubitMeasurements.Seven.TenNewRays

/-! Native placements, omitted-row prices, and integer frame payments. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Paired

open Thirteen.SixContacts (Place Form ray)

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/- Twelve contacts, record 262. -/
def key262 : Place :=
  ⟨⟨![2,0,1,4,6,5,3], ![1,2,0,6,3,5,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,-1,-1]⟩

def orient262 : Place :=
  ⟨⟨![0,1,2,4,3,5,6], ![0,1,2,4,3,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,-1,-1,1,1]⟩

def rows262 : Finset (Fin 64) := {7,15,35,47,48,50,51,56,57,59,61,63}

def original262 : Fin 14 → Form 7 :=
  ![⟨1,[(1,![1,1,0,0,0,1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,1,0,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨1,[(1,![0,1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,1])]⟩,
    ⟨1,[(1,![0,1,-1,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,0,1,-1])]⟩,
    ⟨53476362333240,[(636623361110,![12,7,7,0,7,7,0]), (6701298538,![0,95,-49,0,35,35,-84]), (145680403,![0,0,552,-665,420,-245,322]), (7028765,![0,0,0,1969,-924,2149,-1610]), (88544940,![0,0,0,0,482,-245,-245]), (61013940,![0,0,0,0,0,307,-175]), (3881950918560,![0,0,0,0,0,0,1])]⟩]

def reduced262 : Fin 14 → Form 6 :=
  ![⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![-1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨2,[(2,![1,0,-1,0,0,1]), (1,![0,2,1,-1,1,-1]), (1,![0,0,1,-1,-1,1])]⟩]

theorem binding262 :
    Transport.mask key262.σ key262.d (Interpolation.retained 0 543475) =
      unpack 77510741591 := by decide +kernel

theorem positions262 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient262 (Slack.word t) ∈ Interpolation.retained 0 543475 ↔
      t ∈ rows262 := by decide +kernel

theorem pattern262 : Pattern rows262 := by
  constructor <;> decide +kernel

theorem price262 : ∀ j, ray NewRays.rec262 orient262 j (Slack.word 39) =
    if j = 10 then 1 else 0 := by decide +kernel

theorem longFits262 : ∀ j, Fits (original262 j) (ray NewRays.rec262 orient262 j) := by
  decide +kernel

theorem shortFits262 : ∀ j, Fits (reduced262 j)
    (fun s => ray NewRays.rec262 orient262 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound262 : Nine.Canonical (· < R 7) 77510741591 :=
  paired_compare NewRays.rec262 key262 orient262 rows262 10 original262 reduced262
    binding262 positions262 pattern262 price262 longFits262 rfl shortFits262 rfl

/- Twelve contacts, record 2381. -/
def key2381 : Place :=
  ⟨⟨![0,2,1,3,4,5,6], ![0,2,1,3,4,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,-1,-1]⟩

def orient2381 : Place :=
  ⟨⟨![3,2,0,5,1,4,6], ![2,4,1,0,5,3,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,-1,1,-1,1]⟩

def rows2381 : Finset (Fin 64) := {7,15,35,46,47,48,49,51,56,58,59,62}

def original2381 : Fin 14 → Form 7 :=
  ![⟨1,[(1,![0,0,1,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,0,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,1,0,1,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,1,0])]⟩,
    ⟨1,[(1,![0,0,0,1,0,-1,1])]⟩,
    ⟨53476362333240,[(636623361110,![12,7,7,0,7,0,7]), (6701298538,![0,95,-49,0,35,-84,35]), (145680403,![0,0,552,-665,420,322,-245]), (7028765,![0,0,0,1969,-924,-1610,2149]), (88544940,![0,0,0,0,482,-245,-245]), (61013940,![0,0,0,0,0,307,-175]), (3881950918560,![0,0,0,0,0,0,1])]⟩]

def reduced2381 : Fin 14 → Form 6 :=
  ![⟨1,[(1,![0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,1,-1])]⟩,
    ⟨1,[(1,![-1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,1,-1,1,0,0])]⟩,
    ⟨2,[(2,![1,0,0,-1,0,1]), (1,![0,2,-1,1,1,-1]), (1,![0,0,1,-1,1,-1])]⟩]

theorem binding2381 :
    Transport.mask key2381.σ key2381.d (Interpolation.retained 0 544539) =
      unpack 72070788178511293 := by decide +kernel

theorem positions2381 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient2381 (Slack.word t) ∈ Interpolation.retained 0 544539 ↔
      t ∈ rows2381 := by decide +kernel

theorem pattern2381 : Pattern rows2381 := by
  constructor <;> decide +kernel

theorem price2381 : ∀ j, ray NewRays.rec2381 orient2381 j (Slack.word 39) =
    if j = 2 then 1 else 0 := by decide +kernel

theorem longFits2381 : ∀ j, Fits (original2381 j) (ray NewRays.rec2381 orient2381 j) := by
  decide +kernel

theorem shortFits2381 : ∀ j, Fits (reduced2381 j)
    (fun s => ray NewRays.rec2381 orient2381 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound2381 : Nine.Canonical (· < R 7) 72070788178511293 :=
  paired_compare NewRays.rec2381 key2381 orient2381 rows2381 2 original2381 reduced2381
    binding2381 positions2381 pattern2381 price2381 longFits2381 rfl shortFits2381 rfl

end QubitSettings.Seven.Census.Deletion.Ten.Paired
