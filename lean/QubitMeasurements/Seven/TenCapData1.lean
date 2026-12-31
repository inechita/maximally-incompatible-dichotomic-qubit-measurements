import QubitMeasurements.Seven.TenCapBridge
import QubitMeasurements.Seven.TenNewRays

/-! Full and merged frame payments on the same two marked columns. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Capped

open Thirteen.SixContacts (Place Form ray)
open Thirteen.Twin (long short)
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def key75 : Place :=
  ⟨⟨![1,0,2,3,6,4,5], ![1,0,2,3,5,6,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,1,1]⟩

def orient75 : Place :=
  ⟨⟨![0,1,3,4,2,5,6], ![0,1,4,2,3,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,-1,1,1]⟩

def rows75 : Finset (Fin 64) := {7,15,33,35,47,48,49,51,56,58,59,63}

def original75 : Fin 15 → Form 7 × Bool :=
  ![(⟨1,[(3,![1,1,0,0,0,1,0])]⟩,true),(⟨1,[(3,![1,1,0,0,0,0,1])]⟩,true),(⟨1,[(3,![1,1,-1,0,0,0,0])]⟩,true),(⟨1,[(3,![1,1,0,0,1,0,0])]⟩,true),(⟨1,[]⟩,true),(⟨1,[(3,![1,0,0,0,-1,1,0])]⟩,true),(⟨1,[(3,![0,1,0,0,1,-1,0])]⟩,true),(⟨1,[(3,![1,0,0,0,-1,0,1])]⟩,true),(⟨1,[(3,![0,1,0,0,1,0,-1])]⟩,true),(⟨1,[(3,![1,0,1,0,0,0,1])]⟩,true),(⟨1,[(3,![0,1,-1,0,0,0,-1])]⟩,true),(⟨1,[(3,![0,0,1,-1,1,0,0])]⟩,true),(⟨1,[(3,![0,0,0,1,0,-1,1])]⟩,true),(⟨1,[(3,![0,1,0,-1,1,1,-1])]⟩,false),(⟨53106171338220,[(1896648976365,![12,7,-7,0,-7,7,0]), (19964726067,![0,95,-35,0,49,35,-84]), (9214488954,![0,0,130,-133,84,98,-49]), (278339094,![0,0,0,629,-322,-224,567]), (1364922,![0,0,0,0,5302,-5145,1603]), (181774710,![0,0,0,0,0,307,-175]), (11565234149040,![0,0,0,0,0,0,1])]⟩,true)]

def reduced75 : Fin 15 → Form 6 × Bool :=
  ![(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![1,0,0,-1,1,0])]⟩,true),(⟨1,[(1,![1,0,0,-1,1,0])]⟩,true),(⟨1,[(1,![1,0,-1,0,1,0])]⟩,true),(⟨1,[(1,![1,0,-1,0,1,0])]⟩,true),(⟨1,[(1,![1,0,-1,0,0,1])]⟩,true),(⟨1,[(1,![1,0,-1,0,0,1])]⟩,true),(⟨1,[(1,![0,1,0,0,1,-1])]⟩,true),(⟨1,[(1,![0,1,-1,1,0,0])]⟩,true),(⟨1,[(1,![1,1,-1,1,1,0])]⟩,false),(⟨2,[(2,![1,0,-1,0,1,0]), (1,![0,2,-1,1,1,-1]), (1,![0,0,1,-1,1,-1])]⟩,true)]

def column75 (i : Fin 15) := ray NewRays.rec75 orient75 i (Slack.word 39)

theorem binding75 :
    Transport.mask key75.σ key75.d (Interpolation.retained 0 543219) =
      unpack 15040791783 := by decide +kernel

theorem positions75 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient75 (Slack.word t) ∈ Interpolation.retained 0 543219 ↔
      t ∈ rows75 := by decide +kernel

theorem pattern75 : Paired.Pattern rows75 := by
  constructor <;> decide +kernel

theorem price75 : ∀ j, column75 j = 0 ∨ column75 j = 1 := by decide +kernel

theorem longFits75 : ∀ j, Paired.Fits (attach 3 0 (long 5) (column75 j) (original75 j))
    (ray NewRays.rec75 orient75 j) := by decide +kernel

theorem shortFits75 : ∀ j, Paired.Fits (attach 1 0 (short 5) (column75 j) (reduced75 j))
    (fun s => ray NewRays.rec75 orient75 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound75 : Nine.Canonical (· < R 7) 15040791783 :=
  capped_compare NewRays.rec75 key75 orient75 rows75 original75 reduced75
    binding75 positions75 pattern75 price75 longFits75 shortFits75

def key3077 : Place :=
  ⟨⟨![6,4,1,3,2,0,5], ![5,2,4,3,1,6,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,1,1,1]⟩

def orient3077 : Place :=
  ⟨⟨![3,4,2,0,1,5,6], ![3,4,2,0,1,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,-1,1,1]⟩

def rows3077 : Finset (Fin 64) := {7,15,33,35,40,44,45,47,48,49,51,56}

def original3077 : Fin 13 → Form 7 × Bool :=
  ![(⟨1,[]⟩,true),(⟨1,[(3,![0,0,0,1,-1,1,0])]⟩,true),(⟨1,[(3,![0,0,0,1,-1,0,1])]⟩,true),(⟨1,[(3,![0,0,1,1,0,0,1])]⟩,true),(⟨1,[(3,![0,1,1,0,1,0,0])]⟩,true),(⟨1,[(3,![1,0,-1,0,-1,0,0])]⟩,true),(⟨1,[(3,![1,1,0,0,1,0,0])]⟩,true),(⟨1,[(3,![1,1,-1,0,0,0,0])]⟩,true),(⟨1,[(3,![1,1,0,0,0,0,1])]⟩,true),(⟨1,[(3,![1,1,0,0,0,1,0])]⟩,true),(⟨1,[(3,![1,0,0,0,0,-1,1])]⟩,true),(⟨1,[(3,![0,1,0,0,0,1,-1])]⟩,true),(⟨1,[(3,![0,1,0,-1,1,1,-1])]⟩,false)]

def reduced3077 : Fin 13 → Form 6 × Bool :=
  ![(⟨1,[]⟩,true),(⟨1,[(1,![0,1,0,-1,1,0])]⟩,true),(⟨1,[(1,![0,1,-1,0,1,0])]⟩,true),(⟨1,[(1,![0,1,-1,0,0,1])]⟩,true),(⟨1,[(1,![1,0,0,0,1,-1])]⟩,true),(⟨1,[(1,![1,0,0,0,1,-1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![1,0,-1,1,0,0])]⟩,true),(⟨1,[(1,![1,0,-1,1,0,0])]⟩,true),(⟨1,[(1,![1,1,-1,1,1,0])]⟩,false)]

def column3077 (i : Fin 13) := ray NewRays.rec3077 orient3077 i (Slack.word 39)

theorem binding3077 :
    Transport.mask key3077.σ key3077.d (Interpolation.retained 0 738887) =
      unpack 2305843722731913991 := by decide +kernel

theorem positions3077 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient3077 (Slack.word t) ∈ Interpolation.retained 0 738887 ↔
      t ∈ rows3077 := by decide +kernel

theorem pattern3077 : Paired.Pattern rows3077 := by
  constructor <;> decide +kernel

theorem price3077 : ∀ j, column3077 j = 0 ∨ column3077 j = 1 := by decide +kernel

theorem longFits3077 : ∀ j, Paired.Fits (attach 3 0 (long 5) (column3077 j) (original3077 j))
    (ray NewRays.rec3077 orient3077 j) := by decide +kernel

theorem shortFits3077 : ∀ j, Paired.Fits (attach 1 0 (short 5) (column3077 j) (reduced3077 j))
    (fun s => ray NewRays.rec3077 orient3077 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound3077 : Nine.Canonical (· < R 7) 2305843722731913991 :=
  capped_compare NewRays.rec3077 key3077 orient3077 rows3077 original3077 reduced3077
    binding3077 positions3077 pattern3077 price3077 longFits3077 shortFits3077

end QubitSettings.Seven.Census.Deletion.Ten.Capped
