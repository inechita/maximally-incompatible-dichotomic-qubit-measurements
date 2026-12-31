import QubitMeasurements.Seven.TenSideBridge
import QubitMeasurements.Seven.TenNewRays

/-! The stated third flip is absent. Both exact frame checks use the specified column choice. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.OneSide

open Thirteen.SixContacts (Place Form ray)
open Capped (attach)
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def key2080 : Place :=
  ⟨⟨![2,1,0,3,6,5,4], ![2,1,0,3,6,5,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,-1,-1]⟩

def orient2080 : Place :=
  ⟨⟨![3,2,1,5,0,4,6], ![4,2,1,0,5,3,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,-1,-1,1]⟩

def rows2080 : Finset (Fin 64) := {7,15,34,47,48,50,51,56,57,59,61,63}

def choices2080 : Fin 15 → Bool := ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]

def original2080 : Fin 15 → Form 7 × Bool :=
  ![(⟨1,[(7,![0,0,1,-1,1,0,0])]⟩,true),(⟨1,[(7,![0,0,1,0,1,0,-1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[(7,![0,1,0,0,1,0,-1])]⟩,true),(⟨1,[(7,![0,1,-1,0,0,-1,0])]⟩,true),(⟨1,[(7,![1,1,0,0,1,0,0])]⟩,true),(⟨1,[(7,![1,1,-1,0,0,0,0])]⟩,true),(⟨1,[(7,![1,0,0,0,-1,0,1])]⟩,true),(⟨1,[(7,![1,1,0,0,0,0,1])]⟩,true),(⟨1,[(7,![1,1,-1,0,-1,0,1])]⟩,true),(⟨1,[(7,![1,0,1,0,0,1,0])]⟩,true),(⟨1,[(7,![1,1,0,0,0,1,0])]⟩,true),(⟨1,[(7,![0,0,0,1,0,1,-1])]⟩,true),(⟨1,[(7,![0,1,-1,-1,0,-1,1])]⟩,false),(⟨620873604394889819337958440,[(1068629267461084026399240,![83,49,49,0,49,49,0]), (238108125548369881105,![0,4488,-2401,-4067,1666,-2401,4067]), (114091099927345415,![0,0,173221,-117649,138278,20629,-102263]), (142168213355784,![0,0,0,3601655,-1712207,4487763,-3476942]), (69943297664325624,![0,0,0,0,148231,-81634,-81634]), (5415962090686840,![0,0,0,0,0,91587,-56644]), (28052711315091152045537720,![0,0,0,0,0,0,1])]⟩,false)]

def reduced2080 : Fin 15 → Form 6 × Bool :=
  ![(⟨1,[(1,![0,1,0,0,1,-1])]⟩,true),(⟨1,[(1,![0,0,1,0,-1,1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![1,0,-1,0,1,0])]⟩,true),(⟨1,[(1,![1,0,0,-1,0,1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![1,0,-1,0,1,0])]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![0,0,1,0,-1,1])]⟩,true),(⟨1,[(1,![1,0,0,-1,0,1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![0,1,1,-1,0,0])]⟩,true),(⟨1,[(1,![1,1,1,-1,0,1])]⟩,false),(⟨1,[(1,![1,1,1,-1,0,1]), (1,![0,1,0,0,1,-1])]⟩,false)]

def column2080 (i : Fin 15) := ray NewRays.rec2080 orient2080 i (Slack.word 39)

theorem binding2080 :
    Transport.mask key2080.σ key2080.d (Interpolation.retained 0 544467) =
      unpack 36028805621482983 := by decide +kernel

theorem positions2080 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient2080 (Slack.word t) ∈ Interpolation.retained 0 544467 ↔
      t ∈ rows2080 := by decide +kernel

theorem pattern2080 : Pattern rows2080 := by
  constructor <;> decide +kernel

theorem untight2080 : (35 : Fin 64) ∉ rows2080 := by decide +kernel

theorem price2080 : ∀ j, column2080 j = 0 ∨ column2080 j = 1 := by decide +kernel

theorem longFits2080 : ∀ j, Paired.Fits
    (attach 7 0 (fullMark (choices2080 j)) (column2080 j) (original2080 j))
    (ray NewRays.rec2080 orient2080 j) := by decide +kernel

theorem shortFits2080 : ∀ j, Paired.Fits
    (attach 1 0 (shortMark (choices2080 j)) (column2080 j) (reduced2080 j))
    (fun s => ray NewRays.rec2080 orient2080 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound2080 : Nine.Canonical (· < R 7) 36028805621482983 :=
  sided_compare NewRays.rec2080 key2080 orient2080 rows2080 choices2080 original2080 reduced2080
    binding2080 positions2080 pattern2080 price2080 longFits2080 shortFits2080

end QubitSettings.Seven.Census.Deletion.Ten.OneSide
