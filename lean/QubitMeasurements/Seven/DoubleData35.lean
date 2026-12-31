import QubitMeasurements.Seven.DoubleMark

/-! Doubled contacts and the frame certificate for (13,35), K27413992263. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

open Interpolation

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def place35 : Place :=
  ⟨⟨![0,1,5,2,6,3,4], ![0,1,3,5,6,2,4], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,1,-1,1,1]⟩

def forms35 : Fin 12 → Form 7 :=
  ![⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,0,1,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,1,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨915234124606481547610778700,[(225983734470736184595254,![81,50,-50,0,0,50,-50]),
      (12101517321984373171,![0,9337,-3100,-8100,8100,3100,-3100]),
      (4795646264922366,![0,0,408797,-155000,-311850,347500,119350]),
      (3359785801283766,![0,0,0,413147,-254350,-254350,504350]),
      (49806602963766,![0,0,0,0,315647,-97500,-119350]),
      (90649553280489126,![0,0,0,0,0,7037,-3850]),
      (13720057951504581278593299,![0,0,0,0,0,0,1])]⟩]

theorem anchor35 : Marked place35 (retained 0 549483) := by decide +kernel

theorem literal35 : (fun i => index place35 (words i)) = ![3,15,35,47,60,48,33,62,49,63] := by
  decide +kernel

theorem frame35 : ∀ i, SixContacts.Fits (forms35 i) (ray checked0035.family place35 i) := by
  decide +kernel

def packet35 : Packet := ⟨27413992263, 0, 549483, _, recipe0035, checked0035⟩

theorem key35 : packet35.triple ∈ keys13 := by decide +kernel

theorem case35 : Admits 27413992263 :=
  apply_packet packet35 place35 key35
    (on_retained checked0035.family place35 forms35 anchor35 frame35)

end QubitSettings.Seven.Census.Thirteen.Doubled
