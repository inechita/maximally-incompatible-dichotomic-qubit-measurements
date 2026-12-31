import QubitMeasurements.Seven.DoubleData35

/-! Doubled contacts and the frame certificate for (13,280), K5239879106983. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

open Interpolation

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def place280 : Place :=
  ⟨⟨![3,4,0,1,2,5,6], ![2,3,4,0,1,5,6], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,-1,-1,1,1]⟩

def forms280 : Fin 10 → Form 7 :=
  ![⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1,0])]⟩]

theorem anchor280 : Marked place280 (retained 0 607819) := by decide +kernel

theorem literal280 : (fun i => index place280 (words i)) = ![56,59,60,63,48,51,3,15,35,31] := by
  decide +kernel

theorem frame280 : ∀ i, SixContacts.Fits (forms280 i) (ray checked0280.family place280 i) := by
  decide +kernel

def packet280 : Packet := ⟨5239879106983, 0, 607819, _, recipe0280, checked0280⟩

theorem key280 : packet280.triple ∈ keys13 := by decide +kernel

theorem case280 : Admits 5239879106983 :=
  apply_packet packet280 place280 key280
    (on_retained checked0280.family place280 forms280 anchor280 frame280)

end QubitSettings.Seven.Census.Thirteen.Doubled
