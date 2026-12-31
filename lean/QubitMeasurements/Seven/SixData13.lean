import QubitMeasurements.Seven.SixCase

/-! Integer certificates for (13,13) K16106430695. The two lists are
indexed by the same 12 checked rays, in the order of recipe0013. -/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Cone Interpolation

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def place13 : Place :=
  ⟨⟨![3,2,5,0,1,4,6], ![3,4,1,0,5,2,6], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,-1,1,-1]⟩

def long13 : Fin 12 → Form 7 :=
  ![⟨1,[(1,![0,1,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,0,0])]⟩]

def short13 : Fin 12 → Form 6 :=
  ![⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0])]⟩]

theorem anchor13 : Anchors place13 (retained 0 544339) := by decide +kernel

theorem original13 : ∀ i, Fits (long13 i) (ray checked0013.family place13 i) := by
  decide +kernel

theorem merged13 : ∀ i, Fits (short13 i) (fun s => ray checked0013.family place13 i (split s)) := by
  decide +kernel

def packet13 : Packet := ⟨16106430695, 0, 544339, _, recipe0013, checked0013⟩

theorem key13 : packet13.triple ∈ keys13 := by decide +kernel

theorem case13 : Case 16106430695 :=
  bind packet13 place13 key13 (assemble checked0013.family place13 long13 short13
    anchor13 original13 merged13)

end QubitSettings.Seven.Census.Thirteen.SixContacts
