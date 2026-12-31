import QubitMeasurements.Seven.SixData19

/-! Integer certificates for (13,601) K2674055228534835. The two lists are
indexed by the same 11 checked rays, in the order of recipe0601. -/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Cone Interpolation

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def place601 : Place :=
  ⟨⟨![4,3,0,1,2,5,6], ![2,3,4,1,0,5,6], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,1,-1,-1]⟩

def long601 : Fin 11 → Form 7 :=
  ![⟨1,[(1,![1,0,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1,0])]⟩]

def short601 : Fin 11 → Form 6 :=
  ![⟨1,[(1,![1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,0,-1,1,0,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0])]⟩]

theorem anchor601 : Anchors place601 (retained 0 738883) := by decide +kernel

theorem original601 : ∀ i, Fits (long601 i) (ray checked0601.family place601 i) := by
  decide +kernel

theorem merged601 : ∀ i, Fits (short601 i) (fun s => ray checked0601.family place601 i (split s)) := by
  decide +kernel

def packet601 : Packet := ⟨2674055228534835, 0, 738883, _, recipe0601, checked0601⟩

theorem key601 : packet601.triple ∈ keys13 := by decide +kernel

theorem case601 : Case 2674055228534835 :=
  bind packet601 place601 key601 (assemble checked0601.family place601 long601 short601
    anchor601 original601 merged601)

end QubitSettings.Seven.Census.Thirteen.SixContacts
