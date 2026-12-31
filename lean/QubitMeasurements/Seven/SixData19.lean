import QubitMeasurements.Seven.SixData13

/-! Integer certificates for (13,19) K16240368907. The two lists are
indexed by the same 13 checked rays, in the order of recipe0019. -/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Cone Interpolation

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def place19 : Place :=
  ⟨⟨![1,0,4,2,3,5,6], ![1,0,3,4,2,5,6], by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

def long19 : Fin 13 → Form 7 :=
  ![⟨1,[(1,![1,0,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,1,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1162529615940,[(13839638285,![12,7,0,0,-7,-7,7]),
      (145680403,![0,95,0,84,-35,-35,-49]),
      (13839638285,![0,0,12,7,-7,7,-7]),
      (73987,![0,0,0,1969,-385,-1715,791]),
      (1924890,![0,0,0,0,482,-245,-245]),
      (1326390,![0,0,0,0,0,307,-175]),
      (84390237360,![0,0,0,0,0,0,1])]⟩]

def short19 : Fin 13 → Form 6 :=
  ![⟨1,[(1,![1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,-1,0,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨2,[(2,![1,0,-1,0,0,1]),
      (1,![0,2,1,-1,1,-1]),
      (1,![0,0,1,-1,-1,1])]⟩]

theorem anchor19 : Anchors place19 (retained 0 542963) := by decide +kernel

theorem original19 : ∀ i, Fits (long19 i) (ray checked0019.family place19 i) := by
  decide +kernel

theorem merged19 : ∀ i, Fits (short19 i) (fun s => ray checked0019.family place19 i (split s)) := by
  decide +kernel

def packet19 : Packet := ⟨16240368907, 0, 542963, _, recipe0019, checked0019⟩

theorem key19 : packet19.triple ∈ keys13 := by decide +kernel

theorem case19 : Case 16240368907 :=
  bind packet19 place19 key19 (assemble checked0019.family place19 long19 short19
    anchor19 original19 merged19)

end QubitSettings.Seven.Census.Thirteen.SixContacts
