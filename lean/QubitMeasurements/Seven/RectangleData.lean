import QubitMeasurements.Seven.OppositeExclusion

/-! Chamber 1, deletion 606453. The exceptional pair comes first in the order A, B, D₁, D₂, C₀, C₁, C₂. Rows reducing to a single coordinate have zero mixed differences on the restricted cube. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Interpolation
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

def packet59 : Packet := ⟨77544310611,1,606453,_,recipe0059,checked0059⟩

def place59 : Place :=
  ⟨⟨![0,1,4,5,6,2,3],![0,1,5,6,2,3,4],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,1,1,1,-1,1,1]⟩

def local59 : Finset (Fin 64) := {0,24,34,38,39,40,42,43,47,56,57,59,63}

def full59 : Fin 10 → Fin 7 → ℤ :=
  ![![0,1,0,-1,0,-1,0],
    ![0,1,0,0,1,-1,0],
    ![1,1,0,0,0,-1,0],
    ![0,0,1,0,0,1,-1],
    ![1,1,0,0,0,0,-1],
    ![1,0,-1,1,0,0,0],
    ![0,0,0,1,1,0,-1],
    ![0,1,1,-1,0,0,0],
    ![1,0,0,0,-1,1,0],
    ![1,1,0,0,-1,0,0]]

def merged59 : Fin 10 → Fin 6 → ℤ :=
  ![![-1,0,-1,0,-1,0],
    ![-1,0,0,1,-1,0],
    ![0,0,0,0,0,0],
    ![0,1,0,0,1,-1],
    ![0,0,0,0,0,0],
    ![1,-1,1,0,0,0],
    ![0,0,1,1,0,-1],
    ![-1,1,-1,0,0,0],
    ![1,0,0,-1,1,0],
    ![0,0,0,0,0,0]]

def rows59 := SixContacts.ray checked0059.family place59

theorem key59 : packet59.triple ∈ keys13 := by decide +kernel

theorem anchor59 : ∀ t : Fin 64,
    index place59 (Slack.word t) ∈ retained 1 606453 ↔ t ∈ local59 := by decide +kernel

theorem full_fits59 : Twin.FitsTable full59 rows59 := by decide +kernel

theorem merged_fits59 :
    Twin.FitsTable merged59 (fun i s => rows59 i (SixContacts.split s)) := by
  decide +kernel

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
