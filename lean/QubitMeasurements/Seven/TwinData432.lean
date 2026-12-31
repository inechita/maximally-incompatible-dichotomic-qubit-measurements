import QubitMeasurements.Seven.TwinFrame

/-! The original and restricted corrections for (13,432). One original row has five nonzero entries. Collapsed rows contribute zero on the restricted cube. -/

namespace QubitSettings.Seven.Census.Thirteen.Twin

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def packet432 : Packet := ⟨246780231221331,0,542951,_,recipe0432,checked0432⟩

def place : SixContacts.Place :=
  ⟨⟨![1,0,2,3,6,5,4],![1,0,2,3,6,5,4],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,1,1,-1,1,1,1]⟩

def long : Fin 12 → Fin 7 → ℤ :=
  ![![1,0,-1,0,0,-1,0],
    ![1,0,-1,0,-1,0,0],
    ![1,1,-1,0,0,0,0],
    ![0,0,1,1,0,0,1],
    ![0,0,0,0,1,-1,1],
    ![0,1,0,-1,1,0,0],
    ![0,1,1,0,1,0,0],
    ![1,1,0,0,1,0,0],
    ![1,1,0,0,1,-1,1],
    ![0,1,1,0,0,1,0],
    ![1,1,0,0,0,1,0],
    ![1,1,0,0,0,0,1]]

def short : Fin 12 → Fin 6 → ℤ :=
  ![![1,0,0,1,0,-1],
    ![1,0,0,0,1,-1],
    ![0,0,0,0,0,0],
    ![0,1,-1,0,0,1],
    ![0,0,-1,1,-1,0],
    ![-1,-1,0,0,-1,0],
    ![-1,0,0,0,-1,1],
    ![0,0,0,0,0,0],
    ![0,0,-1,1,-1,0],
    ![-1,0,0,-1,0,1],
    ![0,0,0,0,0,0],
    ![0,0,0,0,0,0]]

def fullRay := SixContacts.ray checked0432.family place
def shortRay (a : Fin 12) (s : Fin 6 → ℤˣ) := fullRay a (splitSigns s)

def other : List (Fin 64) := [33,35,40,41,43,44,46,47,48,49,56]
def localMask : Finset (Fin 64) := (7 :: 15 :: other).toFinset

theorem key432 : packet432.triple ∈ keys13 := by decide +kernel

theorem exact_table : ∀ t : Fin 64,
    SixContacts.index place (Slack.word t) ∈ retained 0 542951 ↔ t ∈ localMask := by
  decide +kernel

theorem other_fixed : ∀ t ∈ other, Slack.word t 1 = -Slack.word t 0 := by decide +kernel

theorem unique_ray : ∀ a, fullRay a (Slack.word 39) = if a = 5 then 1 else 0 := by
  decide +kernel

theorem full_fits : FitsTable long fullRay := by decide +kernel
theorem short_fits : FitsTable short shortRay := by decide +kernel

end

end QubitSettings.Seven.Census.Thirteen.Twin
