import QubitMeasurements.Seven.RectangleFourAxis

/-! A3, (13,66) K85933830679. The working order is −C, D, −E, F, A, B, G. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open Interpolation
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def keyPlace : Place :=
  ⟨⟨![2,6,3,4,1,0,5], ![5,4,0,2,3,6,1], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![-1,1,1,1,1,1,1]⟩

def place66 : Place :=
  ⟨⟨![4,5,3,6,0,2,1], ![4,6,5,2,0,1,3], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,-1,1,-1,1,-1,-1]⟩

def local66 : Finset (Fin 64) := {0,24,34,35,39,40,42,44,46,47,60,61,63}

theorem binding66 :
    Transport.mask keyPlace.σ keyPlace.d (retained 1 890117) = unpack 85933830679 := by
  decide +kernel

theorem anchor66 : Transport.mask place66.σ place66.d local66 = retained 1 890117 := by
  decide +kernel

structure Input (x : Fin 7 → V3) : Prop where
  cap : maxSignedSum x ≤ 1
  pattern : Transport.Exact x local66

def bring (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3) :=
  Transport.switch place66.σ place66.d
    (Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x))

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem identify66 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 85933830679))) :
    normSum (bring σ d x) = normSum x ∧ Input (bring σ d x) := by
  unfold bring
  refine ⟨?_,?_,?_⟩
  · rw [(Transport.switch_related place66.σ place66.d _).length,
      (Transport.switch_related keyPlace.σ keyPlace.d _).length,
      (Transport.switch_related σ d _).length]
  · rwa [(Transport.switch_related place66.σ place66.d _).cap,
      (Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  · rwa [Transport.exact_switch_iff,anchor66,Transport.exact_switch_iff,binding66,
      Transport.exact_switch_iff]

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
