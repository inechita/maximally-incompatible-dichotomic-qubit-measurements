import QubitMeasurements.Seven.SharedAxisExclude
import QubitMeasurements.Seven.ThirteenNext0100

/-! A3, (13,108) K214816396311. Row 2 is tight and row 40 is strict. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open Interpolation
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def keyPlace : Place :=
  ⟨⟨![1,6,2,5,3,0,4], ![5,0,2,4,6,3,1], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![-1,1,1,1,1,1,1]⟩

def place108 : Place :=
  ⟨⟨![4,5,3,6,0,2,1], ![4,6,5,2,0,1,3], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,-1,1,-1,1,-1,-1]⟩

def local108 : Finset (Fin 64) := {0,2,24,34,35,39,42,44,46,47,60,61,63}

theorem binding108 :
    Transport.mask keyPlace.σ keyPlace.d (retained 1 891909) = unpack 214816396311 := by
  decide +kernel

theorem anchor108 : Transport.mask place108.σ place108.d local108 = retained 1 891909 := by
  decide +kernel

structure Input (x : Fin 7 → V3) : Prop where
  cap : maxSignedSum x ≤ 1
  pattern : Transport.Exact x local108

def bring (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3) :=
  Transport.switch place108.σ place108.d
    (Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x))

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem identify108 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 214816396311))) :
    normSum (bring σ d x) = normSum x ∧ Input (bring σ d x) := by
  unfold bring
  refine ⟨?_,?_,?_⟩
  · rw [(Transport.switch_related place108.σ place108.d _).length,
      (Transport.switch_related keyPlace.σ keyPlace.d _).length,
      (Transport.switch_related σ d _).length]
  · rwa [(Transport.switch_related place108.σ place108.d _).cap,
      (Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  · rwa [Transport.exact_switch_iff,anchor108,Transport.exact_switch_iff,binding108,
      Transport.exact_switch_iff]



def rays := SixContacts.ray checked0108.family place108

structure Expansion (x : Fin 7 → V3) (w : Fin 11 → ℝ) : Prop extends Input x where
  pos : ∀ a, 0 ≤ w a
  slack : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
    8 * ∑ a, w a * (rays a s : ℝ)

theorem expand108
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 214816396311))) :
    ∃ w, Expansion (bring σ d x) w := by
  let y := Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 1 891909) := by
    unfold y
    rwa [Transport.exact_switch_iff,binding108,Transport.exact_switch_iff]
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0108.family place108 hy
    (fun t h => (ht t).mpr h)
  refine ⟨fun a => c a / 8, (identify108 σ d hc he).2,fun a =>
    div_nonneg (hp a) (by norm_num),?_⟩
  intro s
  change 1 - ‖∑ i, s i • Transport.switch place108.σ place108.d y i‖^2 = _
  rw [hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold rays
  ring


theorem Input.hit (h : Input x) {q : Fin 64} (hq : q ∈ local108) :
    ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((h.pattern q).mpr hq)).symm

theorem Input.miss (h : Input x) {q : Fin 64} (hq : q ∉ local108) :
    ‖row x q‖^2 < 1 := by
  have hm := pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp h.cap (Slack.word q)) 2
  rw [one_pow] at hm
  exact lt_of_le_of_ne hm fun he => hq ((h.pattern q).mp (sub_eq_zero.mpr he.symm))

theorem pattern_separation (h : Input x) : ¬ SharedAxis.Input x := by
  intro he
  exact (he.miss (q := 2) (by decide +kernel)).ne (h.hit (by decide +kernel))

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
