import QubitMeasurements.Seven.ThirdPoleTest
import QubitMeasurements.Seven.ThirteenNext0152

/-! A3, (13,157) K489743847699. Use the retained order itself for all twelve rays and the two pair perturbations. -/

namespace QubitSettings.Seven.Census.Thirteen.CrossPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open Interpolation
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def keyPlace : Place :=
  ⟨⟨![5,0,1,3,2,4,6], ![1,2,4,3,5,0,6], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![-1,1,1,-1,-1,1,-1]⟩

def place157 : Place := ⟨Equiv.refl _, fun _ => 1⟩

def local157 : Finset (Fin 64) := {1,31,32,33,35,48,50,51,55,56,58,62,63}

theorem native157 : local157 = retained 2 792093 := by decide +kernel

theorem binding157 :
    Transport.mask keyPlace.σ keyPlace.d (retained 2 792093) = unpack 489743847699 := by
  decide +kernel

theorem anchor157 : Transport.mask place157.σ place157.d local157 = retained 2 792093 := by
  decide +kernel

structure Input (x : Fin 7 → V3) : Prop where
  cap : maxSignedSum x ≤ 1
  pattern : Transport.Exact x local157

def bring (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3) :=
  Transport.switch place157.σ place157.d
    (Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x))

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem identify157 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 489743847699))) :
    normSum (bring σ d x) = normSum x ∧ Input (bring σ d x) := by
  unfold bring
  refine ⟨?_,?_,?_⟩
  · rw [(Transport.switch_related place157.σ place157.d _).length,
      (Transport.switch_related keyPlace.σ keyPlace.d _).length,
      (Transport.switch_related σ d _).length]
  · rwa [(Transport.switch_related place157.σ place157.d _).cap,
      (Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  · rwa [Transport.exact_switch_iff,anchor157,Transport.exact_switch_iff,binding157,
      Transport.exact_switch_iff]

def rays := SixContacts.ray checked0157.family place157

structure Expansion (x : Fin 7 → V3) (w : Fin 12 → ℝ) : Prop extends Input x where
  pos : ∀ a, 0 ≤ w a
  slack : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
    8 * ∑ a, w a * (rays a s : ℝ)

theorem expand157
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 489743847699))) :
    ∃ w, Expansion (bring σ d x) w := by
  let y := Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 2 792093) := by
    unfold y
    rwa [Transport.exact_switch_iff,binding157,Transport.exact_switch_iff]
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0157.family place157 hy
    (fun t h => (ht t).mpr h)
  refine ⟨fun a => c a / 8, (identify157 σ d hc he).2,fun a =>
    div_nonneg (hp a) (by norm_num),?_⟩
  intro s
  change 1 - ‖∑ i, s i • Transport.switch place157.σ place157.d y i‖^2 = _
  rw [hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold rays
  ring

theorem Input.hit (h : Input x) {q : Fin 64} (hq : q ∈ local157) :
    ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((h.pattern q).mpr hq)).symm

theorem Input.miss (h : Input x) {q : Fin 64} (hq : q ∉ local157) :
    ‖row x q‖^2 < 1 := by
  have hm := pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp h.cap (Slack.word q)) 2
  rw [one_pow] at hm
  exact lt_of_le_of_ne hm fun he => hq ((h.pattern q).mp (sub_eq_zero.mpr he.symm))

theorem pattern_separation (h : Input x) : ¬ ThirdPole.Input x := by
  intro he
  exact (h.miss (q := 0) (by decide +kernel)).ne (he.hit (by decide +kernel))

end

end QubitSettings.Seven.Census.Thirteen.CrossPair
