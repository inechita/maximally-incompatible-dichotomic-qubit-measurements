import QubitMeasurements.Seven.OffsetPairTest
import QubitMeasurements.Seven.ThirteenNext1219

/-! A3, (13,1226) K5765105601801686281. Use the retained order itself for all nine rays. -/

namespace QubitSettings.Seven.Census.Thirteen.BridgePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open Interpolation
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def keyPlace : Place :=
  ⟨⟨![0,6,5,3,1,4,2], ![0,4,6,3,5,2,1], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,-1,-1,-1,-1,-1,-1]⟩

def place1226 : Place := ⟨Equiv.refl _, fun _ => 1⟩

def local1226 : Finset (Fin 64) := {1,7,15,32,33,35,39,48,51,55,58,62,63}

theorem native1226 : local1226 = retained 1 889893 := by decide +kernel

theorem binding1226 :
    Transport.mask keyPlace.σ keyPlace.d (retained 1 889893) = unpack 5765105601801686281 := by
  decide +kernel

theorem anchor1226 : Transport.mask place1226.σ place1226.d local1226 = retained 1 889893 := by
  decide +kernel

structure Input (x : Fin 7 → V3) : Prop where
  cap : maxSignedSum x ≤ 1
  pattern : Transport.Exact x local1226

def bring (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3) :=
  Transport.switch place1226.σ place1226.d
    (Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x))

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem identify1226 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5765105601801686281))) :
    normSum (bring σ d x) = normSum x ∧ Input (bring σ d x) := by
  unfold bring
  refine ⟨?_,?_,?_⟩
  · rw [(Transport.switch_related place1226.σ place1226.d _).length,
      (Transport.switch_related keyPlace.σ keyPlace.d _).length,
      (Transport.switch_related σ d _).length]
  · rwa [(Transport.switch_related place1226.σ place1226.d _).cap,
      (Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  · rwa [Transport.exact_switch_iff,anchor1226,Transport.exact_switch_iff,binding1226,
      Transport.exact_switch_iff]

def rays := SixContacts.ray checked1226.family place1226

structure Expansion (x : Fin 7 → V3) (w : Fin 9 → ℝ) : Prop extends Input x where
  pos : ∀ a, 0 ≤ w a
  slack : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
    8 * ∑ a, w a * (rays a s : ℝ)

theorem expand1226
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5765105601801686281))) :
    ∃ w, Expansion (bring σ d x) w := by
  let y := Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 1 889893) := by
    unfold y
    rwa [Transport.exact_switch_iff,binding1226,Transport.exact_switch_iff]
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked1226.family place1226 hy
    (fun t h => (ht t).mpr h)
  refine ⟨fun a => c a / 8, (identify1226 σ d hc he).2,fun a =>
    div_nonneg (hp a) (by norm_num),?_⟩
  intro s
  change 1 - ‖∑ i, s i • Transport.switch place1226.σ place1226.d y i‖^2 = _
  rw [hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold rays
  ring

theorem Input.hit (h : Input x) {q : Fin 64} (hq : q ∈ local1226) :
    ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((h.pattern q).mpr hq)).symm

theorem Input.miss (h : Input x) {q : Fin 64} (hq : q ∉ local1226) :
    ‖row x q‖^2 < 1 := by
  have hm := pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp h.cap (Slack.word q)) 2
  rw [one_pow] at hm
  exact lt_of_le_of_ne hm fun he => hq ((h.pattern q).mp (sub_eq_zero.mpr he.symm))

theorem pattern_separation (h : Input x) : ¬ OffsetPair.Input x := by
  intro he
  exact (h.miss (q := 31) (by decide +kernel)).ne (he.hit (by decide +kernel))

end

end QubitSettings.Seven.Census.Thirteen.BridgePair
