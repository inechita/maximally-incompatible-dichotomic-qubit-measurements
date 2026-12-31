import QubitMeasurements.Seven.CrossPairTest
import QubitMeasurements.Seven.ThirteenNext0311

/-! A3, (13,316) K17738282963991. Use the retained order itself for all ten rays and the paired perturbation. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open Interpolation
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def keyPlace : Place :=
  ⟨⟨![5,2,0,1,4,3,6], ![2,3,1,5,4,0,6], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![-1,1,1,1,1,1,-1]⟩

def place316 : Place := ⟨Equiv.refl _, fun _ => 1⟩

def local316 : Finset (Fin 64) := {1,3,31,32,33,35,48,51,55,56,58,62,63}

theorem native316 : local316 = retained 1 857625 := by decide +kernel

theorem binding316 :
    Transport.mask keyPlace.σ keyPlace.d (retained 1 857625) = unpack 17738282963991 := by
  decide +kernel

theorem anchor316 : Transport.mask place316.σ place316.d local316 = retained 1 857625 := by
  decide +kernel

structure Input (x : Fin 7 → V3) : Prop where
  cap : maxSignedSum x ≤ 1
  pattern : Transport.Exact x local316

def bring (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3) :=
  Transport.switch place316.σ place316.d
    (Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x))

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem identify316 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 17738282963991))) :
    normSum (bring σ d x) = normSum x ∧ Input (bring σ d x) := by
  unfold bring
  refine ⟨?_,?_,?_⟩
  · rw [(Transport.switch_related place316.σ place316.d _).length,
      (Transport.switch_related keyPlace.σ keyPlace.d _).length,
      (Transport.switch_related σ d _).length]
  · rwa [(Transport.switch_related place316.σ place316.d _).cap,
      (Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  · rwa [Transport.exact_switch_iff,anchor316,Transport.exact_switch_iff,binding316,
      Transport.exact_switch_iff]

def rays := SixContacts.ray checked0316.family place316

structure Expansion (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop extends Input x where
  pos : ∀ a, 0 ≤ w a
  slack : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
    8 * ∑ a, w a * (rays a s : ℝ)

theorem expand316
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 17738282963991))) :
    ∃ w, Expansion (bring σ d x) w := by
  let y := Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 1 857625) := by
    unfold y
    rwa [Transport.exact_switch_iff,binding316,Transport.exact_switch_iff]
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0316.family place316 hy
    (fun t h => (ht t).mpr h)
  refine ⟨fun a => c a / 8, (identify316 σ d hc he).2,fun a =>
    div_nonneg (hp a) (by norm_num),?_⟩
  intro s
  change 1 - ‖∑ i, s i • Transport.switch place316.σ place316.d y i‖^2 = _
  rw [hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold rays
  ring

theorem Input.hit (h : Input x) {q : Fin 64} (hq : q ∈ local316) :
    ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((h.pattern q).mpr hq)).symm

theorem Input.miss (h : Input x) {q : Fin 64} (hq : q ∉ local316) :
    ‖row x q‖^2 < 1 := by
  have hm := pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp h.cap (Slack.word q)) 2
  rw [one_pow] at hm
  exact lt_of_le_of_ne hm fun he => hq ((h.pattern q).mp (sub_eq_zero.mpr he.symm))

theorem pattern_separation (h : Input x) :
    ¬ SharedAxis.Input x ∧ ¬ CrossPair.Input x := by
  constructor
  · intro he
    exact (h.miss (q := 0) (by decide +kernel)).ne (he.hit (by decide +kernel))
  · intro he
    exact (h.miss (q := 50) (by decide +kernel)).ne (he.hit (by decide +kernel))

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
