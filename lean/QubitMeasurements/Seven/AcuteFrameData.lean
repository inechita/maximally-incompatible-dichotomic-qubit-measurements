import QubitMeasurements.Seven.SharedPairTest
import QubitMeasurements.Seven.ThirteenCases03

/-! A22, (13,81) K120712859669. Keep the retained columns. Reorder the nine rays to align the six shared forms. -/

namespace QubitSettings.Seven.Census.Thirteen.AcuteFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open Interpolation
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def keyPlace : Place :=
  ⟨⟨![1,0,4,5,6,2,3], ![1,0,5,6,2,3,4], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![-1,1,1,-1,-1,-1,-1]⟩

def place0081 : Place := ⟨Equiv.refl _, fun _ => 1⟩

def local0081 : Finset (Fin 64) := {3,7,31,32,33,35,48,51,55,56,58,62,63}

theorem native0081 : local0081 = retained 1 857619 := by decide +kernel

theorem binding0081 :
    Transport.mask keyPlace.σ keyPlace.d (retained 1 857619) = unpack 120712859669 := by
  decide +kernel

theorem anchor0081 : Transport.mask place0081.σ place0081.d local0081 = retained 1 857619 := by
  decide +kernel

structure Input (x : Fin 7 → V3) : Prop where
  cap : maxSignedSum x ≤ 1
  pattern : Transport.Exact x local0081

def bring (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3) :=
  Transport.switch place0081.σ place0081.d
    (Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x))

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem identify0081 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 120712859669))) :
    normSum (bring σ d x) = normSum x ∧ Input (bring σ d x) := by
  unfold bring
  refine ⟨?_,?_,?_⟩
  · rw [(Transport.switch_related place0081.σ place0081.d _).length,
      (Transport.switch_related keyPlace.σ keyPlace.d _).length,
      (Transport.switch_related σ d _).length]
  · rwa [(Transport.switch_related place0081.σ place0081.d _).cap,
      (Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  · rwa [Transport.exact_switch_iff,anchor0081,Transport.exact_switch_iff,binding0081,
      Transport.exact_switch_iff]

def slot : Equiv.Perm (Fin 9) :=
  ⟨![0,1,2,3,4,5,6,8,7], ![0,1,2,3,4,5,6,8,7], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

def rays (a : Fin 9) := SixContacts.ray checked0081.family place0081 (slot a)

structure Expansion (x : Fin 7 → V3) (w : Fin 9 → ℝ) : Prop extends Input x where
  pos : ∀ a, 0 ≤ w a
  slack : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
    8 * ∑ a, w a * (rays a s : ℝ)

theorem expand0081
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 120712859669))) :
    ∃ w, Expansion (bring σ d x) w := by
  let y := Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 1 857619) := by
    unfold y
    rwa [Transport.exact_switch_iff,binding0081,Transport.exact_switch_iff]
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0081.family place0081 hy
    (fun t h => (ht t).mpr h)
  refine ⟨fun a => c (slot a) / 8, (identify0081 σ d hc he).2,fun a =>
    div_nonneg (hp (slot a)) (by norm_num),?_⟩
  intro s
  change 1 - ‖∑ i, s i • Transport.switch place0081.σ place0081.d y i‖^2 = _
  rw [hs,← Equiv.sum_comp slot,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [rays]
  ring

theorem Input.hit (h : Input x) {q : Fin 64} (hq : q ∈ local0081) :
    ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((h.pattern q).mpr hq)).symm

theorem Input.miss (h : Input x) {q : Fin 64} (hq : q ∉ local0081) :
    ‖row x q‖^2 < 1 := by
  have hm := pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp h.cap (Slack.word q)) 2
  rw [one_pow] at hm
  exact lt_of_le_of_ne hm fun he => hq ((h.pattern q).mp (sub_eq_zero.mpr he.symm))

theorem pattern_separation (h : Input x) : ¬ SharedPair.Input x := by
  intro he
  exact (h.miss (q := 1) (by decide +kernel)).ne (he.hit (by decide +kernel))

end

end QubitSettings.Seven.Census.Thirteen.AcuteFrame
