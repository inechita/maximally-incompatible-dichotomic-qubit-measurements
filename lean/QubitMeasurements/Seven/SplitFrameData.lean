import QubitMeasurements.Seven.AcuteFrameTest
import QubitMeasurements.Seven.ThirteenNext0124

/-! A7, (13,133) K335326363911. Keep the retained columns. Reorder the nine rays to align the six shared forms. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

open Interpolation
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def keyPlace : Place :=
  ⟨⟨![0,4,3,1,5,2,6], ![0,3,5,2,1,4,6], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,-1,-1,1,1,-1,-1]⟩

def place0133 : Place := ⟨Equiv.refl _, fun _ => 1⟩

def local0133 : Finset (Fin 64) := {1,7,31,32,33,35,48,50,51,55,58,62,63}

theorem native0133 : local0133 = retained 2 857621 := by decide +kernel

theorem binding0133 :
    Transport.mask keyPlace.σ keyPlace.d (retained 2 857621) = unpack 335326363911 := by
  decide +kernel

theorem anchor0133 : Transport.mask place0133.σ place0133.d local0133 = retained 2 857621 := by
  decide +kernel

structure Input (x : Fin 7 → V3) : Prop where
  cap : maxSignedSum x ≤ 1
  pattern : Transport.Exact x local0133

def bring (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3) :=
  Transport.switch place0133.σ place0133.d
    (Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x))

variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)

theorem identify0133 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 335326363911))) :
    normSum (bring σ d x) = normSum x ∧ Input (bring σ d x) := by
  unfold bring
  refine ⟨?_,?_,?_⟩
  · rw [(Transport.switch_related place0133.σ place0133.d _).length,
      (Transport.switch_related keyPlace.σ keyPlace.d _).length,
      (Transport.switch_related σ d _).length]
  · rwa [(Transport.switch_related place0133.σ place0133.d _).cap,
      (Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  · rwa [Transport.exact_switch_iff,anchor0133,Transport.exact_switch_iff,binding0133,
      Transport.exact_switch_iff]

def slot : Equiv.Perm (Fin 9) :=
  ⟨![0,1,3,4,5,6,7,2,8], ![0,1,7,2,3,4,5,6,8], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩

def rays (a : Fin 9) := SixContacts.ray checked0133.family place0133 (slot a)

structure Expansion (x : Fin 7 → V3) (w : Fin 9 → ℝ) : Prop extends Input x where
  pos : ∀ a, 0 ≤ w a
  slack : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
    8 * ∑ a, w a * (rays a s : ℝ)

theorem expand0133
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 335326363911))) :
    ∃ w, Expansion (bring σ d x) w := by
  let y := Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 2 857621) := by
    unfold y
    rwa [Transport.exact_switch_iff,binding0133,Transport.exact_switch_iff]
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0133.family place0133 hy
    (fun t h => (ht t).mpr h)
  refine ⟨fun a => c (slot a) / 8, (identify0133 σ d hc he).2,fun a =>
    div_nonneg (hp (slot a)) (by norm_num),?_⟩
  intro s
  change 1 - ‖∑ i, s i • Transport.switch place0133.σ place0133.d y i‖^2 = _
  rw [hs,← Equiv.sum_comp slot,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [rays]
  ring

theorem Input.hit (h : Input x) {q : Fin 64} (hq : q ∈ local0133) :
    ‖row x q‖^2 = 1 := (sub_eq_zero.mp ((h.pattern q).mpr hq)).symm

theorem Input.miss (h : Input x) {q : Fin 64} (hq : q ∉ local0133) :
    ‖row x q‖^2 < 1 := by
  have hm := pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp h.cap (Slack.word q)) 2
  rw [one_pow] at hm
  exact lt_of_le_of_ne hm fun he => hq ((h.pattern q).mp (sub_eq_zero.mpr he.symm))

theorem pattern_separation (h : Input x) : ¬ AcuteFrame.Input x := by
  intro he
  exact (h.miss (q := 3) (by decide +kernel)).ne (he.hit (by decide +kernel))

end

end QubitSettings.Seven.Census.Thirteen.SplitFrame
