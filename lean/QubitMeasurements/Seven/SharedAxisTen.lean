import QubitMeasurements.Seven.SharedAxisResults

/-! The ten-ray expansion for the exact A3 address. The last restricted ray contributes three triangular forms with zero residual mixed differences. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


open Interpolation

def rays := SixContacts.ray checked0066.family place66

structure Expansion (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop extends Input x where
  pos : ∀ a, 0 ≤ w a
  slack : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
    8 * ∑ a, w a * (rays a s : ℝ)

theorem expand66 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 85933830679))) :
    ∃ w, Expansion (bring σ d x) w := by
  let y := Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related keyPlace.σ keyPlace.d _).cap,
      (Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 1 890117) := by
    unfold y
    rwa [Transport.exact_switch_iff,binding66,Transport.exact_switch_iff]
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face checked0066.family place66 hy
    (fun t h => (ht t).mpr h)
  refine ⟨fun a => c a / 8, (identify66 σ d hc he).2,fun a =>
    div_nonneg (hp a) (by norm_num),?_⟩
  intro s
  change 1 - ‖∑ i, s i • Transport.switch place66.σ place66.d y i‖^2 = _
  rw [hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold rays
  ring

def adjusted (a : Fin 10) (s : Fin 6 → ℤˣ) : ℤ :=
  let q := fun i => rays i (SixContacts.split s)
  if a = 9 then q 9 - q 0 - q 2 - q 8 else q a

def reweight (w : Fin 10 → ℝ) (a : Fin 10) : ℝ :=
  if a = 0 ∨ a = 2 ∨ a = 8 then w a + w 9 else w a

def forms : Fin 10 → Fin 6 → ℤ :=
  ![![0,1,0,0,1,-1],
    ![-1,1,0,-1,0,0],
    ![1,-1,1,0,0,0],
    ![0,0,0,0,0,0],
    ![-1,0,-1,0,-1,0],
    ![-1,1,-1,0,0,0],
    ![0,0,0,0,0,0],
    ![0,0,0,0,0,0],
    ![0,0,1,-1,0,1],
    ![0,0,0,0,0,0]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem adjusted_fits : Twin.FitsTable forms adjusted := by decide +kernel

variable {w : Fin 10 → ℝ}

theorem Expansion.reweight_pos (h : Expansion x w) (a : Fin 10) : 0 ≤ reweight w a := by
  unfold reweight
  split
  · exact add_nonneg (h.pos _) (h.pos _)
  · exact h.pos _

theorem Expansion.restrict (h : Expansion x w) (s : Fin 6 → ℤˣ) :
    1 - ‖∑ i, s i • merge x i‖^2 = 8 * ∑ a, reweight w a * (adjusted a s : ℝ) := by
  rw [merge_eq,h.slack,Rectangle.sum10,Rectangle.sum10]
  simp (config := {decide := true}) [reweight,adjusted]
  ring

theorem Expansion.frame (h : Expansion x w) {u : Fin 6 → V3} (hu : Directions (merge x) u) :
    2 * errorSq (merge x) u + 2 * ∑ a, reweight w a * ‖Twin.image (forms a) u‖^2 ≤
      Twin.allowance (merge x) :=
  Rectangle.full_charge hu forms adjusted _ adjusted_fits h.reweight_pos h.restrict

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
