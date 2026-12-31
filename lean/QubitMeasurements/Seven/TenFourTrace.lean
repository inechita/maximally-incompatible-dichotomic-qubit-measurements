import QubitMeasurements.Seven.TenFourBridge

/-! The axial component of the trace-free frame has squared norm
at least three halves of its squared directional evaluation.
The remaining three lengths enter through their sum alone. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Four

open Thirteen.A4

local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem axial_sum (x u : Fin 7 → V) (v : V) :
    (∑ a, ∑ b, frame x u a b * (v a * v b)) =
      ∑ i, ‖x i‖ * (inner ℝ (u i) v)^2 := by
  simp only [frame, PiLp.inner_apply, Fin.sum_univ_three, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- Twice the residual after projecting onto the trace-free projector. -/
theorem projection_sq (E P : Fin 3 → Fin 3 → ℝ) (d : ℝ)
    (he : (∑ a, ∑ b, E a b * P a b) = d)
    (hp : (∑ a, ∑ b, P a b ^ 2) = 2 / 3) :
    3 * d ^ 2 ≤ 2 * ∑ a, ∑ b, E a b ^ 2 := by
  have h : 0 ≤ ∑ a, ∑ b, (2 * E a b - 3 * d * P a b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (∑ a, ∑ b, (2 * E a b - 3 * d * P a b) ^ 2) =
      4 * (∑ a, ∑ b, E a b ^ 2) - 12 * d * (∑ a, ∑ b, E a b * P a b) +
        9 * d^2 * (∑ a, ∑ b, P a b ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hs,he,hp] at h
  linarith only [h]

set_option maxHeartbeats 800000 in
theorem axial_error {x u : Fin 7 → V} {v : V}
    (hu : Directions x u) (hv : ‖v‖ = 1) :
    3 * ((∑ i, ‖x i‖ * (inner ℝ (u i) v)^2) - normSum x/3)^2 ≤
      2 * errorSq x u := by
  let P := fun a b : Fin 3 => v a * v b - if a = b then (1 : ℝ)/3 else 0
  let E := fun a b : Fin 3 => frame x u a b - if a = b then normSum x/3 else 0
  have hv' : ∑ a, (v a)^2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv
    simpa only [Real.norm_eq_abs, sq_abs] using hv
  refine projection_sq E P _ ?_ ?_
  · calc
      _ = (∑ a, ∑ b, frame x u a b * (v a * v b)) - (∑ a, frame x u a a)/3 -
          normSum x/3 * ((∑ a, (v a)^2) - 1) := by
        simp [E,P,Fin.sum_univ_three]
        ring
      _ = _ := by rw [axial_sum, frame_trace hu, hv', sub_self, mul_zero, sub_zero]
  · calc
      _ = (∑ a, (v a)^2)^2 - 2/3 * (∑ a, (v a)^2) + 1/3 := by
        simp [P,Fin.sum_univ_three]
        ring
      _ = _ := by rw [hv']; norm_num

theorem trailing_energy (x : Fin 7 → V) :
    (normSum x - ∑ i : Fin 4, ‖x (i.castLE (by decide))‖)^2 / 3 +
      (∑ i : Fin 4, ‖x (i.castLE (by decide))‖^2) ≤ ∑ i, ‖x i‖^2 := by
  have split (f : Fin 7 → ℝ) :
      (∑ i, f i) = (∑ i : Fin 4, f (i.castLE (by decide))) +
        ∑ j : Fin 3, f (Fin.natAdd 4 j) :=
    Fin.sum_univ_add (a := 4) (b := 3) f
  let g := fun j : Fin 3 => ‖x (Fin.natAdd 4 j)‖
  have hg : (∑ j, g j)^2 / 3 ≤ ∑ j, g j ^ 2 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    linarith only [sq_nonneg (g 0 - g 1), sq_nonneg (g 1 - g 2), sq_nonneg (g 2 - g 0)]
  unfold normSum
  rw [split (fun i => ‖x i‖), add_sub_cancel_left, split (fun i => ‖x i‖^2)]
  exact (add_comm _ _).trans_le (add_le_add le_rfl hg)

theorem trace {x u : Fin 7 → V} {v : V}
    (hu : Directions x u) (hv : ‖v‖ = 1)
    (hf : 2 * errorSq x u ≤ Thirteen.Twin.allowance x) :
    2 * normSum x ^ 2 / 3 + (normSum x - ∑ i : Fin 4, ‖x (i.castLE (by decide))‖)^2 / 3 +
      (∑ i : Fin 4, ‖x (i.castLE (by decide))‖^2) +
      3 * ((∑ i, ‖x i‖ * (inner ℝ (u i) v)^2) - normSum x/3)^2 ≤ 3 := by
  unfold Thirteen.Twin.allowance at hf
  linarith only [hf, axial_error hu hv, trailing_energy x]

end QubitSettings.Seven.Census.Deletion.Ten.Four
