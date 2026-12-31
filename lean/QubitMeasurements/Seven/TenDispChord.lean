import QubitMeasurements.Seven.TenDispWords

/-! Recover the two prices and the projected chord without a choice of branch.
The square-root description applies even when the second vertex has neither
flip active. An active right flip gives a rational formula including ties. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement

open Sparse (normal)
local notation "V" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000

theorem chord_eliminate {f ξ μ δ t : ℝ} (hf : 0 < f) (hg : f < ξ)
    (hl : ξ ≤ 2*μ) (he : 2*μ*(ξ-f) = ξ^2 - 2*ξ*f + t)
    (hc : μ*δ = 2*(ξ-f)) :
    0 < δ ∧ δ < 4 ∧ f^2 < t ∧
    ξ = f + Real.sqrt (δ*(t-f^2)/(4-δ)) ∧ μ = 2*(ξ-f)/δ := by
  have hm : 0 < μ := by linarith only [hf,hg,hl]
  have hd : 0 < δ := pos_of_mul_pos_right (hc.symm ▸
    (show 0 < 2*(ξ-f) from mul_pos (by norm_num) (sub_pos.mpr hg))) hm.le
  have h4 : δ < 4 := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [hc,hf,hl]
  have id : δ*(t-f^2) = (ξ-f)^2*(4-δ) := by
    linear_combination 2*(ξ-f)*hc - δ*he
  have hp : 0 < t-f^2 := by
    apply pos_of_mul_pos_right _ hd.le
    rw [id]
    exact mul_pos (sq_pos_of_pos (sub_pos.mpr hg)) (sub_pos.mpr h4)
  refine ⟨hd,h4,sub_pos.mp hp,?_,(eq_div_iff hd.ne').mpr hc⟩
  rw [id,mul_div_cancel_right₀ _ (sub_pos.mpr h4).ne',Real.sqrt_sq (sub_nonneg.mpr hg.le)]
  ring

variable {x u : Fin 7 → V} {S : Finset (Fin 64)}
variable {i j : Fin 7} {p q : Fin 64} {s ξ μ : ℝ}

noncomputable def chordSq (x : Fin 7 → V) (i : Fin 7) (p q : Fin 64) : ℝ :=
  ‖normal x i q - normal x i p‖^2

theorem Reduced.root (h : Reduced x u S i j p q s ξ μ)
    (hi : 0 < ‖x i‖) :
    0 < chordSq x i p q ∧ chordSq x i p q < 4 ∧ (‖x i‖+‖x j‖)^2 < 2*s ∧
    ξ = (‖x i‖+‖x j‖) + Real.sqrt
      (chordSq x i p q * (2*s-(‖x i‖+‖x j‖)^2)/(4-chordSq x i p q)) ∧
    μ = 2*(ξ-(‖x i‖+‖x j‖))/chordSq x i p q := by
  have he := h.prices.elimination
  rw [h.sq] at he
  exact chord_eliminate (add_pos_of_pos_of_nonneg hi (norm_nonneg _)) h.prices.strict
    h.prices.low he h.prices.chord

/-- The coefficient ξ is rational in the lengths if the second right flip is active. -/
theorem Reduced.right_price (h : Reduced x u S i j p q s ξ μ)
    (hi : 0 < ‖x i‖) (hj : 0 < ‖x j‖) (hr : Active S q j) :
    ‖x i‖ ≤ ‖x j‖ ∧ 2*‖x i‖ < ξ ∧
    ξ = ((‖x i‖+‖x j‖)^2 - ‖x i+x j‖^2)/(2*‖x i‖*‖x j‖^2) := by
  have he := h.right.2.mp hr
  have hp : 0 < ξ := (add_pos hi hj).trans h.prices.strict
  have ho := le_of_mul_le_mul_left (h.left.1.trans_eq he.symm) hp
  refine ⟨ho, by linarith only [ho,h.prices.strict], ?_⟩
  apply (eq_div_iff (by positivity : 2*‖x i‖*‖x j‖^2 ≠ 0)).mpr
  rw [h.length,← he]
  ring

/-- Retain the sign of the outer height. Its coefficient is strictly positive
even on the double-flip boundary. -/
theorem Reduced.height (h : Reduced x u S i j p q s ξ μ)
    (hi : 0 < ‖x i‖) (hj : 0 < ‖x j‖) (hr : Active S q j)
    (v : V) (hv : inner ℝ (x i + x j) v = 0) :
    0 < ‖x i‖*‖x j‖*ξ*(ξ-2*‖x i‖) ∧
    inner ℝ (normal x i q - normal x i p) v =
      ((ξ-(‖x i‖+‖x j‖))*
        ((‖x i‖+‖x j‖)*inner ℝ (x i-x j) v -
          2*‖x i‖*‖x j‖*ξ*inner ℝ (normal x i p) v)) /
      (‖x i‖*‖x j‖*ξ*(ξ-2*‖x i‖)) := by
  have hp : 0 < ξ := (add_pos hi hj).trans h.prices.strict
  have hd := sub_pos.mpr (h.right_price hi hj hr).2.1
  have hm : 0 < ‖x i‖*‖x j‖*ξ*(ξ-2*‖x i‖) := by positivity
  refine ⟨hm,(eq_div_iff hm.ne').mpr ?_⟩
  have he := h.axial v hv
  rw [← h.right.2.mp hr] at he
  linarith only [he]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement
