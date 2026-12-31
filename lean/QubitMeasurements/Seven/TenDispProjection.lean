import QubitMeasurements.Seven.TenDispCharge

/-! A rational chord equation on every common transverse axis.
L and R use the cap normalization of the tuple. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement

open Sparse (normal)
local notation "V" => EuclideanSpace ℝ (Fin 3)
variable {x u : Fin 7 → V} {S : Finset (Fin 64)}
variable {i j : Fin 7} {p q : Fin 64} {s ξ μ : ℝ}
set_option maxHeartbeats 1800000

theorem Reduced.axial (h : Reduced x u S i j p q s ξ μ) (v : V)
    (hv : inner ℝ (x i + x j) v = 0) :
    (ξ - (‖x i‖+‖x j‖)) * (‖x i‖+‖x j‖) * inner ℝ (x i-x j) v =
      2*‖x i‖*‖x j‖*ξ*(ξ - (‖x i‖+‖x j‖))*inner ℝ (normal x i p) v +
      ‖x i‖*‖x j‖*(ξ^2 - 2*ξ*(‖x i‖+‖x j‖) + 2*s) *
        inner ℝ (normal x i q - normal x i p) v := by
  have along (r : Fin 7) : inner ℝ (x r) v = ‖x r‖ * inner ℝ (u r) v := by
    rw [← real_inner_smul_left,← h.dirs.along]
  have hx : (‖x i‖+‖x j‖) * inner ℝ (x i-x j) v =
      2*‖x i‖*‖x j‖ * inner ℝ (u i-u j) v := by
    rw [inner_add_left,along i,along j] at hv
    rw [inner_sub_left,inner_sub_left,along i,along j]
    linear_combination (‖x i‖ - ‖x j‖) * hv
  have he := h.prices.height v
  rw [h.sq] at he
  linear_combination (ξ - (‖x i‖ + ‖x j‖)) * hx + (‖x i‖ * ‖x j‖) * he

theorem Reduced.flow (h : Reduced x u S i j p q s ξ μ)
    (hi : ¬ Active S q i) (hj : Active S q j) :
    ‖x i‖ < ‖x j‖ ∧ s = ξ*‖x j‖ ∧
    2*μ*(ξ-(‖x i‖+‖x j‖)) = ξ*(ξ-2*‖x i‖) ∧ 2*‖x j‖ ≤ ξ := by
  have hξ : 0 < ξ := (add_nonneg (norm_nonneg (x i)) (norm_nonneg (x j))).trans_lt h.prices.strict
  have he := h.right.2.mp hj
  have hl := lt_of_le_of_ne h.left.1 (fun e => hi (h.left.2.mpr e))
  refine ⟨lt_of_mul_lt_mul_left (hl.trans_eq he.symm) hξ.le,he.symm,?_,?_⟩
  · rw [h.prices.elimination,h.sq,← he]
    ring
  · apply le_of_mul_le_mul_left _ hξ
    linarith only [h.prices.norm,h.sq,he]

theorem Reduced.double (h : Reduced x u S i j p q s ξ μ)
    (hi : Active S q i) (hj : Active S q j) :
    ‖x i‖ = ‖x j‖ ∧ ξ = 2 * μ := by
  have hξ : 0 < ξ := (add_nonneg (norm_nonneg (x i)) (norm_nonneg (x j))).trans_lt h.prices.strict
  have he := h.right.2.mp hj
  have hm := h.left.2.mp hi
  refine ⟨mul_left_cancel₀ hξ.ne' (hm.trans he.symm),?_⟩
  apply mul_right_cancel₀ (sub_pos.mpr h.prices.strict).ne'
  linarith only [h.prices.elimination,h.sq,he,hm]

/-- The unmatched second row gives strict inequalities on *both*
prices. Replacing either of them by an equality changes the domain. -/
theorem Reduced.free (h : Reduced x u S i j p q s ξ μ)
    (hi : ¬ Active S q i) (hj : ¬ Active S q j) :
    ξ*‖x i‖ < s ∧ ξ*‖x j‖ < s :=
  ⟨lt_of_le_of_ne h.left.1 (fun e => hi (h.left.2.mpr e)),
    lt_of_le_of_ne h.right.1 (fun e => hj (h.right.2.mpr e))⟩

end QubitSettings.Seven.Census.Deletion.Ten.Displacement
