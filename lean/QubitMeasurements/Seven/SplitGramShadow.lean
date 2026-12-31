import QubitMeasurements.Seven.SplitPairTest

/-! The projection off Z and G has a single common height coordinate, including on the diagonal. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def invZ (x : Fin 7 → V3) := (‖z x‖^2)⁻¹
def invG (x : Fin 7 → V3) := (‖x 6‖^2)⁻¹

def shadow (x : Fin 7 → V3) (i j : Fin 7) :=
  inner ℝ (x i) (x j) - invZ x * inner ℝ (z x) (x i) * inner ℝ (z x) (x j) -
    invG x * inner ℝ (x 6) (x i) * inner ℝ (x 6) (x j)

theorem Expansion.inverses (h : Expansion x w) : 0 < invZ x ∧ 0 < invG x :=
  ⟨inv_pos.mpr h.axes.1,inv_pos.mpr h.axes.2.1⟩

theorem Expansion.shadow_exact (h : Expansion x w) (i j : Fin 7) :
    shadow x i j = height x i * height x j / ‖hsum x‖^2 := by
  obtain ⟨ha,hb,hc⟩ := h.axes
  unfold shadow invZ invG
  have nz : ‖z x‖ ≠ 0 := ne_of_apply_ne (fun t : ℝ => t^2) (by simpa using ha.ne')
  have ng : ‖x 6‖ ≠ 0 := ne_of_apply_ne (fun t : ℝ => t^2) (by simpa using hb.ne')
  have nh : ‖hsum x‖ ≠ 0 := ne_of_apply_ne (fun t : ℝ => t^2) (by simpa using hc.ne')
  field_simp [nz,ng,nh]
  linarith only [h.resolve i j]

theorem Expansion.shadow_minor (h : Expansion x w) (i j k l : Fin 7) :
    shadow x i j * shadow x k l = shadow x i k * shadow x j l := by
  simp only [h.shadow_exact]
  ring

theorem Expansion.joint (h : Expansion x w) :
    shadow x 2 3 * shadow x 4 5 = shadow x 2 4 * shadow x 3 5 ∧
    shadow x 2 5 * shadow x 3 4 = shadow x 2 4 * shadow x 3 5 := by
  refine ⟨h.shadow_minor 2 3 4 5,?_⟩
  simp only [h.shadow_exact]
  ring

theorem Expansion.all_heights (h : Expansion x w) :
    0 < height x 2 ∧ 0 < height x 3 ∧ 0 < height x 4 ∧ 0 < height x 5 := by
  refine ⟨h.heights.1,h.heights.2,?_,?_⟩
  · rw [height,hsum,inner_add_left,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      h.entries.g24,h.entries.g34,real_inner_comm (x 4) (x 5),h.entries.g45]
    exact add_pos (add_pos_of_pos_of_nonneg (add_pos h.gap_pos h.east_pos)
      (sq_nonneg _)) h.right_pos
  · rw [height,hsum,inner_add_left,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      h.entries.g25,h.entries.g35,h.entries.g45]
    exact add_pos_of_pos_of_nonneg (add_pos (add_pos h.west_pos h.loss_pos) h.right_pos)
      (sq_nonneg _)

theorem Expansion.shadow_pos (h : Expansion x w) {i j : Fin 7}
    (hi : 0 < height x i) (hj : 0 < height x j) : 0 < shadow x i j := by
  rw [h.shadow_exact]
  exact div_pos (mul_pos hi hj) h.axes.2.2

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
