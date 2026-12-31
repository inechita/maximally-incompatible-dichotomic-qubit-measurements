import QubitMeasurements.Seven.AxialPairCut

/-! The common height is positive in all four columns. The sum of columns zero and one has zero height. -/

namespace QubitSettings.Seven.Census.Thirteen.AxialPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}

open SplitPair (z hsum height shadow invZ invG)

theorem Expansion.resolve (h : Expansion x w) (i j : Fin 7) :
    ‖x 6‖^2 * (‖hsum x‖^2 * (‖z x‖^2 * inner ℝ (x i) (x j) -
        inner ℝ (z x) (x i) * inner ℝ (z x) (x j)) -
      ‖z x‖^2 * height x i * height x j) =
      ‖z x‖^2 * ‖hsum x‖^2 * (inner ℝ (x 6) (x i) * inner ℝ (x 6) (x j)) := by
  obtain ⟨ha,hb,hc,_⟩ := h.entries.frame
  have hr := Rectangle.resolve_three ha hb hc (x i) (x j)
  unfold height
  linarith only [hr]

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
  have hx := h.left_pos
  have hy := h.right_pos
  have ho := h.gap_pos
  have hc := h.west_offset_pos
  have hd := h.east_corner_pos
  have he := h.east_offset_pos
  have hf := h.west_corner_pos
  simp only [left,right,gap,west,east,corner,offset] at hx hy ho hc hd he hf
  have e := h.entries
  refine ⟨?_,?_,?_,?_⟩
  · rw [height,hsum,inner_add_left,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      real_inner_comm (x 2) (x 3),real_inner_comm (x 2) (x 4),real_inner_comm (x 2) (x 5),
      e.g23,e.g24,e.g25]
    linarith only [hx,ho,hc,sq_nonneg ‖x 2‖]
  · rw [height,hsum,inner_add_left,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      e.g23,real_inner_comm (x 3) (x 4),real_inner_comm (x 3) (x 5),e.g34,e.g35]
    linarith only [hx,hd,sq_nonneg ‖x 3‖]
  · rw [height,hsum,inner_add_left,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      e.g24,e.g34,real_inner_comm (x 4) (x 5),e.g45]
    linarith only [hy,ho,he,sq_nonneg ‖x 4‖]
  · rw [height,hsum,inner_add_left,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      e.g25,e.g35,e.g45]
    linarith only [hy,hf,sq_nonneg ‖x 5‖]

theorem Expansion.shadow_pos (h : Expansion x w) {i j : Fin 7}
    (hi : 0 < height x i) (hj : 0 < height x j) : 0 < shadow x i j := by
  rw [h.shadow_exact]
  exact div_pos (mul_pos hi hj) h.axes.2.2

theorem Expansion.total_resolution (h : Expansion x w) (i : Fin 7) :
    inner ℝ (SplitPair.total x) (x i) =
      invZ x * inner ℝ (z x) (SplitPair.total x) * inner ℝ (z x) (x i) +
      invG x * inner ℝ (x 6) (SplitPair.total x) * inner ℝ (x 6) (x i) := by
  have hr := h.entries.frame.2.2.2
  rw [SplitPair.total,inner_add_right] at hr
  have he : shadow x 0 i + shadow x 1 i = 0 := by
    rw [h.shadow_exact,h.shadow_exact,← add_div,← add_mul,height,height,hr,zero_mul,zero_div]
  unfold shadow at he
  simp only [SplitPair.total,inner_add_left,inner_add_right]
  linarith only [he]

end

end QubitSettings.Seven.Census.Thirteen.AxialPair
