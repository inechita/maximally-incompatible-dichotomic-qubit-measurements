import QubitMeasurements.Seven.SharedAxisBalance

/-! Exact stationarity equations with the length denominators cleared. The nonzero transverse direction follows from a specific strict miss. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

theorem word58 (x : Fin 7 → V3) : row x 58 = row x 34 - D x - D x := by
  have h : Slack.word 58 = ![1,-1,-1,-1,1,-1,1] := by decide +kernel
  have k : Slack.word 34 = ![1,-1,1,1,1,-1,1] := by decide +kernel
  rw [row,row,h,k]
  simp [Fin.sum_univ_succ,Units.smul_def,D]
  abel

theorem Input.transverse (h : Input x) : 0 < ‖D x‖^2 := by
  apply pow_pos
  apply norm_pos_iff.mpr
  intro he
  have hh := h.miss (q := 58) (by decide +kernel)
  rw [word58,he,sub_zero,sub_zero,h.hit (q := 34) (by decide +kernel)] at hh
  exact lt_irrefl _ hh

theorem Input.scale (h : Input x) (ho : normSum x = R 7) :
    coupling x * ‖N x‖^2 = ‖x 0‖^2 * (payment x + center x) := by
  have he := h.gradient_plane ho h.geometry.2.2.1
  rw [real_inner_self_eq_norm_sq,h.grad_normal,← mul_assoc,← sq] at he
  exact he

theorem Input.coupled (h : Input x) (ho : normSum x = R 7) : 0 < coupling x := by
  have he := h.gradient_plane ho h.geometry.2.2.1
  rw [real_inner_self_eq_norm_sq] at he
  exact pos_of_mul_pos_left (he.symm ▸ mul_pos h.positive.1 h.grad_pos) (sq_nonneg _)

theorem Input.gradient (h : Input x) (ho : normSum x = R 7) (v : V3) :
    coupling x * ‖D x‖^2 * inner ℝ (N x) v + ‖x 0‖^2 * tilt x * inner ℝ (D x) v =
      ‖x 0‖ * ‖D x‖^2 * inner ℝ (grad x) v := by
  let z := ‖D x‖^2 • v - inner ℝ (D x) v • D x
  have hz : inner ℝ (D x) z = 0 := by
    simp only [z,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  have he := h.gradient_plane ho hz
  have hn : inner ℝ (N x) (D x) = 0 := (real_inner_comm _ _).trans h.geometry.2.2.1
  have hd : inner ℝ (grad x) (D x) = ‖x 0‖ * tilt x := by
    rw [real_inner_comm,grad,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      h.geometry.2.1,mul_zero,zero_add,tilt]
  simp only [z,inner_sub_right,real_inner_smul_right,hn,hd,mul_zero,sub_zero] at he
  linarith only [he]

theorem Input.correction (h : Input x) (ho : normSum x = R 7) :
    coupling x * ‖D x‖^2 * (payment x - center x) = ‖x 0‖^2 * tilt x ^ 2 := by
  have he := h.gradient ho (x 1)
  have hd : inner ℝ (grad x) (x 1) = ‖x 1‖ * coupling x := by
    rw [grad,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,coupling,payment]
    ring
  rw [hd,← center,← tilt] at he
  unfold payment
  linarith only [he]

theorem Input.mean_le (h : Input x) (ho : normSum x = R 7) : center x ≤ payment x := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (mul_pos (h.coupled ho) h.transverse)
  rw [h.correction ho]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem Input.ellipse (h : Input x) (ho : normSum x = R 7) :
    center x ^ 2 * ‖D x‖^2 + tilt x ^ 2 * ‖N x‖^2 = payment x ^ 2 * ‖D x‖^2 := by
  apply mul_left_cancel₀ (pow_pos h.positive.1 2).ne'
  linear_combination
    (‖D x‖^2 * (payment x - center x)) * (h.scale ho) -
    ‖N x‖^2 * (h.correction ho)

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
