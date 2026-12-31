import QubitMeasurements.Seven.SharedAxisOrder

/-! The two contact normals determine the component of the length gradient on the perpendicular plane. This polynomial identity needs no inverse matrix. -/

namespace QubitSettings.Seven.Census.Thirteen.SharedAxis

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


theorem balanced {s n j a : V3}
    (ht : ∀ w, inner ℝ (n + j) w < 0 → inner ℝ (n - j) w < 0 → inner ℝ s w ≤ 0)
    (hs : s ≠ 0) (ha : inner ℝ j a = 0) {v : V3} (hv : inner ℝ j v = 0) :
    inner ℝ s a * inner ℝ n v = inner ℝ n a * inner ℝ s v := by
  let w := inner ℝ s a • v - inner ℝ s v • a
  have hj : inner ℝ j w = 0 := by simp only [w,inner_sub_right,real_inner_smul_right,hv,ha,
    mul_zero,sub_zero]
  have h0 : inner ℝ s w = 0 := by
    simp only [w,inner_sub_right,real_inner_smul_right]
    ring
  have he : inner ℝ n w = 0 := by
    rcases lt_trichotomy (inner ℝ n w) 0 with h|h|h
    · exact False.elim ((strict_inward ht hs (h := w) (by rwa [inner_add_left,hj,add_zero])
        (by rwa [inner_sub_left,hj,sub_zero])).ne h0)
    · exact h
    · exact False.elim ((strict_inward ht hs (h := -w)
        (by rw [inner_neg_right,inner_add_left,hj,add_zero]; exact neg_neg_of_pos h)
        (by rw [inner_neg_right,inner_sub_left,hj,sub_zero]; exact neg_neg_of_pos h)).ne
        (by rw [inner_neg_right,h0,neg_zero]))
  simp only [w,inner_sub_right,real_inner_smul_right] at he
  exact (sub_eq_zero.mp he).trans (mul_comm _ _)

def grad (x : Fin 7 → V3) := ‖x 1‖ • x 0 + ‖x 0‖ • x 1
def center (x : Fin 7 → V3) := inner ℝ (N x) (x 1)
def tilt (x : Fin 7 → V3) := inner ℝ (D x) (x 1)
def coupling (x : Fin 7 → V3) := payment x + inner ℝ (x 0) (x 1)

theorem Input.geometry (h : Input x) :
    inner ℝ (N x) (x 0) = ‖x 0‖ ^ 2 ∧ inner ℝ (D x) (x 0) = 0 ∧
    inner ℝ (D x) (N x) = 0 ∧ ‖x 1‖^2 < center x := by
  obtain ⟨ha,hb,hc,hd⟩ := h.projections
  obtain ⟨hp,hm⟩ := poles h.pattern
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm
  rw [inner_add_left] at ha hc
  rw [inner_sub_left] at hb hd
  unfold center
  rw [real_inner_comm (N x) (D x)]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hc,hd,hp,hm]

theorem Input.grad_normal (h : Input x) :
    inner ℝ (grad x) (N x) = ‖x 0‖ * (payment x + center x) := by
  rw [real_inner_comm,grad,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,h.geometry.1,payment,center]
  ring

theorem Input.grad_pos (h : Input x) : 0 < inner ℝ (grad x) (N x) := by
  obtain ⟨ha,hb⟩ := h.positive
  rw [h.grad_normal]
  exact mul_pos ha (add_pos (mul_pos ha hb) ((pow_pos hb 2).trans h.geometry.2.2.2))

theorem Input.gradient_plane (h : Input x) (ho : normSum x = R 7)
    {v : V3} (hv : inner ℝ (D x) v = 0) :
    coupling x * inner ℝ (N x) v = ‖x 0‖ * inner ℝ (grad x) v := by
  obtain ⟨u,hu⟩ := directions_exist x
  obtain ⟨ha,hb⟩ := h.positive
  have hs : grad x ≠ 0 := by
    intro he
    have hh := h.grad_pos
    rw [he,inner_zero_left] at hh
    exact lt_irrefl _ hh
  have ht (w : V3) (hp : inner ℝ (N x + D x) w < 0)
      (hm : inner ℝ (N x - D x) w < 0) : inner ℝ (grad x) w ≤ 0 := by
    have hw := mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hb).le
      (move_test hu h.cap h.pattern ho hp hm)
    have e (i : Fin 7) : inner ℝ (x i) w = ‖x i‖ * inner ℝ (u i) w := by
      rw [← real_inner_smul_left,← hu.along i]
    rw [grad,inner_add_left,real_inner_smul_left,real_inner_smul_left,e 0,e 1]
    rw [inner_add_left] at hw
    linarith only [hw]
  have he := balanced ht hs h.geometry.2.1 hv
  have hx : inner ℝ (grad x) (x 0) = ‖x 0‖ * coupling x := by
    rw [grad,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,real_inner_comm (x 0) (x 1),coupling,payment]
    ring
  rw [hx,h.geometry.1,sq,mul_assoc,mul_assoc] at he
  exact mul_left_cancel₀ ha.ne' he

end

end QubitSettings.Seven.Census.Thirteen.SharedAxis
