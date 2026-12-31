import QubitMeasurements.Seven.RectangleVariation

/-! Strict missing signs rule out singular exceptional columns. The center and the hinge are orthogonal. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

structure Projection (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  an : inner ℝ (x 0) (N x) = ‖x 0‖^2
  bn : inner ℝ (x 1) (N x) = ‖x 1‖^2 + w 0
  ad : inner ℝ (x 0) (D x) = 0
  bd : inner ℝ (x 1) (D x) = w 0
  dn : inner ℝ (x 2) (N x) = w 5-w 7
  dd : inner ℝ (x 2) (D x) = ‖x 2‖^2+w 5+w 7
  orth : inner ℝ (N x) (D x) = 0
  radius : ‖N x‖^2 + ‖D x‖^2 = 1

theorem Input.project (h : Input x w) : Projection x w := by
  have g := h.gram
  obtain ⟨hp,hm⟩ := poles h.pattern
  rw [norm_add_sq_real] at hp
  rw [norm_sub_sq_real] at hm
  constructor
  · rw [N,inner_add_right,inner_add_right,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,g.g01,g.g04,g.g05,g.g06]
    ring
  · rw [N,inner_add_right,inner_add_right,inner_add_right,inner_add_right,
      real_inner_self_eq_norm_sq,real_inner_comm (x 0),g.g01,g.g14,g.g15,g.g16]
    ring
  · rw [D,inner_add_right,g.g02,g.g03,add_neg_cancel]
  · rw [D,inner_add_right,g.g12,g.g13]
    ring
  · rw [N,inner_add_right,inner_add_right,inner_add_right,inner_add_right,
      real_inner_comm (x 0),real_inner_comm (x 1),g.g02,g.g12,g.g24,g.g25,g.g26]
    ring
  · rw [D,inner_add_right,real_inner_self_eq_norm_sq,g.g23]
    ring
  · linarith only [hp,hm]
  · linarith only [hp,hm]

theorem Input.nondegenerate (h : Input x w) :
    0 < ‖x 0‖ ∧ 0 < ‖x 1‖ ∧ 0 < ‖N x‖^2 ∧ 0 < ‖D x‖ := by
  have g := h.gram
  have p := h.project
  obtain ⟨hu,_,_,ht,_,_⟩ := h.positive
  have ha : 0 < ‖x 0‖ := norm_pos_iff.mpr fun hz => ht.ne' (by
    rw [← g.g02,hz,inner_zero_left])
  have hb : 0 < ‖x 1‖ := norm_pos_iff.mpr fun hz => hu.ne' (by
    rw [← p.bd,hz,inner_zero_left])
  have hn : 0 < ‖N x‖ := norm_pos_iff.mpr fun hz => (pow_pos ha 2).ne' (by
    rw [← p.an,hz,inner_zero_right])
  exact ⟨ha,hb,pow_pos hn 2,norm_pos_iff.mpr fun hz => hu.ne' (by
    rw [← p.bd,hz,inner_zero_right])⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
