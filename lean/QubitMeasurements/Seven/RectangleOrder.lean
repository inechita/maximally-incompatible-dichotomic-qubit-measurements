import QubitMeasurements.Seven.RectangleStationary

/-! Consequences of stationarity with strict k. In particular the exceptional lengths cannot tie, and the D₁ prices are strictly ordered. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ} {l m : ℝ}

theorem Input.prices (h : Input x w) (b : Balance x l m) :
    ‖x 0‖*(‖x 1‖-l) = w 2+w 4+w 9 ∧
    l*‖x 1‖*(‖x 0‖-‖x 1‖) = (l+m)*w 0 ∧
    (‖x 1‖-l)*(w 5-w 7) = (‖x 0‖-‖x 1‖)*w 7 + m*(‖x 2‖^2+w 5+w 7) := by
  have g := h.gram
  have p := h.project
  have proj (i : Fin 7) :
      ‖x 1‖*inner ℝ (x i) (x 0) + ‖x 0‖*inner ℝ (x i) (x 1) =
      l*inner ℝ (x i) (N x) + m*inner ℝ (x i) (D x) := by
    simpa only [inner_add_right,real_inner_smul_right] using
      congrArg (fun y => inner ℝ (x i) y) b.equation
  have a0 := proj 0
  have a1 := proj 1
  have a2 := proj 2
  rw [real_inner_self_eq_norm_sq,g.g01,p.an,p.ad] at a0
  rw [real_inner_comm (x 0),real_inner_self_eq_norm_sq,g.g01,p.bn,p.bd] at a1
  rw [real_inner_comm (x 0),real_inner_comm (x 1),g.g02,g.g12,p.dn,p.dd] at a2
  have he : ‖x 0‖*(‖x 1‖-l) = w 2+w 4+w 9 := by
    apply mul_left_cancel₀ h.nondegenerate.1.ne'
    linarith only [a0]
  refine ⟨he,?_,?_⟩
  · linarith only [a1,congrArg (fun z => ‖x 1‖*z) he]
  · linarith only [a2]

theorem Input.separation (h : Input x w) (b : Balance x l m) :
    l < ‖x 1‖ ∧ ‖x 1‖ < ‖x 0‖ ∧
    w 0 < ‖x 1‖*(‖x 0‖-‖x 1‖) ∧ ‖x 1‖*(‖x 0‖-‖x 1‖) ≤ 2*w 0 ∧
    w 7 < w 5 := by
  obtain ⟨ha,hb,_⟩ := h.nondegenerate
  obtain ⟨hu,_,hr,ht,_,hs⟩ := h.positive
  obtain ⟨he,hf,hg⟩ := h.prices b
  have hm := b.positive
  have hl := hm.trans_le b.order
  have hp : 0 < ‖x 1‖-l := pos_of_mul_pos_right
    (by rw [he]; exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (h.pos 2) hr) (h.pos 9)) ha.le
  have hk : w 0 < ‖x 1‖*(‖x 0‖-‖x 1‖) := by
    apply lt_of_mul_lt_mul_left _ hl.le
    linarith only [hf,mul_pos hm hu]
  have hd := pos_of_mul_pos_right (hu.trans hk) hb.le
  refine ⟨sub_pos.mp hp,sub_pos.mp hd,hk,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hl
    linarith only [hf,mul_le_mul_of_nonneg_right b.order hu.le]
  · have hx := add_pos (mul_pos hd hs) (mul_pos hm
      (add_pos (add_pos_of_nonneg_of_pos (sq_nonneg ‖x 2‖) ht) hs))
    exact sub_pos.mp (pos_of_mul_pos_right (by rw [hg]; exact hx) hp.le)

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
