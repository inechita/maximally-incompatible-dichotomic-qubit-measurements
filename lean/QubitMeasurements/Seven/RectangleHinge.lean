import QubitMeasurements.Seven.RectangleTransport

/-! Polynomial stationarity tests. All products are kept undivided. The two exceptional columns have certified positive lengths. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

def overlap (w : Fin 10 → ℝ) := w 2+w 4+w 9
def spread (x : Fin 7 → V3) := ‖x 1‖*(‖x 0‖-‖x 1‖)
def lever (x : Fin 7 → V3) (w : Fin 10 → ℝ) :=
  (‖x 0‖*‖x 1‖-overlap w)*‖D x‖^2

structure Hinge (x : Fin 7 → V3) (w : Fin 10 → ℝ) : Prop where
  ordered : ‖x 1‖ < ‖x 0‖
  lower : w 0 < spread x
  upper : spread x ≤ 2*w 0
  marked : w 7 < w 5
  cone : ‖x 0‖^2*w 0 ≤ lever x w
  length : lever x w * (spread x - w 0) = ‖x 0‖^2*(w 0)^2
  projection : overlap w * (w 5-w 7)*‖D x‖^2 =
    ‖x 0‖*(‖x 0‖-‖x 1‖)*w 7*‖D x‖^2 + ‖x 0‖^2*w 0*(‖x 2‖^2+w 5+w 7)

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.hinge (h : Input x w) (ho : normSum x = R 7) : Hinge x w := by
  obtain ⟨l,m,b⟩ := h.balance ho
  obtain ⟨_,hab,hl,hu,ht⟩ := h.separation b
  obtain ⟨he,hf,hg⟩ := h.prices b
  have pd := congrArg (fun v => inner ℝ (D x) v) b.equation
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at pd
  rw [real_inner_comm (x 0),real_inner_comm (x 1),real_inner_comm (N x),
    h.project.ad,h.project.bd,h.project.orth] at pd
  have hm : m*‖D x‖^2 = ‖x 0‖*w 0 := by linarith only [pd]
  have hx : lever x w = l*‖x 0‖*‖D x‖^2 := by
    unfold lever overlap
    rw [← he]
    ring
  refine ⟨hab,hl,hu,ht,?_,?_,?_⟩
  · rw [hx]
    linarith only [mul_le_mul_of_nonneg_right b.order
      (mul_nonneg (norm_nonneg (x 0)) (sq_nonneg ‖D x‖)),
      congrArg (fun t => ‖x 0‖*t) hm]
  · rw [hx]
    unfold spread
    linarith only [congrArg (fun t => t*‖x 0‖*‖D x‖^2) hf,
      congrArg (fun t => t*‖x 0‖*w 0) hm]
  · unfold overlap
    rw [← he]
    linarith only [congrArg (fun t => t*‖x 0‖*‖D x‖^2) hg,
      congrArg (fun t => t*‖x 0‖*(‖x 2‖^2+w 5+w 7)) hm]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
