import QubitMeasurements.Seven.RectangleChart

/-! Weighted frame identity for the actual ten triangles. The fourth additional row has one tilted coordinate and two body coordinates. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Omissions

def six (w : Fin 10 → ℝ) (y : Fin 7 → V3) :=
  twoCost (w 4) (w 0) (y 0) (y 3) (y 4) (y 5) (y 6) +
  twoCost (w 3) (w 5) (y 1) (y 3) (y 5) (y 6) (y 4) +
  twoCost (w 6) (w 8) (y 2) (y 3) (y 6) (y 4) (y 5)

def four (w : Fin 10 → ℝ) (y : Fin 7 → V3) :=
  w 1*‖y 0+y 2-y 5‖^2 + w 7*‖y 0+y 1-y 6‖^2 +
  w 9*‖y 0-y 2+y 4‖^2 + w 2*‖y 0+y 4-y 5‖^2

variable {x y : Fin 7 → V3} {w : Fin 10 → ℝ}

set_option maxHeartbeats 2200000 in
theorem Chart.identity (hi : Chart x w) (hy : Scaled y) :
    3*gramPair x y + 3*six w y + 3*four w y =
      4*S x + 3*Tb x + 10*(refs w+w 2) + 11*extra w := by
  simp [gramPair,Fin.sum_univ_succ]
  unfold six twoCost four S Tb refs extra
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,
    hy.a,hy.b,hy.c,hy.k,hy.l,hy.m,hy.n,
    real_inner_comm (x 0) (x 1),
    real_inner_comm (x 0) (x 2),
    real_inner_comm (x 0) (x 3),
    real_inner_comm (x 0) (x 4),
    real_inner_comm (x 0) (x 5),
    real_inner_comm (x 0) (x 6),
    real_inner_comm (x 1) (x 2),
    real_inner_comm (x 1) (x 3),
    real_inner_comm (x 1) (x 4),
    real_inner_comm (x 1) (x 5),
    real_inner_comm (x 1) (x 6),
    real_inner_comm (x 2) (x 3),
    real_inner_comm (x 2) (x 4),
    real_inner_comm (x 2) (x 5),
    real_inner_comm (x 2) (x 6),
    real_inner_comm (x 3) (x 4),
    real_inner_comm (x 3) (x 5),
    real_inner_comm (x 3) (x 6),
    real_inner_comm (x 4) (x 5),
    real_inner_comm (x 4) (x 6),
    real_inner_comm (x 5) (x 6)]
  simp only [real_inner_comm (y 0) (y 1),
    real_inner_comm (y 0) (y 2),
    real_inner_comm (y 0) (y 3),
    real_inner_comm (y 0) (y 4),
    real_inner_comm (y 0) (y 5),
    real_inner_comm (y 0) (y 6),
    real_inner_comm (y 1) (y 2),
    real_inner_comm (y 1) (y 3),
    real_inner_comm (y 1) (y 4),
    real_inner_comm (y 1) (y 5),
    real_inner_comm (y 1) (y 6),
    real_inner_comm (y 2) (y 3),
    real_inner_comm (y 2) (y 4),
    real_inner_comm (y 2) (y 5),
    real_inner_comm (y 2) (y 6),
    real_inner_comm (y 3) (y 4),
    real_inner_comm (y 3) (y 5),
    real_inner_comm (y 3) (y 6),
    real_inner_comm (y 4) (y 5),
    real_inner_comm (y 4) (y 6),
    real_inner_comm (y 5) (y 6)]
  simp only [hi.h01,hi.h02,hi.h03,hi.h04,hi.h05,hi.h06,hi.h12,hi.h13,hi.h14,hi.h15,hi.h16,hi.h23,hi.h24,hi.h25,hi.h26,hi.h34,hi.h35,hi.h36,hi.h45,hi.h46,hi.h56]
  ring

theorem Chart.upper (hi : Chart x w) :
    ∃ y, Scaled y ∧ (tiltedScore x)^2 + 3*(six w y+four w y) ≤
      4+3*extra w+4*w 2-‖common x‖^2 := by
  obtain ⟨y,hy,ht⟩ := scaled_frame x
  have hh := hi.trace
  unfold total at hh
  exact ⟨y,hy,by linarith only [ht,hi.identity hy,hh,hi.common_sq]⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
