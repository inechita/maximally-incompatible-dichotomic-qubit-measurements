import QubitMeasurements.Seven.TenHexCoupled

/-! Project onto the right merged direction H and its transverse
J−N. The plane relations then remove the mixed product of J and H.
This gives a balance law on the same frame as the two edge equations. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3200000

theorem Plane.polarized {A J N H : V} (h : Plane A J N H) (X : V) :
    ‖J-N‖^2*‖H‖^2*inner ℝ J X =
      ‖J-N‖^2*inner ℝ H J*inner ℝ H X + ‖H‖^2*inner ℝ (J-N) J*inner ℝ (J-N) X := by
  have hp := h.right.gram (J+X)
  rw [norm_add_sq_real,inner_add_right,inner_add_right,inner_add_right,
    real_inner_comm J A,h.left.yd] at hp
  apply mul_left_cancel₀ (pow_ne_zero 2 h.axis.ne')
  have hj := h.right.gram J
  rw [real_inner_comm J A,h.left.yd] at hj
  linarith only [hp,hj,h.right.gram X]

theorem Plane.horizontal {A J N H : V} (h : Plane A J N H) (X : V) (hh : 0 < ‖H‖) :
    (radial A ^ 2-‖H‖^2)*‖H‖*radial A*inner ℝ J X +
      (radial A ^ 2-‖H‖^2)*‖J‖*‖N‖*inner ℝ H X =
      ‖H‖*‖J‖*(radial A*‖J‖+‖N‖*‖H‖)*inner ℝ (J-N) X := by
  have he : ‖J-N‖^2 = radial A ^ 2-‖H‖^2 := by
    linarith only [h.right.rad,h.radius.2]
  have hm : radial A * inner ℝ J N = -(‖J‖*‖N‖*‖H‖) := by
    rw [norm_sub_sq_real] at he
    linarith only [h.relation,congrArg (fun x : ℝ => radial A*x) he]
  have hp := h.polarized X
  rw [he,real_inner_comm J H,h.entry.1,inner_sub_left,real_inner_self_eq_norm_sq,
    real_inner_comm J N] at hp
  apply mul_left_cancel₀ hh.ne'
  linear_combination (radial A)*hp +
    ((radial A ^ 2-‖H‖^2)*inner ℝ H X - ‖H‖^2*inner ℝ (J-N) X)*hm

/-- The signed projected contact balance, with no prices yet. -/
def Balanced {z : ℝ} (b : Frame z) : Prop :=
  (b.K^2-b.h^2)*b.h*b.K*b.g^2*b.left.q*b.right.q =
    (b.g^2+b.left.α^2-b.left.β^2) *
      ((b.K^2-b.h^2)*b.g*b.z*(2*b.right.α^2+b.a*b.right.q) +
        b.K*b.g*(b.h*b.g+b.K*b.z)*b.right.v)

variable {x : Fin 7 → V} {L M : V}

theorem Ready.balance (h : Ready x 7 false L M) (w : Live x S748) :
    Balanced h.frame := by
  have e := h.plane.horizontal (x 5) h.frame.right.gpos
  have ej := h.left_edge w
  rw [(edges748 w).2] at ej
  have eh : 2*inner ℝ (x 5+x 6) (x 5) =
      2*‖x 5‖^2+‖x 0‖*height (x 0) (x 5-x 6)+h.frame.right.v := by
    have hv : ‖x 5‖^2+‖x 6‖^2+‖x 0‖*height (x 0) (x 5-x 6)+h.frame.right.v =
        ‖x 5+x 6‖^2 := h.frame.right.single
    rw [norm_add_sq_real] at hv
    rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (x 5) (x 6)]
    linarith only [hv]
  have en : 2*inner ℝ ((x 1+x 2)-(x 3+x 4)) (x 5) = -h.frame.right.v := by
    rw [h.right_edge w,inner_sub_left,inner_add_left (x 3) (x 4),(edges748 w).2]
    ring
  change (radial (x 0)^2-‖x 5+x 6‖^2)*‖x 5+x 6‖*radial (x 0)*‖x 1+x 2‖^2 *
      height (x 0) (x 1-x 2)*height (x 0) (x 5-x 6) =
    (‖x 1+x 2‖^2+‖x 1‖^2-‖x 2‖^2) *
      ((radial (x 0)^2-‖x 5+x 6‖^2)*‖x 1+x 2‖*‖x 3+x 4‖ *
        (2*‖x 5‖^2+‖x 0‖*height (x 0) (x 5-x 6)) +
      radial (x 0)*‖x 1+x 2‖*(‖x 5+x 6‖*‖x 1+x 2‖+radial (x 0)*‖x 3+x 4‖)*h.frame.right.v)
  linear_combination
    ((radial (x 0)^2-‖x 5+x 6‖^2)*‖x 5+x 6‖*radial (x 0))*ej - (2*(‖x 1+x 2‖^2+‖x 1‖^2-‖x 2‖^2))*e +
    ((radial (x 0)^2-‖x 5+x 6‖^2)*‖x 1+x 2‖*‖x 3+x 4‖*(‖x 1+x 2‖^2+‖x 1‖^2-‖x 2‖^2))*eh -
    (‖x 5+x 6‖*‖x 1+x 2‖*(radial (x 0)*‖x 1+x 2‖+‖x 3+x 4‖*‖x 5+x 6‖)*(‖x 1+x 2‖^2+‖x 1‖^2-‖x 2‖^2))*en

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
