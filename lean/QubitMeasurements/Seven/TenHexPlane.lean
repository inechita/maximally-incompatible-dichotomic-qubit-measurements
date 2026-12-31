import QubitMeasurements.Seven.TenHexagon
import QubitMeasurements.Seven.SixPlane
import QubitMeasurements.Seven.DoubleGram

/-! The planar Gram equation in cap units. The missing all-positive
word fixes the sign of the common off-diagonal entry strictly. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Thirteen.Doubled (Tri)
open Thirteen.SixContacts (Planar)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2000000

noncomputable def radial (A : V) : ℝ := Real.sqrt (1-‖A‖^2)

structure Plane (A J N H : V) : Prop where
  axis : 0 < ‖A‖
  left : Tri J (N-H) A
  marked : Tri N (J-H) A
  right : Tri H (J-N) A
  omitted : ‖J+N+H+A‖^2 < 1

variable {A J N H : V}

theorem Plane.entry (h : Plane A J N H) :
    inner ℝ J H = inner ℝ J N ∧ inner ℝ N H = inner ℝ J N ∧ inner ℝ J N < 0 := by
  have hj := h.left.yc
  have hn := h.marked.yc
  rw [inner_sub_right] at hj
  rw [inner_sub_right,real_inner_comm J N] at hn
  have hr := h.right.rad
  rw [norm_sub_sq_real] at hr
  have ht := h.omitted
  simp only [norm_add_sq_real,inner_add_left,h.left.yd,h.marked.yd,h.right.yd] at ht
  exact ⟨by linarith only [hj],by linarith only [hn],by linarith only [hr,ht,hj,hn]⟩

theorem Plane.midpoints (h : Plane A J N H) :
    0 < ‖N-H‖^2 ∧ 0 < ‖J-H‖^2 ∧ 0 < ‖J-N‖^2 := by
  obtain ⟨hl,hr,hn⟩ := h.entry
  simp only [norm_sub_sq_real,hl,hr]
  exact ⟨by linarith only [hn,sq_nonneg ‖N‖,sq_nonneg ‖H‖],
    by linarith only [hn,sq_nonneg ‖J‖,sq_nonneg ‖H‖],
    by linarith only [hn,sq_nonneg ‖J‖,sq_nonneg ‖N‖]⟩

theorem Plane.radius (h : Plane A J N H) :
    0 < radial A ∧ (radial A)^2 + ‖A‖^2 = 1 := by
  have hp : 0 < 1-‖A‖^2 := by
    linarith only [h.left.rad,h.midpoints.1,sq_nonneg ‖J‖]
  unfold radial
  exact ⟨Real.sqrt_pos.mpr hp,by rw [Real.sq_sqrt hp.le]; ring⟩

theorem Plane.relation (h : Plane A J N H) :
    radial A * (‖J‖^2 + ‖N‖^2 + ‖H‖^2 - (radial A)^2) + 2*‖J‖*‖N‖*‖H‖ = 0 := by
  obtain ⟨hl,hr,hn⟩ := h.entry
  have rad := h.right.rad
  have geom : Planar J N (-H) A := by
    refine ⟨h.left.yd,h.marked.yd,?_,?_,?_,hn.le,?_⟩
    · rw [inner_neg_left,h.right.yd,neg_zero]
    · rw [inner_neg_right,hl]
    · rw [inner_neg_right,hr]
    · rw [norm_neg]
      linarith only [rad]
  obtain ⟨hK,hK2⟩ := h.radius
  have he := geom.det h.axis
  rw [show 1-‖A‖^2 = (radial A)^2 by linarith only [hK2],
    show ‖J-N‖^2 = (radial A)^2-‖H‖^2 by linarith only [hK2,rad]] at he
  have eq : radial A * (-inner ℝ J N) = ‖J‖*‖N‖*‖H‖ := by
    have ht : 0 ≤ -inner ℝ J N := neg_nonneg.mpr hn.le
    exact (sq_eq_sq₀ (mul_nonneg hK.le ht) (by positivity)).mp (by linarith only [he])
  rw [norm_sub_sq_real] at rad
  have hs : ‖J‖^2 + ‖N‖^2 + ‖H‖^2 - (radial A)^2 = 2 * inner ℝ J N := by
    linarith only [rad,hK2]
  rw [hs]
  linarith only [eq]

theorem reversed {Y C : V} (t : Tri Y C A) : Tri Y (-C) A := by
  refine ⟨?_,t.yd,?_,?_⟩
  · rw [inner_neg_right,t.yc,neg_zero]
  · rw [inner_neg_left,t.cd,neg_zero]
  · rw [norm_neg]
    exact t.rad

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
