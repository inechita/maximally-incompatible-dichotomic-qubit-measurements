import QubitMeasurements.Seven.TenHexSeam

/-! Three edges of the 748 chart are parallel with identical increments.
The other endpoint of each edge is an actual contact. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement
open Thirteen.A4 (row)
open Sparse (normal)
open Thirteen.Doubled (Tri)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2600000

theorem shift_cost {y d : V} (hy : ‖y‖^2 = 1) (hd : ‖y + (2 : ℝ) • d‖^2 = 1) :
    inner ℝ y d = -‖d‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hd
  linarith only [hy,hd]

theorem value17 (x : Fin 7 → V) :
    row x 17 = (x 1-x 2)+(x 3+x 4)+(x 5-x 6)+x 0 := by
  have h : Slack.word 17 = ![1,1,-1,1,1,1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

variable {x u : Fin 7 → V} {L M : V} {s ξ μ : ℝ}

theorem edges748 (w : Live x S748) :
    inner ℝ (x 1) (x 5) = 0 ∧ inner ℝ (x 4) (x 5) = inner ℝ (x 1+x 2) (x 5) := by
  have step (i j : Fin 64) (hi : i ∈ S748) (hj : j ∈ S748)
      (he : row x i + (2 : ℝ) • x 5 = row x j) : inner ℝ (row x i) (x 5) = -‖x 5‖^2 :=
    shift_cost (w.edge hi) (by rw [he]; exact w.edge hj)
  have h₁ := step 7 5 (by decide) (by decide) (by rw [value7,value5]; module)
  have h₂ := step 19 17 (by decide) (by decide) (by rw [value19,value17]; module)
  have h₃ := step 51 49 (by decide) (by decide) (by rw [value51,value49]; module)
  simp only [value7,value19,value51,inner_add_left,inner_sub_left,inner_neg_left] at h₁ h₂ h₃
  rw [inner_add_left (x 1) (x 2)]
  constructor <;> linarith only [h₁,h₂,h₃]

theorem polarize_flat {J C A D X : V} (t : Tri J C A)
    (hc : 0 < ‖C‖^2) (hf : inner ℝ C D = 0) :
    ‖A‖^2*‖J‖^2*inner ℝ D X =
      ‖A‖^2*inner ℝ J D*inner ℝ J X + ‖J‖^2*inner ℝ A D*inner ℝ A X := by
  have hp := t.gram (D+X)
  rw [norm_add_sq_real,inner_add_right,inner_add_right,inner_add_right,hf] at hp
  apply mul_left_cancel₀ hc.ne'
  have hd := t.gram D
  rw [hf] at hd
  linarith only [hp,hd,t.gram X]

theorem Ready.left_edge (h : Ready x 7 false L M) (w : Live x S748) :
    2*(‖x 1+x 2‖^2+‖x 1‖^2-‖x 2‖^2)*inner ℝ (x 4) (x 5) =
      -(‖x 1+x 2‖^2)*height (x 0) (x 1-x 2)*height (x 0) (x 5-x 6) := by
  obtain ⟨hx,hy⟩ := edges748 w
  have hc : 0 < ‖L‖^2 := by
    linarith only [h.triL.rad,h.plane.left.rad,h.plane.midpoints.1]
  have hf : inner ℝ L (x 1-x 2) = 0 := h.left_status
  have hp := polarize_flat (X := x 5) h.triL hc hf
  have he : inner ℝ (x 1-x 2) (x 5) = -inner ℝ (x 1+x 2) (x 5) := by
    rw [inner_sub_left,inner_add_left,hx]
    ring
  have hprod : inner ℝ (x 1+x 2) (x 1-x 2) = ‖x 1‖^2-‖x 2‖^2 := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm (x 1) (x 2)]
    ring
  have hu : inner ℝ (x 0) (x 5) = ‖x 0‖ * height (x 0) (x 5-x 6) / 2 := by
    rw [real_inner_comm (x 5) (x 0),← height_eq _ (h.pos 0),inner_sub_left]
    have ha := h.plane.right.yd
    rw [inner_add_left] at ha
    linarith only [ha]
  rw [hu,real_inner_comm (x 1-x 2) (x 0),height_eq _ (h.pos 0),he,hprod] at hp
  rw [hy]
  apply mul_left_cancel₀ (pow_ne_zero 2 (h.pos 0).ne')
  linarith only [hp]

theorem Ready.right_edge (h : Ready x 7 false L M) (w : Live x S748) :
    h.frame.right.v = 2*inner ℝ (x 3) (x 5) := by
  have he : inner ℝ (-((x 1+x 2)-(x 3+x 4))) (x 5+x 6) = 0 := by
    rw [inner_neg_left,real_inner_comm (x 5+x 6) _,h.plane.right.yc,neg_zero]
  change inner ℝ (-((x 1+x 2)-(x 3+x 4))) (x 5-x 6) = _
  rw [inner_add_right] at he
  have hp : inner ℝ (-((x 1+x 2)-(x 3+x 4))) (x 5) = inner ℝ (x 3) (x 5) := by
    rw [inner_neg_left,inner_sub_left,inner_add_left (x 3) (x 4), (edges748 w).2]
    ring
  rw [inner_sub_right]
  linarith only [he,hp]

theorem forced748 (w : Live x S748) (hr : Reduced x u S748 3 4 7 5 s ξ μ) :
    2*μ*inner ℝ (x 3) (x 5) = ‖x 3‖*(s-ξ*‖x 3‖) ∧
    -2*μ*inner ℝ (x 4) (x 5) = ‖x 4‖*(s-ξ*‖x 4‖) := by
  have hn : ‖normal x 3 7‖^2 = 1 := by
    rw [normal,norm_units_zsmul]
    exact w.edge (by decide)
  have h₁ := shift_cost (d := -(x 3)) hn (by
    rw [show normal x 3 7 + (2 : ℝ) • -(x 3) = row x 15 by rw [oriented7,value15]; module]
    exact w.edge (by decide))
  have h₂ := shift_cost (d := x 4) hn (by
    rw [show normal x 3 7 + (2 : ℝ) • x 4 = row x 3 by rw [oriented7,value3]; module]
    exact w.edge (by decide))
  rw [inner_neg_right,norm_neg] at h₁
  have hs := hr.sq
  rw [norm_sub_sq_real,hr.dirs.unit,hr.dirs.unit] at hs
  have g₁ : inner ℝ (u 3-u 4) (x 3) = ‖x 3‖*s := by
    conv_lhs => rw [hr.dirs.along 3]
    rw [real_inner_smul_right,inner_sub_left,real_inner_self_eq_norm_sq,
      hr.dirs.unit,real_inner_comm (u 3) (u 4)]
    congr 1
    linarith only [hs]
  have g₂ : inner ℝ (u 3-u 4) (x 4) = ‖x 4‖*(-s) := by
    conv_lhs => rw [hr.dirs.along 4]
    rw [real_inner_smul_right,inner_sub_left,real_inner_self_eq_norm_sq,hr.dirs.unit]
    congr 1
    linarith only [hs]
  rw [hr.prices.move,chord748,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_comm (x 3) (x 5)] at g₁
  rw [hr.prices.move,chord748,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_comm (x 4) (x 5)] at g₂
  exact ⟨by linarith only [g₁,congrArg (fun r : ℝ => ξ*r) h₁],
    by linarith only [g₂,congrArg (fun r : ℝ => ξ*r) h₂]⟩

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
