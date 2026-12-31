import QubitMeasurements.Seven.TenDoublePrice

/-! Double flips fix the direction of x₀−x₁ and the entire angular gain. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

open Thirteen.A4 (row)
open Thirteen.CrossPair (unit_cost)
open Sparse (normal)

local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 1400000

noncomputable def centre (x : Fin 7 → V) : V := (x 0 - x 1) + (x 2 + x 3)
noncomputable def axis (x : Fin 7 → V) : V := x 4 + x 5 + x 6

theorem row39 (x : Fin 7 → V) : row x 39 = centre x - axis x := by
  have h : Slack.word 39 = ![1,-1,1,1,-1,-1,-1] := by decide
  simp [centre,axis,row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem row32 (x : Fin 7 → V) : row x 32 = centre x + axis x := by
  have h : Slack.word 32 = ![1,-1,1,1,1,1,1] := by decide
  simp [centre,axis,row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

variable {x u : Fin 7 → V} {S : Finset (Fin 64)} {s ξ μ : ℝ}

theorem parallel (h : Reduced x u S 0 1 39 32 s ξ μ)
    (hi : Active S 32 0) (hj : Active S 32 1) :
    x 0 - x 1 = s • centre x := by
  obtain ⟨he,hp⟩ := h.double hi hj
  have hv : u 0 - u 1 = ξ • centre x := by
    have l : normal x 0 39 = centre x - axis x := by
      rw [normal, row39, show Slack.word 39 0 = 1 by decide, one_smul]
    have r : normal x 0 32 = centre x + axis x := by
      rw [normal, row32, show Slack.word 32 0 = 1 by decide, one_smul]
    rw [h.prices.move,l,r,hp]
    module
  calc
    x 0 - x 1 = ‖x 0‖ • (u 0-u 1) := by
      rw [smul_sub,← h.dirs.along 0,he,← h.dirs.along 1]
    _ = _ := by rw [hv,smul_smul,mul_comm,h.left.2.mp hi]

theorem facing (h : Reduced x u S 0 1 39 32 s ξ μ)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x S)
    (hp : ∀ i, 0 < ‖x i‖) (h₁ : (39 : Fin 64) ∈ S) (h₂ : (32 : Fin 64) ∈ S) :
    0 < ⟪centre x,x 2 + x 3⟫ := by
  have H (i : Fin 7) (p : Slack.word 39 i = 1) (q : Slack.word 32 i = 1) :
      0 < ⟪centre x,x i⟫ := by
    have f := unit_cost h.dirs hc he h₁ (hp i)
    have g := unit_cost h.dirs hc he h₂ (hp i)
    rw [p,one_smul,row39,inner_sub_left] at f
    rw [q,one_smul,row32,inner_add_left] at g
    have hi : ⟪centre x,x i⟫ = ‖x i‖ * ⟪centre x,u i⟫ := by
      rw [← real_inner_smul_right,← h.dirs.along i]
    rw [hi]
    exact mul_pos (hp i) (by linarith only [hp i,f,g])
  rw [inner_add_right]
  exact add_pos (H 2 (by decide) (by decide)) (H 3 (by decide) (by decide))

structure Angle (x : Fin 7 → V) (s : ℝ) : Prop where
  equi : ‖x 0‖ = ‖x 1‖
  pos : 0 < s
  upper : s < 1
  disk : 0 < ‖centre x‖
  dir : x 0 - x 1 = s • centre x
  side : x 2 + x 3 = (1-s) • centre x
  height : (‖x 0‖+‖x 1‖)^2 = 2*s*‖centre x‖^2
  base : ‖x 0+x 1‖^2 = (‖x 0‖+‖x 1‖)^2 - s^2 * ‖centre x‖^2

theorem angle (h : Reduced x u S 0 1 39 32 s ξ μ)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x S)
    (hp : ∀ i, 0 < ‖x i‖) (h₁ : (39 : Fin 64) ∈ S) (h₂ : (32 : Fin 64) ∈ S)
    (hi : Active S 32 0) (hj : Active S 32 1) : Angle x s := by
  have hp' : 0 < ξ := (add_pos (hp 0) (hp 1)).trans h.prices.strict
  have hs : 0 < s := (mul_pos hp' (hp 0)).trans_eq (h.left.2.mp hi)
  have hZ := parallel h hi hj
  have hC : x 2 + x 3 = (1-s) • centre x := by
    rw [sub_smul,one_smul,← hZ]
    unfold centre
    abel
  have hface := facing h hc he hp h₁ h₂
  rw [hC,real_inner_smul_right,real_inner_self_eq_norm_sq] at hface
  have hu := pos_of_mul_pos_left hface (sq_nonneg _)
  have hr := pos_of_mul_pos_right hface hu.le
  have eq := (h.double hi hj).1
  have hq : ‖x 0 - x 1‖^2 = s^2 * ‖centre x‖^2 := by
    rw [hZ,norm_smul,Real.norm_of_nonneg hs.le,mul_pow]
  have hq' : ‖x 0 - x 1‖^2 = ‖x 0‖^2 * (2*s) := by
    have hv : x 0 - x 1 = ‖x 0‖ • (u 0-u 1) := by
      rw [smul_sub,← h.dirs.along 0,eq,← h.dirs.along 1]
    rw [hv,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_pow,h.sq]
  refine ⟨eq,hs,sub_pos.mp hu, norm_pos_iff.mpr (norm_ne_zero_iff.mp (sq_pos_iff.mp hr)),hZ,hC,?_,?_⟩
  · apply mul_left_cancel₀ hs.ne'
    rw [← eq]
    linarith only [hq,hq']
  · rw [norm_sub_sq_real] at hq
    rw [← eq] at hq
    rw [norm_add_sq_real,← eq]
    linarith only [hq]

theorem Angle.gain (h : Angle x s) :
    (‖x 0‖ + ‖x 1‖)^2 = 2*‖centre x‖*(‖centre x‖-‖x 2+x 3‖) := by
  rw [h.height,h.side,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h.upper.le)]
  ring

theorem Angle.cut (h : Angle x s) (hp : ∀ i, 0 < ‖x i‖)
    (hc : maxSignedSum x ≤ 1) (hl : benchmark ≤ normSum x) :
    1469/10000 < s ∧ 5217/10000*‖centre x‖ < ‖x 0+x 1‖ :=
  scalar (norm_nonneg _) (add_pos (hp 0) (hp 1)) h.disk.le h.height h.base h.upper.le
    (price_gap hc hl)

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
