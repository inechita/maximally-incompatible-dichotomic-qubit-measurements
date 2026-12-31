import QubitMeasurements.Seven.TenDoubleModel
import QubitMeasurements.Seven.TenDoubleSpan

/-! The four ordinary corners and the two orientations of the marked tilt. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

open Thirteen.A4 (row)
open Sparse (normal)
local notation "V" => EuclideanSpace ℝ (Fin 3)

noncomputable def Y (x : Fin 7 → V) := x 0+x 1
noncomputable def C (x : Fin 7 → V) := x 2+x 3
noncomputable def P (x : Fin 7 → V) := x 3-x 2

variable {x : Fin 7 → V} {S : Finset (Fin 64)}
set_option maxHeartbeats 2300000

theorem tight (he : Transport.Exact x S) (n : Fin 64) (hn : n ∈ S) :
    ‖row x n‖^2 = 1 := (sub_eq_zero.mp ((he n).mpr hn)).symm

theorem loose (hc : maxSignedSum x ≤ 1) (n : Fin 64) :
    ‖row x n‖^2 ≤ 1 := by
  have hp : ‖row x n‖ ≤ 1 := maxSignedSum_le_iff.mp hc _
  simpa using pow_le_pow_left₀ (norm_nonneg _) hp 2

structure Disk (x : Fin 7 → V) : Prop where
  yc : ⟪Y x,C x⟫ = 0
  yd : ⟪Y x,axis x⟫ = 0
  cd : ⟪C x,axis x⟫ = 0
  dn : 0 < ‖axis x‖
  cn : 0 < ‖C x‖
  rn : 0 < ‖centre x‖
  rad : ‖centre x‖^2 = ‖Y x‖^2 + ‖C x‖^2

theorem disk (he : Transport.Exact x S) (hp : ∀ i, 0 < ‖x i‖)
    (h : ∃ u s ξ μ, Reduced x u S 0 1 39 32 s ξ μ)
    (ht : Large x)
    (hg : (0 : Fin 64) ∈ S ∧ 7 ∈ S ∧ 24 ∈ S ∧ 31 ∈ S ∧ 32 ∈ S ∧ 39 ∈ S) :
    Disk x := by
  obtain ⟨u,s,ξ,μ,hr⟩ := h
  obtain ⟨t,hθ,_,_⟩ := ht
  obtain ⟨h0,h7,h24,h31,h32,h39⟩ := hg
  have h₁ := tight he 0 h0
  have h₂ := tight he 7 h7
  have h₃ := tight he 24 h24
  have h₄ := tight he 31 h31
  have h₅ := tight he 32 h32
  have h₆ := tight he 39 h39
  have e₁ : row x 0 = Y x+C x+axis x := by
    have z : Slack.word 0 = ![1,1,1,1,1,1,1] := by decide
    simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def]; abel
  have e₂ : row x 7 = Y x+C x-axis x := by
    have z : Slack.word 7 = ![1,1,1,1,-1,-1,-1] := by decide
    simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def]; abel
  have e₃ : row x 24 = Y x-C x+axis x := by
    have z : Slack.word 24 = ![1,1,-1,-1,1,1,1] := by decide
    simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def]; abel
  have e₄ : row x 31 = Y x-C x-axis x := by
    have z : Slack.word 31 = ![1,1,-1,-1,-1,-1,-1] := by decide
    simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def]; abel
  have hd : 0 < ‖axis x‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    have ho := (hr.root (hp 0)).1
    rw [chordSq,normal,normal,row32,row39,
      show Slack.word 32 0 = 1 by decide, show Slack.word 39 0 = 1 by decide, hzero] at ho
    simp at ho
  have hc : 0 < ‖C x‖ := by
    rw [C,hθ.side,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hθ.upper.le)]
    exact mul_pos (sub_pos.mpr hθ.upper) hθ.disk
  simp only [e₁,e₂,e₃,e₄,row32,row39,norm_add_sq_real,norm_sub_sq_real,
    inner_add_left,inner_sub_left] at h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨?_,?_,?_,hd,hc,hθ.disk,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem tilt1794 (h : Model site1794 x) (hd : Disk x) :
    Tilt (Y x) (C x) (axis x) (P x) (x 4) := by
  have he : Transport.Exact x S1794 := h.2.1
  have hh := h.2.2.1
  refine ⟨hd.yc,hd.yd,hd.cd,hh 4,hd.dn,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have ez : row x 24 = Y x-C x+axis x := by
      have z : Slack.word 24 = ![1,1,-1,-1,1,1,1] := by decide
      simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def]; abel
    rw [← ez]
    exact tight he 24 (by decide)
  · have ez : row x 16 = Y x+P x+axis x := by
      have z : Slack.word 16 = ![1,1,-1,1,1,1,1] := by decide
      simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def]; abel
    rw [← ez]
    exact tight he 16 (by decide)
  · have ez : row x 28 = Y x-C x+axis x-(2:ℝ) • x 4 := by
      have z : Slack.word 28 = ![1,1,-1,-1,-1,1,1] := by decide
      simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
    rw [← ez]
    exact tight he 28 (by decide)
  · have ez : row x 20 = Y x+P x+axis x-(2:ℝ) • x 4 := by
      have z : Slack.word 20 = ![1,1,-1,1,-1,1,1] := by decide
      simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
    rw [← ez]
    exact tight he 20 (by decide)
  · have ez : row x 4 = Y x+C x+axis x-(2:ℝ) • x 4 := by
      have z : Slack.word 4 = ![1,1,1,1,-1,1,1] := by decide
      simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
    rw [← ez]
    exact loose h.1 4
  · have ez : row x 27 = Y x-C x-axis x+(2:ℝ) • x 4 := by
      have z : Slack.word 27 = ![1,1,-1,-1,1,-1,-1] := by decide
      simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
    rw [← ez]
    exact loose h.1 27
  · have ez : row x 23 = Y x+P x-axis x := by
      have z : Slack.word 23 = ![1,1,-1,1,-1,-1,-1] := by decide
      simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def]; abel
    rw [← ez]
    exact loose h.1 23
  · have ez : row x 15 = Y x-P x-axis x := by
      have z : Slack.word 15 = ![1,1,1,-1,-1,-1,-1] := by decide
      simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def]; abel
    rw [← ez]
    exact loose h.1 15

theorem tilt2170 (h : Model site2170 x) (hd : Disk x) :
    Tilt (Y x) (-x 3 + -x 2) (-axis x) (P x) (-x 5) := by
  have he : Transport.Exact x S2170 := h.2.1
  have hh := h.2.2.1
  have e : -x 3 + -x 2 = -C x := by unfold C; abel
  rw [e]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [inner_neg_right,hd.yc,neg_zero]
  · rw [inner_neg_right,hd.yd,neg_zero]
  · rw [inner_neg_left,inner_neg_right,hd.cd,neg_zero,neg_zero]
  · rw [norm_neg]; exact hh 5
  · rw [norm_neg]; exact hd.dn
  · have ez : row x 7 = Y x-(-C x)+(-axis x) := by
      have z : Slack.word 7 = ![1,1,1,1,-1,-1,-1] := by decide
      simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def]; abel
    rw [← ez]
    exact tight he 7 (by decide)
  · have ez : row x 23 = Y x+P x+(-axis x) := by
      have z : Slack.word 23 = ![1,1,-1,1,-1,-1,-1] := by decide
      simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def]; abel
    rw [← ez]
    exact tight he 23 (by decide)
  · have ez : row x 5 = Y x-(-C x)+(-axis x)-(2:ℝ) • (-x 5) := by
      have z : Slack.word 5 = ![1,1,1,1,-1,1,-1] := by decide
      simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
    rw [← ez]
    exact tight he 5 (by decide)
  · have ez : row x 21 = Y x+P x+(-axis x)-(2:ℝ) • (-x 5) := by
      have z : Slack.word 21 = ![1,1,-1,1,-1,1,-1] := by decide
      simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
    rw [← ez]
    exact tight he 21 (by decide)
  · have ez : row x 29 = Y x+(-C x)+(-axis x)-(2:ℝ) • (-x 5) := by
      have z : Slack.word 29 = ![1,1,-1,-1,-1,1,-1] := by decide
      simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
    rw [← ez]
    exact loose h.1 29
  · have ez : row x 2 = Y x-(-C x)-(-axis x)+(2:ℝ) • (-x 5) := by
      have z : Slack.word 2 = ![1,1,1,1,1,-1,1] := by decide
      simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
    rw [← ez]
    exact loose h.1 2
  · have ez : row x 16 = Y x+P x-(-axis x) := by
      have z : Slack.word 16 = ![1,1,-1,1,1,1,1] := by decide
      simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def]; abel
    rw [← ez]
    exact loose h.1 16
  · have ez : row x 8 = Y x-P x-(-axis x) := by
      have z : Slack.word 8 = ![1,1,1,-1,1,1,1] := by decide
      simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def]; abel
    rw [← ez]
    exact loose h.1 8

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
