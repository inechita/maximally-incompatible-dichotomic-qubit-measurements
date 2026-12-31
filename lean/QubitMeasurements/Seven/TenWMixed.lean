import QubitMeasurements.Seven.TenWProject

/-! The two singly flipped marks fix the signed mixed costs. The
unflipped mixed corner lies on opposite sides in the two masks. -/
open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail

open Thirteen.A4 (row)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2700000

theorem opposite_mark {A B D F L M : V} (k : Tilt A B D F L)
    (hm : ‖A+B-D‖^2 = 1)
    (h₂ : ‖A+B-D+(2:ℝ) • M‖^2 = 1)
    (h₄ : ‖A+F-D+(2:ℝ) • M‖^2 = 1) :
    ⟪F,M⟫ = ⟪B,M⟫+⟪D,F⟫ := by
  have ht : ‖A+F+D‖^2-‖A+F-D‖^2 = 4*⟪D,F⟫ := by
    rw [norm_add_sq_real (A+F) D,norm_sub_sq_real,inner_add_left,k.ad,real_inner_comm D F]
    ring
  rw [norm_add_sq_real (A+B-D),hm,real_inner_smul_right,inner_sub_left,inner_add_left] at h₂
  rw [norm_add_sq_real (A+F-D),real_inner_smul_right,inner_sub_left,inner_add_left] at h₄
  linarith only [k.mixed,ht,h₂,h₄]

variable {x : Fin 7 → V} {d : Site}

theorem oriented (hd : d = site1794 ∨ d = site2170) (h : Model d x) (hs : Sector x) :
    (d = site1794 ∧ 0 < ⟪axis x,P x⟫ ∧
      ⟪P x,x 4⟫ = -⟪C x,x 4⟫ ∧ ⟪P x,x 5⟫ = ⟪C x,x 5⟫+⟪axis x,P x⟫) ∨
    (d = site2170 ∧ ⟪axis x,P x⟫ < 0 ∧
      ⟪P x,x 4⟫ = -⟪C x,x 4⟫+⟪axis x,P x⟫ ∧ ⟪P x,x 5⟫ = ⟪C x,x 5⟫) := by
  rcases hd with rfl|rfl
  · have he : Transport.Exact x S1794 := h.2.1
    have k := tilt1794 h hs.disk
    refine Or.inl ⟨rfl,reverse1794 h hs.disk,k.contacts.2.2.2.2.2.2,
      opposite_mark k ?_ ?_ ?_⟩
    · have e : Y x+C x-axis x = row x 7 := by
        have z : Slack.word 7 = ![1,1,1,1,-1,-1,-1] := by decide
        simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def]; abel
      rw [e]
      exact tight he 7 (by decide)
    · have e : Y x+C x-axis x+(2:ℝ) • x 5 = row x 5 := by
        have z : Slack.word 5 = ![1,1,1,1,-1,1,-1] := by decide
        simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
      rw [e]
      exact tight he 5 (by decide)
    · have e : Y x+P x-axis x+(2:ℝ) • x 5 = row x 21 := by
        have z : Slack.word 21 = ![1,1,-1,1,-1,1,-1] := by decide
        simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
      rw [e]
      exact tight he 21 (by decide)
  · have he : Transport.Exact x S2170 := h.2.1
    have k := tilt2170 h hs.disk
    rw [show -x 3 + -x 2 = -C x by unfold C; abel] at k
    have ht := reverse2170 h hs.disk
    rw [inner_neg_left] at ht
    have h₁ : Y x+(-C x)-(-axis x) = row x 24 := by
      have z : Slack.word 24 = ![1,1,-1,-1,1,1,1] := by decide
      simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def]; abel
    have h₂ : Y x+(-C x)-(-axis x)+(2:ℝ) • (-x 4) = row x 28 := by
      have z : Slack.word 28 = ![1,1,-1,-1,-1,1,1] := by decide
      simp [row,z,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
    have h₃ : Y x+P x-(-axis x)+(2:ℝ) • (-x 4) = row x 20 := by
      have z : Slack.word 20 = ![1,1,-1,1,-1,1,1] := by decide
      simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]; abel
    have ha := opposite_mark (M := -(x 4)) k (by rw [h₁]; exact tight he 24 (by decide))
      (by rw [h₂]; exact tight he 28 (by decide)) (by rw [h₃]; exact tight he 20 (by decide))
    have hb := k.contacts.2.2.2.2.2.2
    simp only [inner_neg_left,inner_neg_right] at ha hb
    exact Or.inr ⟨rfl,neg_pos.mp ht,by linarith only [ha],by linarith only [hb]⟩

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
