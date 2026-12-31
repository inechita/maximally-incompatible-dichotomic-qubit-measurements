import QubitMeasurements.Seven.TenAngularUpper
import QubitMeasurements.Seven.TenHexProfile

/-! Joint cancellation of the three remaining columns at the two
double flips. The distinct absent singletons make the signs strict. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

open Thirteen.A4 (row)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3500000

theorem singleton {A B D W : V} (t : ⟪A,B⟫ = 0)
    (u : ⟪A,D⟫ = 0) (v : ⟪B,D⟫ = 0) (r : ‖A‖^2+‖B‖^2+‖D‖^2 = 1)
    (h : ‖A+B+D-(2:ℝ) • W‖^2 = 1)
    (e : ‖-A+B+D-(2:ℝ) • W‖^2 < 1)
    (f : ‖A-B+D-(2:ℝ) • W‖^2 < 1) :
    ⟪A,W⟫ < 0 ∧ ⟪B,W⟫ < 0 ∧ ⟪A,W⟫+⟪B,W⟫+⟪D,W⟫ = ‖W‖^2 := by
  simp only [norm_add_sq_real,norm_sub_sq_real,norm_smul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2),norm_neg,inner_add_left,inner_sub_left,
    inner_neg_left,real_inner_smul_right,t,u,v] at h e f
  exact ⟨by linarith only [h,e],by linarith only [h,f],by linarith only [h,r]⟩

structure Coupled (x : Fin 7 → V) : Prop where
  left : ⟪Y x,x 4⟫ < 0 ∧ 0 < ⟪C x,x 4⟫
  middle : 0 < ⟪Y x,x 5⟫ ∧ 0 < ⟪C x,x 5⟫
  right : 0 < ⟪Y x,x 6⟫ ∧ ⟪C x,x 6⟫ < 0
  edge₁ : ⟪x 4,x 5⟫ = ⟪Y x,x 5⟫
  edge₂ : ⟪x 5,x 6⟫ = ⟪C x,x 5⟫
  edge₃ : ⟪x 4,x 6⟫ = ⟪Y x,x 6⟫ + ⟪C x,x 4⟫

theorem coupled {x : Fin 7 → V} {d : Site} (hd : d = site1794 ∨ d = site2170)
    (h : Model d x) (g : Disk x) : Coupled x := by
  have ht : 28 ∈ d.S ∧ 5 ∈ d.S ∧ 30 ∈ d.S ∧ 3 ∉ d.S ∧ 4 ∉ d.S ∧
      26 ∉ d.S ∧ 29 ∉ d.S ∧ 1 ∉ d.S ∧ 6 ∉ d.S := by
    rcases hd with rfl|rfl <;> decide +kernel
  obtain ⟨i,j,k,l,m,n,o,p,q⟩ := ht
  have live : Hexagon.Live x d.S := ⟨h.1,h.2.1,h.2.2.1⟩
  have r28 : Y x-C x+axis x-(2:ℝ) • x 4 = row x 28 := by
    have t : Slack.word 28 = ![1,1,-1,-1,-1,1,1] := by decide
    simp [row,t,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]
    abel
  have r3 : -Y x-C x+axis x-(2:ℝ) • x 4 = -row x 3 := by
    have t : Slack.word 3 = ![1,1,1,1,1,-1,-1] := by decide
    simp [row,t,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]
    abel
  have r4 : Y x+C x+axis x-(2:ℝ) • x 4 = row x 4 := by
    have t : Slack.word 4 = ![1,1,1,1,-1,1,1] := by decide
    simp [row,t,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]
    abel
  have r5 : -Y x-C x+axis x-(2:ℝ) • x 5 = -row x 5 := by
    have t : Slack.word 5 = ![1,1,1,1,-1,1,-1] := by decide
    simp [row,t,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]
    abel
  have r26 : Y x-C x+axis x-(2:ℝ) • x 5 = row x 26 := by
    have t : Slack.word 26 = ![1,1,-1,-1,1,-1,1] := by decide
    simp [row,t,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]
    abel
  have r29 : -Y x+C x+axis x-(2:ℝ) • x 5 = -row x 29 := by
    have t : Slack.word 29 = ![1,1,-1,-1,-1,1,-1] := by decide
    simp [row,t,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]
    abel
  have r30 : -Y x+C x+axis x-(2:ℝ) • x 6 = -row x 30 := by
    have t : Slack.word 30 = ![1,1,-1,-1,-1,-1,1] := by decide
    simp [row,t,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]
    abel
  have r1 : Y x+C x+axis x-(2:ℝ) • x 6 = row x 1 := by
    have t : Slack.word 1 = ![1,1,1,1,1,1,-1] := by decide
    simp [row,t,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]
    abel
  have r6 : -Y x-C x+axis x-(2:ℝ) • x 6 = -row x 6 := by
    have t : Slack.word 6 = ![1,1,1,1,-1,-1,1] := by decide
    simp [row,t,Y,C,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]
    abel
  have rad : ‖Y x‖^2+‖C x‖^2+‖axis x‖^2 = 1 := by
    linarith only [angular_unit hd h,g.rad]
  have a := singleton (A := Y x) (B := -C x) (D := axis x) (W := x 4)
    (by rw [inner_neg_right,g.yc,neg_zero]) g.yd (by rw [inner_neg_left,g.cd,neg_zero])
    (by rwa [norm_neg]) (by rw [← sub_eq_add_neg,r28]; exact live.edge i)
    (by rw [← sub_eq_add_neg,r3,norm_neg]; exact live.spare l)
    (by rw [sub_neg_eq_add,r4]; exact live.spare m)
  have b := singleton (A := -Y x) (B := -C x) (D := axis x) (W := x 5)
    (by rw [inner_neg_left,inner_neg_right,g.yc,neg_zero,neg_zero])
    (by rw [inner_neg_left,g.yd,neg_zero]) (by rw [inner_neg_left,g.cd,neg_zero])
    (by rwa [norm_neg,norm_neg]) (by rw [← sub_eq_add_neg,r5,norm_neg]; exact live.edge j)
    (by rw [neg_neg,← sub_eq_add_neg,r26]; exact live.spare n)
    (by rw [sub_neg_eq_add,r29,norm_neg]; exact live.spare o)
  have c := singleton (A := -Y x) (B := C x) (D := axis x) (W := x 6)
    (by rw [inner_neg_left,g.yc,neg_zero]) (by rw [inner_neg_left,g.yd,neg_zero]) g.cd
    (by rwa [norm_neg]) (by rw [r30,norm_neg]; exact live.edge k)
    (by rw [neg_neg,r1]; exact live.spare p)
    (by rw [r6,norm_neg]; exact live.spare q)
  have y := g.yd
  have z := g.cd
  simp only [axis,inner_add_right] at y z
  simp only [axis,inner_neg_left,neg_lt_zero,inner_add_left,real_inner_self_eq_norm_sq,
    real_inner_comm (x 4) (x 5), real_inner_comm (x 4) (x 6), real_inner_comm (x 5) (x 6)] at a b c
  refine ⟨⟨a.1,a.2.1⟩,⟨b.1,b.2.1⟩,⟨c.1,c.2.1⟩,?_,?_,?_⟩ <;>
    linarith only [y,z,a.2.2,b.2.2,c.2.2]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
