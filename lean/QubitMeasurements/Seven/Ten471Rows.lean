import QubitMeasurements.Seven.Ten471Matched

/-! Native rows for (12,471). Row 14 is negated in the last midpoint. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Polygon471

open Thirteen.A4 (row)
open Sparse (normal)

local notation "V" => EuclideanSpace ℝ (Fin 3)

def localSet : Finset (Fin 64) := {0,1,3,4,7,12,14,15,16,28,48,60}

def key : Thirteen.SixContacts.Place :=
  ⟨⟨![1,4,0,6,5,3,2], ![2,0,6,5,1,4,3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,-1,-1,-1,1,1,1]⟩

theorem binding471 : Transport.mask key.σ key.d localSet = unpack 438204236807 := by
  decide +kernel

theorem row0 (x : Fin 7 → V) : row x 0 = (x 0+x 1+x 2)+(x 5+x 6)+(x 3+x 4) := by
  have h : Slack.word 0 = ![1,1,1,1,1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row1 (x : Fin 7 → V) : row x 1 = ((x 5-x 6)+(x 3+x 4))+(x 0+x 1+x 2) := by
  have h : Slack.word 1 = ![1,1,1,1,1,1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row2 (x : Fin 7 → V) : row x 2 = (x 3+x 4)-(x 5-x 6)+(x 0+x 1+x 2) := by
  have h : Slack.word 2 = ![1,1,1,1,1,-1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row3 (x : Fin 7 → V) : row x 3 = (x 0+x 1+x 2)-(x 5+x 6)+(x 3+x 4) := by
  have h : Slack.word 3 = ![1,1,1,1,1,-1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row4 (x : Fin 7 → V) : row x 4 = ((x 3-x 4)+(x 0+x 1+x 2))+(x 5+x 6) := by
  have h : Slack.word 4 = ![1,1,1,1,-1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row7 (x : Fin 7 → V) : row x 7 = ((x 3-x 4)+(x 0+x 1+x 2))-(x 5+x 6) := by
  have h : Slack.word 7 = ![1,1,1,1,-1,-1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row8 (x : Fin 7 → V) : row x 8 = (x 0+x 1+x 2)-(x 3-x 4)+(x 5+x 6) := by
  have h : Slack.word 8 = ![1,1,1,-1,1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row11 (x : Fin 7 → V) : row x 11 = (x 0+x 1+x 2)-(x 3-x 4)-(x 5+x 6) := by
  have h : Slack.word 11 = ![1,1,1,-1,1,-1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row12 (x : Fin 7 → V) : row x 12 = (x 0+x 1+x 2)+(x 5+x 6)-(x 3+x 4) := by
  have h : Slack.word 12 = ![1,1,1,-1,-1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row13 (x : Fin 7 → V) : row x 13 = -((x 3+x 4)-(x 5-x 6)-(x 0+x 1+x 2)) := by
  have h : Slack.word 13 = ![1,1,1,-1,-1,1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row14 (x : Fin 7 → V) : row x 14 = -(((x 5-x 6)+(x 3+x 4))-(x 0+x 1+x 2)) := by
  have h : Slack.word 14 = ![1,1,1,-1,-1,-1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row15 (x : Fin 7 → V) : row x 15 = (x 0+x 1+x 2)-(x 5+x 6)-(x 3+x 4) := by
  have h : Slack.word 15 = ![1,1,1,-1,-1,-1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row16 (x : Fin 7 → V) : row x 16 = (x 0+x 1-x 2+(x 5+x 6))+(x 3+x 4) := by
  have h : Slack.word 16 = ![1,1,-1,1,1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row28 (x : Fin 7 → V) : row x 28 = (x 0+x 1-x 2+(x 5+x 6))-(x 3+x 4) := by
  have h : Slack.word 28 = ![1,1,-1,-1,-1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row48 (x : Fin 7 → V) : row x 48 = (x 0-x 1-x 2+(x 5+x 6))+(x 3+x 4) := by
  have h : Slack.word 48 = ![1,-1,-1,1,1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem row60 (x : Fin 7 → V) : row x 60 = (x 0-x 1-x 2+(x 5+x 6))-(x 3+x 4) := by
  have h : Slack.word 60 = ![1,-1,-1,-1,-1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]; abel

theorem both01 : TwoRows localSet 0 1 48 60 := by decide +kernel

theorem centre01 (x : Fin 7 → V) :
    normal x 0 48 + normal x 0 60 =
      (x 0-x 1-x 2+(x 5+x 6)) + (x 0-x 1-x 2+(x 5+x 6)) := by
  have hp : Slack.word 48 0 = 1 := by decide
  have hq : Slack.word 60 0 = 1 := by decide
  simp [normal,hp,hq,row48,row60]

theorem both12 : TwoRows localSet 1 2 16 28 := by decide +kernel

theorem centre12 (x : Fin 7 → V) :
    normal x 1 16 + normal x 1 28 =
      (x 0+x 1-x 2+(x 5+x 6)) + (x 0+x 1-x 2+(x 5+x 6)) := by
  have hp : Slack.word 16 1 = 1 := by decide
  have hq : Slack.word 28 1 = 1 := by decide
  simp [normal,hp,hq,row16,row28]

theorem both34 : TwoRows localSet 3 4 4 7 := by decide +kernel

theorem centre34 (x : Fin 7 → V) :
    normal x 3 4 + normal x 3 7 =
      ((x 3-x 4)+(x 0+x 1+x 2)) + ((x 3-x 4)+(x 0+x 1+x 2)) := by
  have hp : Slack.word 4 3 = 1 := by decide
  have hq : Slack.word 7 3 = 1 := by decide
  simp [normal,hp,hq,row4,row7]

theorem both56 : TwoRows localSet 5 6 1 14 := by decide +kernel

theorem centre56 (x : Fin 7 → V) :
    normal x 5 1 + normal x 5 14 =
      ((x 5-x 6)+(x 3+x 4)) + ((x 5-x 6)+(x 3+x 4)) := by
  have hp : Slack.word 1 5 = 1 := by decide
  have hq : Slack.word 14 5 = -1 := by decide
  simp [normal,hp,hq,row1,row14,Units.smul_def]

end QubitSettings.Seven.Census.Deletion.Ten.Polygon471
