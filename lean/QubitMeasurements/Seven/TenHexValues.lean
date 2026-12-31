import QubitMeasurements.Seven.TenHexPair

/-! Row identities in the signed coordinates of the five marked masks. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Thirteen.A4 (row)
open Sparse (normal)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 1800000

theorem value0 (x : Fin 7 → V) : row x 0 = (x 1+x 2)+(x 3+x 4)+(x 5+x 6)+x 0 := by
  have h : Slack.word 0 = ![1,1,1,1,1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value3 (x : Fin 7 → V) : row x 3 = (x 1+x 2)+(x 3+x 4)-(x 5+x 6)+x 0 := by
  have h : Slack.word 3 = ![1,1,1,1,1,-1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value12 (x : Fin 7 → V) : row x 12 = (x 1+x 2)-(x 3+x 4)+(x 5+x 6)+x 0 := by
  have h : Slack.word 12 = ![1,1,1,-1,-1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value15 (x : Fin 7 → V) : row x 15 = (x 1+x 2)-(x 3+x 4)-(x 5+x 6)+x 0 := by
  have h : Slack.word 15 = ![1,1,1,-1,-1,-1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value48 (x : Fin 7 → V) : row x 48 = -(x 1+x 2)+(x 3+x 4)+(x 5+x 6)+x 0 := by
  have h : Slack.word 48 = ![1,-1,-1,1,1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value51 (x : Fin 7 → V) : row x 51 = -(x 1+x 2)+(x 3+x 4)-(x 5+x 6)+x 0 := by
  have h : Slack.word 51 = ![1,-1,-1,1,1,-1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value60 (x : Fin 7 → V) : row x 60 = -(x 1+x 2)-(x 3+x 4)+(x 5+x 6)+x 0 := by
  have h : Slack.word 60 = ![1,-1,-1,-1,-1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value21 (x : Fin 7 → V) : row x 21 = (x 1-x 2)+(x 3-x 4)+(x 5-x 6)+x 0 := by
  have h : Slack.word 21 = ![1,1,-1,1,-1,1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem oriented21 (x : Fin 7 → V) : normal x 3 21 = (x 1-x 2)+(x 3-x 4)+(x 5-x 6)+x 0 := by
  have he : Slack.word 21 3 = 1 := by decide
  rw [normal,he,one_smul,value21]

theorem value5 (x : Fin 7 → V) : row x 5 = (x 1+x 2)+(x 3-x 4)+(x 5-x 6)+x 0 := by
  have h : Slack.word 5 = ![1,1,1,1,-1,1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem oriented5 (x : Fin 7 → V) : normal x 3 5 = (x 1+x 2)+(x 3-x 4)+(x 5-x 6)+x 0 := by
  have he : Slack.word 5 3 = 1 := by decide
  rw [normal,he,one_smul,value5]

theorem value19 (x : Fin 7 → V) : row x 19 = (x 1-x 2)+(x 3+x 4)-(x 5+x 6)+x 0 := by
  have h : Slack.word 19 = ![1,1,-1,1,1,-1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value28 (x : Fin 7 → V) : row x 28 = (x 1-x 2)-(x 3+x 4)+(x 5+x 6)+x 0 := by
  have h : Slack.word 28 = ![1,1,-1,-1,-1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value44 (x : Fin 7 → V) : row x 44 = -(x 1-x 2)-(x 3+x 4)+(x 5+x 6)+x 0 := by
  have h : Slack.word 44 = ![1,-1,1,-1,-1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value35 (x : Fin 7 → V) : row x 35 = -(x 1-x 2)+(x 3+x 4)-(x 5+x 6)+x 0 := by
  have h : Slack.word 35 = ![1,-1,1,1,1,-1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value7 (x : Fin 7 → V) : row x 7 = (x 1+x 2)+(x 3-x 4)-(x 5+x 6)+x 0 := by
  have h : Slack.word 7 = ![1,1,1,1,-1,-1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem oriented7 (x : Fin 7 → V) : normal x 3 7 = (x 1+x 2)+(x 3-x 4)-(x 5+x 6)+x 0 := by
  have he : Slack.word 7 3 = 1 := by decide
  rw [normal,he,one_smul,value7]

theorem value52 (x : Fin 7 → V) : row x 52 = -(x 1+x 2)+(x 3-x 4)+(x 5+x 6)+x 0 := by
  have h : Slack.word 52 = ![1,-1,-1,1,-1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem oriented52 (x : Fin 7 → V) : normal x 3 52 = -(x 1+x 2)+(x 3-x 4)+(x 5+x 6)+x 0 := by
  have he : Slack.word 52 3 = 1 := by decide
  rw [normal,he,one_smul,value52]

theorem value56 (x : Fin 7 → V) : row x 56 = -(x 1+x 2)-(x 3-x 4)+(x 5+x 6)+x 0 := by
  have h : Slack.word 56 = ![1,-1,-1,-1,1,1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value11 (x : Fin 7 → V) : row x 11 = (x 1+x 2)-(x 3-x 4)-(x 5+x 6)+x 0 := by
  have h : Slack.word 11 = ![1,1,1,-1,1,-1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value49 (x : Fin 7 → V) : row x 49 = -(x 1+x 2)+(x 3+x 4)+(x 5-x 6)+x 0 := by
  have h : Slack.word 49 = ![1,-1,-1,1,1,1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value13 (x : Fin 7 → V) : row x 13 = (x 1+x 2)-(x 3+x 4)+(x 5-x 6)+x 0 := by
  have h : Slack.word 13 = ![1,1,1,-1,-1,1,-1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

theorem value14 (x : Fin 7 → V) : row x 14 = (x 1+x 2)-(x 3+x 4)-(x 5-x 6)+x 0 := by
  have h : Slack.word 14 = ![1,1,1,-1,-1,-1,1] := by decide
  simp [row,h,Fin.sum_univ_succ,Units.smul_def]
  abel

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
