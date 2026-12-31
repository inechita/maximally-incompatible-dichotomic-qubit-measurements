import QubitMeasurements.Seven.OmitLink

/-! Retain the body lengths through their three signed square contrasts. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {A B C U V W H : V3}

theorem contrast_row (k : Face B C A V (-inner ℝ C A))
    (j : Face C A B W (-inner ℝ A B))
    (he : inner ℝ (A+U) H = inner ℝ (B+V) (C+W)) :
    (inner ℝ (U-A) H + inner ℝ (V-B) (W-C))/2 =
    inner ℝ (A+U) H - inner ℝ A H - (-inner ℝ C A) - (-inner ℝ A B) := by
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right] at he ⊢
  have hk := k.next
  have hj := j.last
  rw [real_inner_comm B W] at hj
  linarith only [he,hk,hj]

theorem walsh_contrast (a b c d : V3) :
    (inner ℝ (a-b+c+d) (a-b-c-d) + inner ℝ (a+b-c+d) (a+b+c-d))/2 =
      ‖a‖^2 + ‖b‖^2 - ‖c‖^2 - ‖d‖^2 := by
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm a b,real_inner_comm a c,
    real_inner_comm a d,real_inner_comm b c,real_inner_comm b d,real_inner_comm c d]
  ring

variable {z : Fin 7 → V3}

theorem next_row (h : Omissions.Input z) :
    inner ℝ (z 1+Q z) (common z) = inner ℝ (z 2+T z) (z 0+P z) :=
  (body h).v.trans (real_inner_comm _ _)

theorem contrast0 (h : Omissions.Input z) :
    ‖z 3‖^2 + ‖z 4‖^2 - ‖z 5‖^2 - ‖z 6‖^2 =
      inner ℝ (z 0+P z) (common z) - inner ℝ (z 0) (common z) -
        (-inner ℝ (z 2) (z 0)) - (-inner ℝ (z 0) (z 1)) := by
  rw [← contrast_row (face1 h) (face2 h) (body h).u]
  simp only [P,Q,T,common,add_sub_cancel_left]
  exact (walsh_contrast (z 3) (z 4) (z 5) (z 6)).symm

theorem contrast1 (h : Omissions.Input z) :
    ‖z 3‖^2 + ‖z 5‖^2 - ‖z 6‖^2 - ‖z 4‖^2 =
      inner ℝ (z 1+Q z) (common z) - inner ℝ (z 1) (common z) -
        (-inner ℝ (z 0) (z 1)) - (-inner ℝ (z 1) (z 2)) := by
  rw [← contrast_row (face2 h) (face0 h) (next_row h)]
  simp only [P,Q,T,common,add_sub_cancel_left]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm (z 3) (z 4),real_inner_comm (z 3) (z 5),
    real_inner_comm (z 3) (z 6),real_inner_comm (z 4) (z 5),real_inner_comm (z 4) (z 6),
    real_inner_comm (z 5) (z 6)]
  ring

theorem contrast2 (h : Omissions.Input z) :
    ‖z 3‖^2 + ‖z 6‖^2 - ‖z 4‖^2 - ‖z 5‖^2 =
      inner ℝ (z 2+T z) (common z) - inner ℝ (z 2) (common z) -
        (-inner ℝ (z 1) (z 2)) - (-inner ℝ (z 2) (z 0)) := by
  rw [← contrast_row (face0 h) (face1 h) (body h).w]
  simp only [P,Q,T,common,add_sub_cancel_left]
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm (z 3) (z 4),real_inner_comm (z 3) (z 5),
    real_inner_comm (z 3) (z 6),real_inner_comm (z 4) (z 5),real_inner_comm (z 4) (z 6),
    real_inner_comm (z 5) (z 6)]
  ring

end

end QubitSettings.Seven.Census.Thirteen.Omissions
