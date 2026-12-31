import QubitMeasurements.Seven.OmitFace

/-! Specialize the contact identities to the actual tuple, including all absent corners. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def P (z : Fin 7 → V3) := z 0 + (z 3 - z 4 + z 5 + z 6)
def Q (z : Fin 7 → V3) := z 1 + (z 3 + z 4 - z 5 + z 6)
def T (z : Fin 7 → V3) := z 2 + (z 3 + z 4 + z 5 - z 6)
def common (z : Fin 7 → V3) := z 3 - z 4 - z 5 - z 6

variable {z : Fin 7 → V3}

theorem face0 (h : Omissions.Input z) :
    Face (z 0) (z 1) (z 2) (P z) (-inner ℝ (z 1) (z 2)) := by
  apply face_aux
  · have hh := hit h (i:=4) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def, -sq_eq_one_iff] at hh
    unfold P
    convert hh using 2; abel
  · have hh := hit h (i:=5) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def, -sq_eq_one_iff] at hh
    unfold P
    convert hh using 2; abel
  · have hh := hit h (i:=6) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def, -sq_eq_one_iff] at hh
    unfold P
    convert hh using 2; abel
  · have hh := miss h (i:=7) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def] at hh ⊢
    unfold P
    convert hh using 2; abel
  · have hh := at_most h ![-1,1,1,1,-1,1,1]
    simp [Fin.sum_univ_succ,Units.smul_def] at hh ⊢
    unfold P
    convert hh using 2; abel

theorem face1 (h : Omissions.Input z) :
    Face (z 1) (z 2) (z 0) (Q z) (-inner ℝ (z 2) (z 0)) := by
  apply face_aux
  · have hh := hit h (i:=8) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def, -sq_eq_one_iff] at hh
    unfold Q
    convert hh using 2; abel
  · have hh := hit h (i:=9) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def, -sq_eq_one_iff] at hh
    unfold Q
    convert hh using 2; abel
  · have hh := hit h (i:=10) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def, -sq_eq_one_iff] at hh
    unfold Q
    convert hh using 2; abel
  · have hh := miss h (i:=11) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def] at hh ⊢
    unfold Q
    convert hh using 2; abel
  · have hh := at_most h ![1,-1,1,1,1,-1,1]
    simp [Fin.sum_univ_succ,Units.smul_def] at hh ⊢
    unfold Q
    convert hh using 2; abel

theorem face2 (h : Omissions.Input z) :
    Face (z 2) (z 0) (z 1) (T z) (-inner ℝ (z 0) (z 1)) := by
  apply face_aux
  · have hh := hit h (i:=12) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def, -sq_eq_one_iff] at hh
    unfold T
    convert hh using 2; abel
  · have hh := hit h (i:=13) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def, -sq_eq_one_iff] at hh
    unfold T
    convert hh using 2; abel
  · have hh := hit h (i:=14) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def, -sq_eq_one_iff] at hh
    unfold T
    convert hh using 2; abel
  · have hh := miss h (i:=15) (by decide +kernel)
    simp [words,Fin.sum_univ_succ,Units.smul_def] at hh ⊢
    unfold T
    convert hh using 2; abel
  · have hh := at_most h ![1,1,-1,1,1,1,-1]
    simp [Fin.sum_univ_succ,Units.smul_def] at hh ⊢
    unfold T
    convert hh using 2; abel

theorem body (h : Omissions.Input z) :
    Four (z 0 + P z) (z 1 + Q z) (z 2 + T z) (common z) := by
  apply four_aux
  · apply twice (hit h (i:=0) (by decide +kernel))
    simp [words,Fin.sum_univ_succ,Units.smul_def,P,Q,T,common]
    abel
  · apply twice (hit h (i:=1) (by decide +kernel))
    simp [words,Fin.sum_univ_succ,Units.smul_def,P,Q,T,common]
    abel
  · apply twice (hit h (i:=2) (by decide +kernel))
    simp [words,Fin.sum_univ_succ,Units.smul_def,P,Q,T,common]
    abel
  · apply twice (hit h (i:=3) (by decide +kernel))
    simp [words,Fin.sum_univ_succ,Units.smul_def,P,Q,T,common]
    abel

theorem inversion (z : Fin 7 → V3) :
    ‖P z - z 0‖^2 + ‖Q z - z 1‖^2 + ‖T z - z 2‖^2 + ‖common z‖^2 =
    4*(‖z 3‖^2 + ‖z 4‖^2 + ‖z 5‖^2 + ‖z 6‖^2) := by
  unfold P Q T common
  simp only [add_sub_cancel_left]
  exact walsh _ _ _ _

end

end QubitSettings.Seven.Census.Thirteen.Omissions
