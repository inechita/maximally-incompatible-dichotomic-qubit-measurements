import QubitMeasurements.Seven.OmitPull

/-! Summing the four type II equations and cancelling the six off-diagonal terms. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def axes (z : Fin 7 → V3) := z 0 + z 1 + z 2
def allU (z : Fin 7 → V3) := z 0 + P z + (z 1 + Q z) + (z 2 + T z)
def S (z : Fin 7 → V3) := ‖z 0‖^2 + ‖z 1‖^2 + ‖z 2‖^2
def D (z : Fin 7 → V3) := -inner ℝ (z 1) (z 2) - inner ℝ (z 2) (z 0) - inner ℝ (z 0) (z 1)
def Z (z : Fin 7 → V3) := inner ℝ (z 0) (P z) + inner ℝ (z 1) (Q z) + inner ℝ (z 2) (T z)
def Tb (z : Fin 7 → V3) := ‖z 3‖^2 + ‖z 4‖^2 + ‖z 5‖^2 + ‖z 6‖^2

variable {z : Fin 7 → V3}

theorem paid_pos (x : Omissions.Input z) : 0 < D z := by
  unfold D
  linarith only [(face0 x).paid,(face1 x).paid,(face2 x).paid]

theorem sum_norm (z : Fin 7 → V3) : ‖axes z‖^2 = S z - 2*D z := by
  unfold axes S D
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,real_inner_comm (z 2) (z 0)]
  ring

theorem sum_radial (x : Omissions.Input z) :
    ‖P z‖^2 + ‖Q z‖^2 + ‖T z‖^2 = 3 - 2*S z - 2*D z := by
  unfold S D
  linarith only [(face0 x).radial,(face1 x).radial,(face2 x).radial]

theorem mass (x : Omissions.Input z) :
    ‖common z‖^2 = 1 + S z + 2*D z - 2*Z z := by
  have hh := (body x).mass
  simp only [norm_add_sq_real] at hh
  have hs := sum_radial x
  unfold S at hs
  unfold S Z
  linarith only [hs,hh]

theorem body_square (x : Omissions.Input z) : Tb z = 1 - Z z := by
  have hh := (body x).mass
  have he := inversion z
  simp only [norm_add_sq_real,norm_sub_sq_real,real_inner_comm (z 0) (P z),
    real_inner_comm (z 1) (Q z),real_inner_comm (z 2) (T z)] at hh he
  unfold Tb Z
  linarith only [he,hh]

theorem projection (x : Omissions.Input z) : inner ℝ (axes z) (allU z) = S z + Z z := by
  unfold axes allU S Z
  simp only [inner_add_left,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_comm (z 2) (z 0), real_inner_comm (z 0) (z 1),real_inner_comm (z 1) (z 2),
    real_inner_comm (P z) (z 1),real_inner_comm (P z) (z 2),
    real_inner_comm (Q z) (z 2),real_inner_comm (Q z) (z 0),
    real_inner_comm (T z) (z 0),real_inner_comm (T z) (z 1)]
  linarith only [(face0 x).next,(face0 x).last,(face1 x).next,(face1 x).last,
    (face2 x).next,(face2 x).last]

theorem budget (x : Omissions.Input z) (hl : benchmark ≤ normSum z) :
    ‖axes z‖^2 + ‖common z‖^2 ≤ 132403/1000000 := by
  have hb : S z + Tb z + 2/3*(normSum z)^2 ≤ 3 := by
    simpa [S,Tb,Bound,Fin.sum_univ_succ,add_assoc] using x.frame
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (A4.benchmark_lower.le.trans hl) 2
  linarith only [hb,hh,body_square x,mass x,sum_norm z]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
