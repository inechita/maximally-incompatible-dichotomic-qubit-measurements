import QubitMeasurements.Seven.TenDoublePrice
import QubitMeasurements.Seven.RectanglePolar

/-! The other pair also has a short chord. A marked pure/mixed flip
controls tilt without dividing by the unknown displacement. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2100000

/-- A single formulation for both marks. The vectors C,D,W reverse together
at the second site. -/
structure Tilt (A C D P W : V) : Prop where
  ac : ⟪A,C⟫ = 0
  ad : ⟪A,D⟫ = 0
  cd : ⟪C,D⟫ = 0
  wn : 0 < ‖W‖
  dn : 0 < ‖D‖
  original : ‖A-C+D‖^2 = 1
  mixed : ‖A+P+D‖^2 = 1
  pure_flip : ‖A-C+D-(2:ℝ) • W‖^2 = 1
  mix_flip : ‖A+P+D-(2:ℝ) • W‖^2 = 1
  across : ‖A+C+D-(2:ℝ) • W‖^2 ≤ 1
  shadow : ‖A-C-D+(2:ℝ) • W‖^2 ≤ 1
  reverse : ‖A+P-D‖^2 ≤ 1
  back : ‖A-P-D‖^2 ≤ 1

variable {A C D P W : V}

theorem Tilt.contacts (h : Tilt A C D P W) :
    0 ≤ ⟪A,P⟫ ∧ 0 ≤ ⟪D,P⟫ ∧
    ‖P‖^2 + 2*(⟪A,P⟫+⟪D,P⟫) = ‖C‖^2 ∧
    0 ≤ ⟪C,W⟫ ∧ 0 < ⟪D,W⟫ ∧ -⟪A,W⟫ ≤ ⟪D,W⟫ ∧
      ⟪P,W⟫ = -⟪C,W⟫ := by
  have p := h.original
  have q := h.mixed
  have g := h.pure_flip
  have k := h.mix_flip
  have l := h.across
  have r := h.reverse
  have b := h.back
  rw [norm_sub_sq_real, p, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num),
    inner_add_left, inner_sub_left] at g
  rw [norm_sub_sq_real, q, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num),
    inner_add_left, inner_add_left] at k
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num),
    inner_add_left, inner_add_left] at l
  have o := h.shadow
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num),
    inner_sub_left, inner_sub_left] at o
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_sub_left,h.ac,h.ad,h.cd] at p q l r b o
  have hc : 0 ≤ ⟪C,W⟫ := by linarith only [l,p,g]
  refine ⟨?_,?_,?_,hc,?_,?_,?_⟩
  · linarith only [b,q]
  · rw [real_inner_comm P D]
    linarith only [r,q]
  · rw [real_inner_comm P D]
    linarith only [p,q]
  · have hz := sq_pos_of_pos h.wn
    linarith only [hz,p,g,o]
  · linarith only [hc,g,sq_nonneg ‖W‖]
  · linarith only [k,g]

theorem Tilt.slope (h : Tilt A C D P W) (hc : 0 < ‖C‖) :
    ‖A‖^2*⟪D,P⟫ ≤ ‖D‖^2*⟪A,P⟫ := by
  obtain ⟨hp,_,hr,hw,hd,ha,he⟩ := h.contacts
  have hn : 0 ≤ ‖C‖^2+⟪C,P⟫ := by
    have hq := h.contacts.2.1
    have hle : ‖P‖ ≤ ‖C‖ := le_of_sq_le_sq (by linarith only [hr,hp,hq]) hc.le
    have hk := (neg_le_abs ⟪C,P⟫).trans ((abs_real_inner_le_norm C P).trans
      (mul_le_mul_of_nonneg_left hle hc.le))
    linarith only [hk]
  have hg := Thirteen.Rectangle.resolve_three h.ac h.ad h.cd P W
  rw [he] at hg
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos hc) hd)
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg ‖A‖) (sq_nonneg ‖D‖)) hw) hn
  have h₂ := mul_le_mul_of_nonneg_left ha
    (mul_nonneg (mul_nonneg (sq_nonneg ‖C‖) (sq_nonneg ‖D‖)) hp)
  linarith only [hg,h₁,h₂]

theorem Tilt.projection (h : Tilt A C D P W) (hc : 0 < ‖C‖) :
    ‖A‖^2 * (‖C‖^2*‖P‖^2 - ⟪C,P⟫^2) ≤
      ‖C‖^2 * (⟪A,P⟫+⟪D,P⟫)^2 := by
  have hg := Thirteen.Rectangle.resolve_three h.ac h.ad h.cd P P
  rw [real_inner_self_eq_norm_sq] at hg
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.dn)
  have hd := h.contacts.2.1
  have he := mul_le_mul_of_nonneg_left (h.slope hc) (mul_nonneg (sq_nonneg ‖C‖) hd)
  have h₁ := mul_nonneg (mul_nonneg (sq_nonneg ‖D‖) (sq_nonneg ‖C‖))
    (mul_nonneg hd h.contacts.1)
  have h₂ := mul_nonneg (mul_nonneg (sq_nonneg ‖D‖) (sq_nonneg ‖C‖)) (sq_nonneg ⟪D,P⟫)
  linarith only [hg,he,h₁,h₂]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
