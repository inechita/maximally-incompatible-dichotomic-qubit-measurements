import QubitMeasurements.Seven.TenAngularTail
import QubitMeasurements.Seven.DoubleGram

/-! A rational exclusion of the small-axis range in both double-flip charts.
The same four unchanged corners control each of the last three columns. -/
open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

open Thirteen.A4 (row)
open Thirteen.Doubled (Tri)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2100000

theorem tail_polynomial {t H : ℝ} (ht : 0 ≤ t) (hh : t ≤ H) :
    (H*t-(t+H/21)^2)^2 ≤ 21/20*H^2*((t+H/21)^2-t^2) := by
  have hH := ht.trans hh
  have hs := sq_nonneg (t-317/1000*H)
  linarith only [mul_nonneg hs (mul_nonneg ht (sub_nonneg.mpr hh)),
    mul_nonneg hs (mul_nonneg ht hH), mul_nonneg hs (sq_nonneg H),
    mul_nonneg ht (pow_nonneg hH 3),pow_nonneg hH 4]

theorem tail_price {t H l : ℝ} (hh : 0 < H) (ht : 0 ≤ t) (hl : t ≤ l)
    (hc : l^2 ≤ H*t) (hp : 21/20*H^2*(l^2-t^2) ≤ (H*t-l^2)^2) :
    l ≤ t+H/21 := by
  have he : t ≤ H := by
    by_contra! h
    linarith only [hc,pow_le_pow_left₀ ht hl 2,mul_lt_mul_of_pos_right h (hh.trans h)]
  by_contra! hr
  have hq := pow_lt_pow_left₀ hr (by positivity) (by decide : (2 : ℕ) ≠ 0)
  have hu := pow_le_pow_left₀ (sub_nonneg.mpr hc)
    (sub_le_sub_left hq.le (H*t)) 2
  linarith only [hu,hp,tail_polynomial ht he,mul_lt_mul_of_pos_left hq (sq_pos_of_pos hh)]

theorem tail_projection {A B D W : V} (h : Tri A B D) (hd : 0 < ‖D‖)
    (ha : 21/20*‖D‖^2 ≤ ‖A‖^2) (hb : 21/20*‖D‖^2 ≤ ‖B‖^2)
    (hs : |⟪A,W⟫|+|⟪B,W⟫| ≤ ⟪D,W⟫-‖W‖^2) :
    ‖D‖*‖W‖ ≤ ⟪D,W⟫+‖D‖^2/21 := by
  let t := ⟪D,W⟫/‖D‖
  have ht : ‖D‖*t = ⟪D,W⟫ := mul_div_cancel₀ _ hd.ne'
  rw [← ht] at hs
  have h₀ := add_nonneg (abs_nonneg ⟪A,W⟫) (abs_nonneg ⟪B,W⟫)
  have hc := sub_nonneg.mp (h₀.trans hs)
  have hy := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hc) hd
  have hl : t ≤ ‖W‖ := by
    apply le_of_mul_le_mul_left _ hd
    rw [ht]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hm : 0 < 21/20*‖D‖^2 := by positivity
  have hg : 21/20*‖D‖^2*(‖W‖^2-t^2) ≤ ⟪A,W⟫^2+⟪B,W⟫^2 := by
    have he := h.gram W
    rw [← ht] at he
    apply le_of_mul_le_mul_left _ (mul_pos (hm.trans_le ha) (hm.trans_le hb))
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
    linarith only [mul_le_mul_of_nonneg_left he.le hm.le,
      mul_le_mul_of_nonneg_left ha (mul_nonneg (mul_nonneg (sq_nonneg ‖B‖) (sq_nonneg ‖D‖))
        (sq_nonneg ⟪A,W⟫)),mul_le_mul_of_nonneg_left hb
        (mul_nonneg (mul_nonneg (sq_nonneg ‖A‖) (sq_nonneg ‖D‖)) (sq_nonneg ⟪B,W⟫))]
  have he := pow_le_pow_left₀ h₀ hs 2
  rw [add_sq,sq_abs,sq_abs] at he
  have hu := tail_price hd hy hl hc (hg.trans (by
    linarith only [he,mul_nonneg (abs_nonneg ⟪A,W⟫) (abs_nonneg ⟪B,W⟫)]))
  linarith only [ht,mul_le_mul_of_nonneg_left hu hd.le]

variable {x : Fin 7 → V} {d : Site}

theorem flipped_bound (h : Model d x) {m : Fin 64} (hm : m ∈ d.S) (i : Fin 7) :
    ‖x i‖^2 ≤ ⟪row x m,Slack.word m i • x i⟫ := by
  have hf := loose h.1 (Transport.encode (Thirteen.SixContacts.flip (Slack.word m) i))
  rw [Thirteen.CrossPair.flip_unit,norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,
    real_inner_self_eq_norm_sq,norm_units_zsmul] at hf
  linarith only [hf,tight h.2.1 m hm]

theorem opposite_corners (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (i : Fin 7) (hi : i = 4 ∨ i = 5 ∨ i = 6) :
    |⟪Y x,x i⟫|+|⟪C x,x i⟫| ≤ ⟪axis x,x i⟫-‖x i‖^2 := by
  have hv : 0 ∈ d.S ∧ 7 ∈ d.S ∧ 24 ∈ d.S ∧ 31 ∈ d.S := by
    rcases hd with rfl|rfl <;> decide
  have hh : Slack.word 0 i = 1 ∧ Slack.word 7 i = -1 ∧ Slack.word 24 i = 1 ∧
      Slack.word 31 i = -1 := by rcases hi with rfl|rfl|rfl <;> decide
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
  have h₁ := flipped_bound h hv.1 i
  have h₂ := flipped_bound h hv.2.1 i
  have h₃ := flipped_bound h hv.2.2.1 i
  have h₄ := flipped_bound h hv.2.2.2 i
  rw [e₁,hh.1,one_smul] at h₁
  rw [e₂,hh.2.1,Units.smul_def] at h₂
  rw [e₃,hh.2.2.1,one_smul] at h₃
  rw [e₄,hh.2.2.2,Units.smul_def] at h₄
  simp only [Units.val_neg,Units.val_one,neg_smul,one_smul,inner_neg_right,
    inner_add_left,inner_sub_left] at h₁ h₂ h₃ h₄
  rcases le_total 0 ⟪Y x,x i⟫ with hy|hy <;>
    rcases le_total 0 ⟪C x,x i⟫ with hb|hb <;>
    simp only [abs_of_nonneg,abs_of_nonpos,hy,hb] <;>
    linarith only [h₁,h₂,h₃,h₄]

theorem axis_split (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hl : benchmark ≤ normSum x) :
    ‖Y x‖^2 < 21/20*‖axis x‖^2 ∨ ‖C x‖^2 < 21/20*‖axis x‖^2 := by
  by_contra! hs
  have g := geometry hd h hl
  have tr : Tri (Y x) (C x) (axis x) :=
    ⟨g.yc,g.yd,g.cd,by linarith only [angular_unit hd h,g.rad]⟩
  have pay (i : Fin 7) (hi : i = 4 ∨ i = 5 ∨ i = 6) :=
    tail_projection tr g.dn hs.1 hs.2 (opposite_corners hd h i hi)
  have hh : ⟪axis x,x 4⟫ + ⟪axis x,x 5⟫ + ⟪axis x,x 6⟫ = ‖axis x‖^2 := by
    rw [← inner_add_right,← inner_add_right]
    exact real_inner_self_eq_norm_sq _
  linarith only [mul_lt_mul_of_pos_left (angular_tail hd h hl) g.dn,hh,
    pay 4 (by decide),pay 5 (by decide),pay 6 (by decide)]

theorem axis_lower (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hl : benchmark ≤ normSum x) : 509/1000 * ‖centre x‖ < ‖axis x‖ := by
  have hs := sector hd h hl
  obtain ⟨_,_,_,ha⟩ := hs.large
  have hr := hs.disk.rn
  have he : 21/20*(509/1000*‖centre x‖)^2 ≤ (5217/10000*‖centre x‖)^2 := by
    linarith only [sq_nonneg ‖centre x‖]
  apply lt_of_pow_lt_pow_left₀ 2 hs.disk.dn.le
  rcases axis_split hd h hl with h₁|h₁
  · change 5217/10000*‖centre x‖ < ‖Y x‖ at ha
    linarith only [he,h₁,pow_lt_pow_left₀ ha (by positivity) (by decide : (2 : ℕ) ≠ 0)]
  · linarith only [he,h₁,pow_lt_pow_left₀ hs.transverse (by positivity) (by decide : (2 : ℕ) ≠ 0)]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
