import QubitMeasurements.Seven.TenWRoot

/-! The unused partner of the right singleton remains strictly inside
the cap. This additional inequality uses the true first-pair alignment,
not just the length of that pair. -/
open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail

open Thirteen.A4 (row)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2600000
noncomputable section
variable {x : Fin 7 → V} {d : Site}

theorem cap33 (hd : d = site1794 ∨ d = site2170) (h : Model d x) :
    ⟪centre x,x 6⟫ + ⟪axis x,x 6⟫ > ‖x 6‖^2 := by
  have ht : 32 ∈ d.S ∧ 33 ∉ d.S := by rcases hd with rfl|rfl <;> decide +kernel
  have live : Hexagon.Live x d.S := ⟨h.1,h.2.1,h.2.2.1⟩
  have he : row x 33 = row x 32 - (2:ℝ) • x 6 := by
    have hz : Slack.word 33 = ![1,-1,1,1,1,1,-1] := by decide
    rw [row32]
    simp [row,hz,centre,axis,Fin.sum_univ_succ,Units.smul_def,two_smul]
    abel
  have hp := live.spare ht.2
  rw [he,norm_sub_sq_real,live.edge ht.1,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),row32,inner_add_left] at hp
  linarith only [hp]

theorem right_cap (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hs : Sector x) :
    (‖centre x‖-‖C x‖)*(p x+s x) < ‖Y x‖*r x := by
  have hw := coupled hd h hs.disk
  obtain ⟨k,hk,_,_⟩ := hs.large
  have hC : C x = (1-k) • centre x := hk.side
  have hc : ⟪centre x,x 6⟫ = -(‖centre x‖*(p x+s x)) := by
    have he := component_spec hs.disk.cn (x 6)
    rw [right hs,hC,real_inner_smul_left,norm_smul,Real.norm_of_nonneg
      (sub_nonneg.mpr hk.upper.le)] at he
    apply mul_left_cancel₀ (sub_pos.mpr hk.upper).ne'
    linarith only [he]
  have he : ⟪axis x,x 6⟫ = ‖Y x‖*r x+‖C x‖*(p x+s x)+‖x 6‖^2 := by
    rw [axis,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,hw.edge₂,hw.edge₃,
      component_spec (ypos hs) (x 6),component_spec hs.disk.cn (x 4),
      component_spec hs.disk.cn (x 5)]
    unfold p r s
    ring
  linarith only [cap33 hd h,hc,he]

theorem peak_share (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hs : Sector x) :
    ‖centre x‖*p x + (‖centre x‖-‖C x‖)*s x +
      (q x+r x)*r x+(p x+s x)*p x < t x*v x := by
  have w := shape hs (coupled hd h hs.disk)
  linarith only [w.third,right_cap hd h hs]

theorem tilt_cut (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hs : Sector x) :
    (‖Y x‖*q x+‖C x‖*s x)*(‖Y x‖*(q x+r x)+‖C x‖*p x) <
      ‖centre x‖^2*q x*(q x+r x) := by
  rw [hs.disk.rad]
  exact (chart hd h hs).wedge

theorem skew (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hs : Sector x) :
    (‖centre x‖+‖Y x‖)*s x < ‖C x‖*q x ∨
    (‖centre x‖+‖Y x‖)*p x < ‖C x‖*(q x+r x) := by
  by_contra! hh
  have h₁ : ‖centre x‖*q x ≤ ‖Y x‖*q x+‖C x‖*s x := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hs.disk.rn (norm_nonneg (Y x)))
    linarith only [mul_le_mul_of_nonneg_right hh.1 hs.disk.cn.le,
      congrArg (fun v : ℝ => v*q x) hs.disk.rad]
  have h₂ : ‖centre x‖*(q x+r x) ≤ ‖Y x‖*(q x+r x)+‖C x‖*p x := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hs.disk.rn (norm_nonneg (Y x)))
    linarith only [mul_le_mul_of_nonneg_right hh.2 hs.disk.cn.le,
      congrArg (fun v : ℝ => v*(q x+r x)) hs.disk.rad]
  have w := shape hs (coupled hd h hs.disk)
  have h₃ := mul_le_mul h₁ h₂ (mul_pos hs.disk.rn (add_pos w.qp w.rp)).le
    ((mul_pos hs.disk.rn w.qp).le.trans h₁)
  linarith only [h₃,tilt_cut hd h hs]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
