import QubitMeasurements.Seven.TenAngularLoss

/-! The omitted reverse mixed row has strict slack in both placements.
The sector therefore has no endpoint with the regular gain attained. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

open Thirteen.A4 (row)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2400000
variable {x : Fin 7 → V} {d : Site}

theorem reverse1794 (h : Model site1794 x) (g : Disk x) :
    0 < ⟪axis x,P x⟫ := by
  apply (tilt1794 h g).reverse_pos
  have e : row x 23 = Y x+P x-axis x := by
    have z : Slack.word 23 = ![1,1,-1,1,-1,-1,-1] := by decide
    simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def]; abel
  rw [← e]
  exact sub_pos.mp (((Transport.exact_iff_strict h.1 S1794).mp h.2.1).2 23 (by decide))

theorem reverse2170 (h : Model site2170 x) (g : Disk x) :
    0 < ⟪-axis x,P x⟫ := by
  apply (tilt2170 h g).reverse_pos
  have e : row x 16 = Y x+P x-(-axis x) := by
    have z : Slack.word 16 = ![1,1,-1,1,1,1,1] := by decide
    simp [row,z,Y,P,axis,Fin.sum_univ_succ,Units.smul_def]; abel
  rw [← e]
  exact sub_pos.mp (((Transport.exact_iff_strict h.1 S2170).mp h.2.1).2 16 (by decide))

/-- Both losses use the same signed projections. -/
theorem second_pair_loss (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (g : Disk x) :
    0 < |⟪axis x,P x⟫| ∧
    ‖centre x‖*(‖centre x‖+‖Y x‖)*(‖x 2‖+‖x 3‖)^2 +
      ‖C x‖^2*|⟪axis x,P x⟫| + ‖centre x‖*(‖centre x‖-‖Y x‖)*(‖x 3‖-‖x 2‖)^2 <
      2*‖centre x‖^2*‖C x‖^2 := by
  rcases hd with rfl|rfl
  · have ht := reverse1794 h g
    rw [abs_of_pos ht]
    exact ⟨ht,Tilt.loss (U := x 2) (V₀ := x 3) (tilt1794 h g) ht g.cn g.rad⟩
  · have ht := reverse2170 h g
    have habs : |⟪axis x,P x⟫| = ⟪-axis x,P x⟫ := by
      rw [inner_neg_left] at ht ⊢
      exact abs_of_neg (neg_pos.mp ht)
    rw [habs]
    refine ⟨ht,?_⟩
    have e : -x 3 + -x 2 = -C x := by unfold C; abel
    have f : P x = -x 2 - -x 3 := by unfold P; abel
    have hc : 0 < ‖-x 3 + -x 2‖ := by rw [e,norm_neg]; exact g.cn
    have hr : ‖centre x‖^2 = ‖Y x‖^2 + ‖-x 3 + -x 2‖^2 := by
      rw [e,norm_neg]; exact g.rad
    have hu := tilt2170 h g
    rw [f] at hu ht ⊢
    have hs := hu.loss ht hc hr
    rw [e,norm_neg,norm_neg,norm_neg] at hs
    linarith only [hs]

theorem second_pair_strict (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (g : Disk x) :
    (‖x 2‖+‖x 3‖)^2 < 2*‖centre x‖*(‖centre x‖-‖Y x‖) := by
  obtain ⟨ht,hs⟩ := second_pair_loss hd h g
  have hp : ‖Y x‖ < ‖centre x‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 g.rn.le
    linarith only [g.rad,sq_pos_of_pos g.cn]
  have h₁ := mul_pos (sq_pos_of_pos g.cn) ht
  have h₂ := mul_nonneg (mul_pos g.rn (sub_pos.mpr hp)).le (sq_nonneg (‖x 3‖-‖x 2‖))
  apply lt_of_mul_lt_mul_left _
    (mul_pos g.rn (add_pos_of_pos_of_nonneg g.rn (norm_nonneg (Y x)))).le
  linarith only [hs,h₁,h₂,congrArg (fun r : ℝ => 2*‖centre x‖^2*r) g.rad]

theorem second_pair_gain (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (g : Disk x) :
    (‖x 2‖+‖x 3‖)^2-‖C x‖^2 < (‖centre x‖-‖Y x‖)^2 := by
  linarith only [second_pair_strict hd h g,g.rad]

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
