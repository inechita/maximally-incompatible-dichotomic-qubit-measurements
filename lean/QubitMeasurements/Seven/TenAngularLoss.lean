import QubitMeasurements.Seven.TenDoubleSector

/-!
# Strict second-pair gain for the two double-flip frames

Polarization and the signed slope leave a positive term proportional
to the gap between rows 16 and 23. The usual Cauchy estimate can keep
this term and the second pair's squared length difference simultaneously.
-/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

open Thirteen.A4 (row)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2400000

theorem Tilt.reverse_pos {A C D P W : V} (h : Tilt A C D P W)
    (hr : ‖A+P-D‖^2 < 1) : 0 < ⟪D,P⟫ := by
  have hm := h.mixed
  rw [norm_sub_sq_real,inner_add_left,h.ad,real_inner_comm D P] at hr
  rw [norm_add_sq_real (A+P) D,inner_add_left,h.ad,real_inner_comm D P] at hm
  linarith only [hr,hm]

theorem Tilt.loss_projection {A C D P W : V} (h : Tilt A C D P W) (hc : 0 < ‖C‖) :
    ‖A‖^2 * (‖C‖^2*‖P‖^2 - ⟪C,P⟫^2) ≤
      ‖C‖^2 * (⟪A,P⟫+⟪D,P⟫) * ⟪A,P⟫ := by
  have hg := Thirteen.Rectangle.resolve_three h.ac h.ad h.cd P P
  rw [real_inner_self_eq_norm_sq] at hg
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.dn)
  have hx := mul_le_mul_of_nonneg_left (h.slope hc)
    (mul_nonneg (sq_nonneg ‖C‖) h.contacts.2.1)
  linarith only [hg,hx]

/-- Quantitative loss. No division by the length difference or tilt. -/
theorem angular_loss {a c ρ q z t δ : ℝ}
    (he : ρ^2 = a^2+c^2) (ht : 0 < t) (hc : 0 < c) (hz : 0 < z) (hh : q+δ^2+2*z = c^2)
    (hw : a^2*(q*(q+2*z)) ≤ c^2*z*(z-t)) :
    ρ*(ρ+a)*(q+c^2) + c^2*t + ρ*(ρ-a)*δ^2 < 2*ρ^2*c^2 := by
  have hs : c^2*z*t ≤ (ρ*z)^2 - (a*(q+z))^2 := by
    rw [mul_pow ρ z,he]
    linarith only [hw]
  have hn : ρ*z - a*(q+z) ≠ 0 := by
    intro hx
    rw [sub_eq_zero.mp hx] at hs
    linarith only [hs,mul_pos (mul_pos (sq_pos_of_pos hc) hz) ht]
  have hd : c^2*t < 2*ρ*(ρ*z - a*(q+z)) := by
    apply lt_of_mul_lt_mul_left _ hz.le
    linarith only [hs,sq_pos_of_ne_zero hn]
  linarith only [hd,congrArg (fun r : ℝ => ρ*(ρ-a)*r) hh]

theorem Tilt.loss {A D W U V₀ : V} {ρ : ℝ}
    (h : Tilt A (U+V₀) D (V₀-U) W)
    (ht : 0 < ⟪D,V₀-U⟫) (hc : 0 < ‖U+V₀‖) (he : ρ^2 = ‖A‖^2 + ‖U+V₀‖^2) :
    ρ*(ρ+‖A‖)*(‖U‖+‖V₀‖)^2 + ‖U+V₀‖^2*⟪D,V₀-U⟫ +
      ρ*(ρ-‖A‖)*(‖V₀‖-‖U‖)^2 < 2*ρ^2*‖U+V₀‖^2 := by
  let z := ⟪A,V₀-U⟫ + ⟪D,V₀-U⟫
  let q := (‖U‖+‖V₀‖)^2 - ‖U+V₀‖^2
  have hz : 0 < z := add_pos_of_nonneg_of_pos h.contacts.1 ht
  have hh : ‖V₀-U‖^2 + 2*z = ‖U+V₀‖^2 := h.contacts.2.2.1
  have hd : ‖V₀-U‖^2 = q + (‖V₀‖-‖U‖)^2 := by
    unfold q
    rw [norm_add_sq_real,norm_sub_sq_real,real_inner_comm U V₀]
    ring
  have hdot : ⟪U+V₀,V₀-U⟫ = (‖U‖+‖V₀‖)*(‖V₀‖-‖U‖) := by
    simp only [inner_add_left,inner_sub_right,real_inner_self_eq_norm_sq]
    rw [real_inner_comm U V₀]
    ring
  have hd' : ‖U+V₀‖^2*‖V₀-U‖^2 - ⟪U+V₀,V₀-U⟫^2 = q*(q+2*z) := by
    have hq : q + 2*z = ‖U+V₀‖^2 - (‖V₀‖-‖U‖)^2 := by linarith only [hh,hd]
    rw [hd,hdot,hq]
    unfold q
    ring
  have hw := h.loss_projection hc
  rw [hd'] at hw
  have ht' : ⟪A,V₀-U⟫ = z-⟪D,V₀-U⟫ := by unfold z; ring
  have hw' : ‖A‖^2*(q*(q+2*z)) ≤ ‖U+V₀‖^2*z*(z-⟪D,V₀-U⟫) := by
    rw [← ht']
    exact hw
  rw [hd] at hh
  have hs := angular_loss he ht hc hz hh hw'
  unfold q at hs
  rw [sub_add_cancel] at hs
  exact hs

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
