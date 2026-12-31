import QubitMeasurements.Seven.TenDoubleTilt

/-! Recover the transverse pair gain and apply the weighted six-column test a
second time. Only the ordinary cap and three mixed rows enter the tilt. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double

local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 1850000

theorem transverse {a c ρ q z : ℝ} (_ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (he : ρ^2 = a^2+c^2) (hz : 0 ≤ z) (hh : q+2*z ≤ c^2)
    (hw : a^2*(q*(q+2*z)) ≤ c^2*z^2) :
    (ρ+a)*(q+c^2) ≤ 2*ρ*c^2 := by
  have hle : a ≤ ρ := le_of_sq_le_sq (by linarith only [he,sq_nonneg c]) hρ
  have hp : a*(q+z) ≤ ρ*z := by
    apply le_of_sq_le_sq _ (mul_nonneg hρ hz)
    rw [mul_pow ρ z,he]
    linarith only [hw]
  linarith only [hp,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hle)]

theorem Tilt.estimate {A D W U V₀ : V} {ρ : ℝ}
    (h : Tilt A (U+V₀) D (V₀-U) W)
    (hc : 0 < ‖U+V₀‖) (hρ : 0 ≤ ρ) (he : ρ^2 = ‖A‖^2 + ‖U+V₀‖^2) :
    (ρ+‖A‖)*(‖U‖+‖V₀‖)^2 ≤ 2*ρ*‖U+V₀‖^2 := by
  let z := ⟪A,V₀-U⟫ + ⟪D,V₀-U⟫
  let q := (‖U‖+‖V₀‖)^2-‖U+V₀‖^2
  have hz : 0 ≤ z := add_nonneg h.contacts.1 h.contacts.2.1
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
  have hw := h.projection hc
  rw [hd'] at hw
  have hs := transverse (norm_nonneg _) hρ he hz
    (show q + 2*z ≤ ‖U+V₀‖^2 by linarith only [hh,hd,sq_nonneg (‖V₀‖-‖U‖)]) hw
  unfold q at hs
  rw [sub_add_cancel] at hs
  exact hs

theorem reverse_cut {a b ρ f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < ρ) (he : ρ^2 = a^2+b^2)
    (hg : (ρ+a)*f^2 ≤ 2*ρ*b^2) (hp : 10389/10000 * b < f) :
    a < 8531/10000*ρ ∧ 5217/10000*ρ < b := by
  have ha' : a < 8531/10000 * ρ := by
    by_contra! ho
    have h₁ := pow_lt_pow_left₀ hp (by positivity) (by decide : (2 : ℕ) ≠ 0)
    have h₂ := mul_lt_mul_of_pos_left h₁ hr
    have h₃ := mul_le_mul_of_nonneg_right ho (sq_nonneg f)
    linarith only [hg,h₂,h₃,mul_nonneg hr.le (sq_nonneg b)]
  refine ⟨ha',lt_of_pow_lt_pow_left₀ 2 hb ?_⟩
  linarith only [he,pow_lt_pow_left₀ ha' ha (by decide : (2 : ℕ) ≠ 0),sq_nonneg ρ]

/-- Restrict signs by merging the second pair, irrespective of orientation. -/
theorem other_gap {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (hl : benchmark ≤ normSum x) : 10389/10000 * ‖x 2 + x 3‖ < ‖x 2‖ + ‖x 3‖ := by
  let σ : Equiv.Perm (Fin 7) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have f := Transport.switch_related σ (fun _ => 1) x
  have hx := price_gap (f.cap.trans_le hc) (hl.trans_eq f.length.symm)
  have e : σ 0 = 2 := by unfold σ; decide
  have d : σ 1 = 3 := by unfold σ; decide
  simpa only [Transport.switch,e,d,one_smul] using hx

end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
