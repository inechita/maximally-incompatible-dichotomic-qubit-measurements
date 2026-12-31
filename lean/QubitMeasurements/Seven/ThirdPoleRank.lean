import QubitMeasurements.Seven.ThirdPoleBudget

/-! An obtuse replacement for the orthogonal two-axis test. Only the ambient dimension three is used. -/

namespace QubitSettings.Seven.Census.Thirteen.ThirdPole

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}


/-- Resolve along the residual of e after removing its components along a and f.
No independence hypothesis about the original pole or the third vector is needed. -/
theorem obtuse_minor {a f e p y : V3}
    (haf : inner ℝ a f = 0) (hae : 0 < inner ℝ a e)
    (hfe : inner ℝ f e < 0) (hap : inner ℝ a p < 0)
    (hfp : 0 < inner ℝ f p) (hep : 0 < inner ℝ e p)
    (hpy : inner ℝ p y = 0) (hfy : 0 < inner ℝ f y)
    (hey : 0 < inner ℝ e y) : 0 < inner ℝ a y := by
  have ha : 0 < ‖a‖^2 := by
    apply pow_pos
    apply norm_pos_iff.mpr
    intro h
    rw [h,inner_zero_left] at hae
    exact lt_irrefl _ hae
  have hf : 0 < ‖f‖^2 := by
    apply pow_pos
    apply norm_pos_iff.mpr
    intro h
    rw [h,inner_zero_left] at hfp
    exact lt_irrefl _ hfp
  let u := inner ℝ a e / ‖a‖^2
  let v := inner ℝ f e / ‖f‖^2
  have hu : 0 < u := div_pos hae ha
  have hv : v < 0 := div_neg_of_neg_of_pos hfe hf
  let z := e - u • a - v • f
  have az : inner ℝ a z = 0 := by
    rw [show z = e - u • a - v • f from rfl,inner_sub_right,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,haf,real_inner_self_eq_norm_sq,
      show u * ‖a‖^2 = inner ℝ a e from div_mul_cancel₀ _ ha.ne']
    ring
  have fz : inner ℝ f z = 0 := by
    unfold z
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm a f,haf,real_inner_self_eq_norm_sq,
      show v * ‖f‖^2 = inner ℝ f e from div_mul_cancel₀ _ hf.ne']
    ring
  by_contra! h
  have zp : 0 < inner ℝ z p := by
    unfold z
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hv hfp).trans
      (sub_pos.mpr ((mul_neg_of_pos_of_neg hu hap).trans hep)))
  have zy : 0 < inner ℝ z y := by
    unfold z
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hv hfy).trans
      (sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos hu.le h).trans_lt hey)))
  have e0 := Rectangle.resolve_three haf az fz p y
  rw [hpy,mul_zero] at e0
  have h1 := mul_nonneg (mul_nonneg hf.le (sq_nonneg ‖z‖)) (mul_nonneg_of_nonpos_of_nonpos hap.le h)
  have h2 := mul_nonneg (mul_nonneg ha.le (sq_nonneg ‖z‖)) (mul_pos hfp hfy).le
  have h3 := mul_pos (mul_pos ha hf) (mul_pos zp zy)
  linarith only [e0,h1,h2,h3]

end

end QubitSettings.Seven.Census.Thirteen.ThirdPole
