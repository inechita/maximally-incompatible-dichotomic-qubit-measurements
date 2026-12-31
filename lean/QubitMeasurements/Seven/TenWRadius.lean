import QubitMeasurements.Seven.TenWTest

/-! Uniform bounds for the two planar spans. The sector inequalities
are strict. In particular, equality at either radial cutoff is already
excluded before any polynomial subdivision. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 3000000
noncomputable section
variable {ρ a b p q r s z : ℝ}

theorem sector_axis (hr : 0 < ρ) (ha : 5217/10000*ρ < a)
    (he : ρ^2 = a^2+b^2) : b < 8532/10000*ρ := by
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  linarith only [he,pow_lt_pow_left₀ ha (by positivity) (by decide : (2:ℕ) ≠ 0),sq_nonneg ρ]

theorem width (h : Region ρ a b p q r s) : p+s < 5/3*(q+r) := by
  have hr : 0 < ρ := by linarith only [h.radius]
  have ha : 0 < a := by linarith only [hr,h.ap]
  have hb : 0 < b := by linarith only [hr,h.bp]
  have hu : b < 5/3*a := by linarith only [sector_axis hr h.ap h.radial,h.ap,hr]
  have hi : a*(p+s) < b*(q+r) := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hb h.qp).le
    linarith only [h.tilt,congrArg (fun x : ℝ => x*q*(q+r)) h.radial,
      mul_pos (mul_pos ha hb) (mul_pos h.sp h.rp),
      mul_pos (sq_pos_of_pos hb) (mul_pos h.pp h.sp)]
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [hi,mul_lt_mul_of_pos_right hu (add_pos h.qp h.rp)]

theorem spans (h : Region ρ a b p q r s) :
    4*(tu a p q r s + tv a b p q r s) ≤ 1-ρ^2 ∧
    4*(uv b p q r s + tv a b p q r s) ≤ 1-ρ^2 := by
  have aux (X Y Z : ℝ) : 4*(X+Z)*(X*Y*Z) ≤ (X*Y+(X+Y)*Z)^2 := by
    linarith only [sq_nonneg ((X+Z)*Y-X*Z)]
  have hu := h.unit
  unfold denominator triple at hu
  obtain ⟨hd,_⟩ := h.triple_pos
  unfold triple at hd
  constructor <;> apply le_of_mul_le_mul_right _ hd
  · linarith only [hu,aux (tu a p q r s) (uv b p q r s) (tv a b p q r s)]
  · linarith only [hu,aux (uv b p q r s) (tu a p q r s) (tv a b p q r s)]

theorem large_span (hr : 2/5 < ρ) (ha : 5217/10000*ρ < a)
    (hz : 4*(z^2+a*z) ≤ 1-ρ^2) : z < 23/25*ρ := by
  by_contra! he
  have hp : 0 < ρ := by linarith only [hr]
  have ht : 0 ≤ 23/25*ρ := by positivity
  linarith only [hz,pow_le_pow_left₀ ht he 2,
    mul_le_mul ha.le he ht (by linarith only [hp,ha]),
    pow_lt_pow_left₀ hr (by norm_num) (by decide : (2:ℕ) ≠ 0),sq_nonneg ρ]

theorem upper (h : Region ρ a b p q r s) :
    q+r < 23/25*ρ ∧ p+s < 23/25*ρ := by
  have hr : 0 < ρ := by linarith only [h.radius]
  have ha : 0 < a := by linarith only [hr,h.ap]
  have hb : 0 < b := by linarith only [hr,h.bp]
  obtain ⟨hl,hu⟩ := spans h
  unfold tu tv at hl
  unfold uv tv at hu
  constructor
  · apply large_span h.radius h.ap
    linarith only [hl,mul_pos hb h.pp,sq_nonneg p]
  · apply large_span h.radius h.bp
    linarith only [hu,mul_pos ha h.rp,sq_nonneg r]

theorem small_span (h : Region ρ a b p q r s)
    (hq : q+r ≤ ρ/18) : 59*numerator a b p q r s ≤ 18*denominator a b p q r s := by
  have hr : 0 < ρ := by linarith only [h.radius]
  have ha : 0 < a := by linarith only [hr,h.ap]
  have hb : 0 < b := by linarith only [hr,h.bp]
  have hu : q+r ≤ 9/50*a := by linarith only [h.ap,hq,hr]
  have hv : p+s ≤ 9/50*b := by linarith only [h.bp,hq,width h,hr]
  have ht : 0 < tv a b p q r s := add_pos
    (mul_pos (add_pos (add_pos ha h.qp) h.rp) h.rp)
    (mul_pos (add_pos (add_pos hb h.pp) h.sp) h.pp)
  have hu' : 59*((q+r)^2+p^2) ≤ 9*(tu a p q r s+tv a b p q r s) := by
    unfold tu tv
    linarith only [mul_le_mul_of_nonneg_left hu (add_pos h.qp h.rp).le,
      mul_le_mul_of_nonneg_left hv h.pp.le,mul_pos h.pp h.sp]
  have hv' : 59*(r^2+(p+s)^2) ≤ 9*(uv b p q r s+tv a b p q r s) := by
    unfold uv tv
    linarith only [mul_le_mul_of_nonneg_left hv (add_pos h.pp h.sp).le,
      mul_le_mul_of_nonneg_left hu h.rp.le,mul_pos h.qp h.rp]
  have hw' : 59*(q^2+s^2) ≤ 9*(tu a p q r s+uv b p q r s) := by
    unfold tu uv
    linarith only [mul_le_mul_of_nonneg_left hu h.qp.le,
      mul_le_mul_of_nonneg_left hv h.sp.le,mul_pos h.pp h.sp,mul_pos h.qp h.rp]
  unfold numerator denominator
  linarith only [mul_le_mul_of_nonneg_right hu' h.yz.le,
    mul_le_mul_of_nonneg_right hv' h.xy.le,mul_le_mul_of_nonneg_right hw' ht.le]

theorem lower (h : Region ρ a b p q r s) : ρ/18 < q+r := by
  by_contra! he
  have hn : 0 ≤ numerator a b p q r s := by
    have hr : 0 < ρ := by linarith only [h.radius]
    have ha : 0 < a := by linarith only [hr,h.ap]
    have hb : 0 < b := by linarith only [hr,h.bp]
    have ht : 0 < tv a b p q r s := add_pos
      (mul_pos (add_pos (add_pos ha h.qp) h.rp) h.rp)
      (mul_pos (add_pos (add_pos hb h.pp) h.sp) h.pp)
    have hx := h.xy
    have hy := h.yz
    unfold numerator
    positivity
  linarith only [h.share,small_span h he,hn]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
