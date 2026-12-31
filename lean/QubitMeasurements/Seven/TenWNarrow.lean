import QubitMeasurements.Seven.TenWPanels

/-! The planar share has an exact two-span upper bound. For a narrow
second span, one affine Cauchy weight closes the entire first span. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
local notation "V₃" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3300000
noncomputable section

variable {ρ a b p q r s z M N : ℝ}

theorem span_share (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    numerator a b p q r s * ((a+(q+r))*(b+(p+s))) ≤
      denominator a b p q r s * ((q+r)*(b+(p+s))+(p+s)*(a+(q+r))) := by
  apply sub_nonneg.mp
  have he :
      denominator a b p q r s * ((q+r)*(b+(p+s))+(p+s)*(a+(q+r))) -
      numerator a b p q r s * ((a+(q+r))*(b+(p+s))) =
      a*q*r*(p+s)*((a+(q+r))^2+p^2) +
      b*p*s*(q+r)*((b+(p+s))^2+r^2) +
      a*b*p*r*(a*s+b*q+2*((q+r)*s+q*p)) := by
    unfold denominator numerator tu uv tv
    ring
  rw [he]
  positivity

def affineWeight (z : ℝ) := 45/100 + 54/100*z
def spanTop (z : ℝ) := 1 + 202/100*z + 2/100*z^2
def spanGain (z : ℝ) :=
  365/100*affineWeight z*(1+z)-(1+affineWeight z)*spanTop z

theorem span_gain (hz : 0 ≤ z) (hu : z ≤ 2) : 0 ≤ spanGain z := by
  unfold spanGain affineWeight spanTop
  linarith only [hz,sq_nonneg z,mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg z)]

theorem narrow_share (ha : 0 < a) (hb : 0 < b) (_hQ : 0 < q) (hP : 0 < p)
    (hm : 0 < M) (hz : 0 < z) (he : a*z=q) (hc : 50*p*a ≤ b*q)
    (hs : N*((a+q)*(b+p)) ≤ M*(q*(b+p)+p*(a+q))) :
    (M+N)*(1+z) ≤ M * spanTop z := by
  have hd : 50*p ≤ z*(b+p) := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hc,congrArg (fun t : ℝ => t*b) he,mul_pos (mul_pos ha hz) hP]
  apply le_of_mul_le_mul_left _ (mul_pos ha (add_pos hb hP))
  unfold spanTop
  rw [← he] at hs
  linarith only [hs,mul_nonneg (sub_nonneg.mpr hd)
    (mul_pos (mul_pos ha hm) (add_pos zero_lt_one hz)).le]

theorem span_margin (hz : 0 ≤ z) (hu : z ≤ 2) (hρ : 0 < ρ)
    (ha : 5217/10000*ρ < a) (hb : 5217/10000*ρ < b) (hc : ρ^2=a^2+b^2) :
    0 ≤ affineWeight z*(365/100*ρ^2 -
      (1+affineWeight z)*(293/125*ρ^2-29/99*(a-b)^2)) +
      4*a^2*z*spanGain z := by
  have hw : 0 < affineWeight z := by unfold affineWeight; positivity
  have hg := span_gain hz hu
  have h1 : 0 ≤ (z-1/2)^2*((z-1/2)+1/2) :=
    mul_nonneg (sq_nonneg _) (by linarith only [hz])
  have h2 := mul_nonneg (sq_nonneg (z-1/2)) (mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ z+1 by positivity))
  rcases le_total a (55/100*ρ) with hl | hl
  · have hh : 831/1000*ρ ≤ b := by
      apply le_of_sq_le_sq _ (by linarith only [hb,hρ])
      linarith only [hc,pow_le_pow_left₀ (by linarith only [ha,hρ]) hl 2,sq_nonneg ρ]
    have he : 293/125*ρ^2-29/99*(a-b)^2 ≤ 2321/1000*ρ^2 := by
      linarith only [pow_le_pow_left₀ (by positivity)
        (show 281/1000*ρ ≤ b-a by linarith only [hh,hl]) 2,sq_nonneg ρ]
    have hA : 272/1000*ρ^2 ≤ a^2 := by
      linarith only [pow_le_pow_left₀ (by positivity) ha.le 2,sq_nonneg ρ]
    have h0 : 0 ≤ affineWeight z*(365/100-(1+affineWeight z)*(2321/1000)) +
        4*(272/1000)*z*spanGain z := by
      unfold spanGain spanTop affineWeight
      linarith only [h1,h2,sq_nonneg (z-1/2),sq_nonneg (z-1/2-1/10)]
    linarith only [mul_nonneg h0 (sq_nonneg ρ),mul_le_mul_of_nonneg_left he
      (mul_pos hw (add_pos zero_lt_one hw)).le,mul_le_mul_of_nonneg_right hA (mul_nonneg hz hg)]
  · have hA : 300/1000*ρ^2 ≤ a^2 := by
      linarith only [pow_le_pow_left₀ (by positivity) hl 2,sq_nonneg ρ]
    have h0 : 0 ≤ affineWeight z*(365/100-(1+affineWeight z)*(2344/1000)) +
        4*(300/1000)*z*spanGain z := by
      unfold spanGain spanTop affineWeight
      linarith only [h1,h2,sq_nonneg (z-1/2),sq_nonneg (z-1/2+1/10)]
    linarith only [mul_nonneg h0 (sq_nonneg ρ),mul_nonneg (sq_nonneg (a-b))
      (mul_pos hw (add_pos zero_lt_one hw)).le,mul_le_mul_of_nonneg_right hA (mul_nonneg hz hg)]

theorem narrow_price {D : ℝ} (hρ : 0 < ρ) (ha : 5217/10000*ρ < a)
    (hb : 5217/10000*ρ < b) (hc : ρ^2=a^2+b^2)
    (hd : 0 < D) (hm : 0 < M) (hz : 0 < z) (hu : z ≤ 2)
    (hs : (M+N)*(1+z) ≤ M*spanTop z)
    (hL : 4*a^2*z*(1+z)*D ≤ M^2) :
    sufficesAt ρ a b M N D 0 (affineWeight z) := by
  have hw : 0 < affineWeight z := by unfold affineWeight; positivity
  have hh : 0 < a := by linarith only [ha,hρ]
  have hg := span_gain hz.le hu
  have hi := mul_nonneg (span_margin hz.le hu hρ ha hb hc)
    (mul_pos hd (add_pos zero_lt_one hz)).le
  have he := mul_le_mul_of_nonneg_right hL hg
  unfold spanGain at he hi
  have hx := mul_le_mul_of_nonneg_left hs (mul_pos hm (add_pos zero_lt_one hw)).le
  unfold sufficesAt budget
  apply le_of_mul_le_mul_left _ (add_pos zero_lt_one hz)
  have hp := (mul_pos hρ (add_pos hρ hh)).le
  linarith only [mul_nonneg hp hi,mul_le_mul_of_nonneg_left he hp,mul_le_mul_of_nonneg_left hx hp]

theorem Region.narrow (g : Region ρ a b p q r s) (hw : 50*(p+s)*a ≤ b*(q+r)) :
    Certificate ρ a b p q r s := by
  have hρ : 0 < ρ := by linarith only [g.radius]
  have ha : 0 < a := by linarith only [g.ap,hρ]
  have hb : 0 < b := by linarith only [g.bp,hρ]
  have hq := add_pos g.qp g.rp
  let z := (q+r)/a
  have hz : 0 < z := div_pos hq ha
  have he : a*z = q+r := mul_div_cancel₀ _ ha.ne'
  have hu : z ≤ 2 := by
    apply (div_le_iff₀ ha).mpr
    linarith only [(Polar.upper g).1,g.ap,hρ]
  have hd := g.triple_pos.1
  have ht : 0 < tv a b p q r s := add_pos
    (mul_pos (add_pos (add_pos ha g.qp) g.rp) g.rp)
    (mul_pos (add_pos (add_pos hb g.pp) g.sp) g.pp)
  have hm : 0 < denominator a b p q r s :=
    add_pos (mul_pos g.xy g.yz) (mul_pos (add_pos g.xy g.yz) ht)
  have hs := narrow_share ha hb hq (add_pos g.pp g.sp) hm hz he hw
    (span_share ha hb g.pp g.qp g.rp g.sp)
  have hL := (Polar.spans g).1
  unfold tu tv at hL
  have hx : 4*a^2*z*(1+z) ≤ 1-ρ^2 := by
    rw [show 4*a^2*z*(1+z) = 4*(a*(a*z)+(a*z)^2) by ring,he]
    linarith only [hL,mul_pos hb g.pp,sq_nonneg p]
  refine ⟨0, affineWeight z, Or.inl ⟨0,le_rfl,by simpa using g.base_pos.le,by norm_num⟩,
    by unfold affineWeight; positivity, ?_⟩
  exact narrow_price hρ g.ap g.bp g.radial hd hm hz hu hs
    ((mul_le_mul_of_nonneg_right hx hd.le).trans g.unit.le)

theorem narrow_strict {d : Site} {x : Fin 7 → V₃}
    (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hw : 50*(Tail.p x+Tail.s x)*‖Y x‖ ≤ ‖C x‖*(Tail.q x+Tail.r x)) :
    normSum x < benchmark := by
  by_contra! hl
  exact hl.not_gt (safe hd h ((region hd h hl).narrow hw))

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
