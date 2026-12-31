import QubitMeasurements.Seven.TenQuintFrame
import QubitMeasurements.Seven.TenQuintSheet09
import QubitMeasurements.Seven.TenReduced83

/-! Certify the price inequality directly on the native frame.
The contact slack, right cap and tilt are restored with their actual signs. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
open Displacement Displacement.Double Tail.Polar Tail.Polar.Support Tail.Polar.Support.Axis
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 16384

variable {x h τ σ y p q t : ℝ} {f : Frame}

theorem reduce_price (i j l : ℕ)
    (hr : f.R=1+x^2) (ha : f.a=2*x) (hb : f.b=1-x^2)
    (hx : 0 ≤ testAt x p t q y i j l)
    (hB : 0 ≤ f.b*t-f.R*y*(1-p*t)+q*f.R*y*(1+t^2))
    (hC : 0 ≤ 1-x*p-q*(1+x*t))
    (hT : 0 ≤ f.b-f.a*(t+p)-f.b*p*t)
    (hM : 0 < totalM f p t q y) (hK : 0 < tiltPrice f p t q y)
    (hV : 0 < axisWeight p t q y) : 0 ≤ value f p t q y := by
  have hu : 0 < f.R := by rw [hr]; positivity
  have hh : 0 ≤ value f p t q y -
      (totalM f p t q y * axisWeight p t q y * f.R^3 * (f.R+tiltPrice f p t q y)) *
      (((i:ℝ)*(f.b*t-f.R*y*(1-p*t)+q*f.R*y*(1+t^2)) +
        (j:ℝ)*(1-x*p-q*(1+x*t))+(l:ℝ)*(f.b-f.a*(t+p)-f.b*p*t))/1000) := by
    unfold value balance tiltPrice height totalM totalN rebate
    rw [hr,ha,hb]
    exact hx
  have hz := sub_nonneg.mp hh
  exact le_trans (by positivity) hz

theorem range_x (_hx : 7/25 < x) (ha : 5217/10000*(1+x^2) < 2*x) :
    9/32 < x := by
  by_contra! hw
  linarith only [ha,sq_nonneg (x-9/32),hw]

theorem recover (h₀ : f.R=1+x^2) (h₁ : f.a=2*x) (h₂ : f.b=1-x^2)
    (g : Slice f y) (hx : 7/25 < x) (hx' : x < 561/1000)
    (hy : y < 23/25) (hcap : x*(f.p+f.s) < f.r)
    (hr : f.r=f.R-f.q) (hs : f.s=f.q*t) (hp : f.p=f.R*p) (hq : f.q=f.R*q)
    (hc : f.R^2=f.a^2+f.b^2) : 0 ≤ evaluate f t y f.q := by
  have hR := g.rp
  have hq' := g.qp
  have ht := pos_of_mul_pos_right (hs ▸ g.sp : 0 < f.q*t) hq'.le
  have hp' := pos_of_mul_pos_right (hp ▸ g.pp : 0 < f.R*p) hR.le
  have hq₀ := pos_of_mul_pos_right (hq ▸ g.qp : 0 < f.R*q) hR.le
  have hq₁ : q < 1 := by
    have hw := g.rr
    rw [hr,hq] at hw
    exact (mul_lt_mul_iff_right₀ hR).mp (by linarith only [hw])
  have hB : 0 < f.b*t-f.R*y*(1-p*t)+q*f.R*y*(1+t^2) := by
    have hm := g.second
    unfold B at hm
    rw [hs,hr,hp] at hm
    apply pos_of_mul_pos_right _ hq'.le
    rw [hq] at hm ⊢
    linarith only [hm]
  have hC : 0 < 1-x*p-q*(1+x*t) := by
    rw [hp,hs,hr,hq] at hcap
    apply pos_of_mul_pos_right _ hR.le
    linarith only [hcap]
  have hT : 0 < f.b-f.a*(t+p)-f.b*p*t := by
    have hw := tilt_cut f t y hs hr hc g
    unfold bar at hw
    rw [hp] at hw
    apply pos_of_mul_pos_right _ hR.le
    linarith only [hw]
  have hl : 9/32 < x := by
    apply range_x hx
    rw [← h₀,← h₁]
    exact g.ap
  have hL : t+p < 33/20 := by
    apply lt_of_mul_lt_mul_left _ g.positive.1.le
    have hz := mul_pos (mul_pos g.positive.2.1 hp') ht
    rw [h₁] at hT ⊢
    rw [h₂] at hT hz
    linarith only [hT,hz,hl,sq_nonneg (x-9/32)]
  have he := part x p t q y (by
    unfold Cell.cover
    norm_num
    exact ⟨by linarith,by linarith,hp'.le,by linarith,ht.le,by linarith,hq₀.le,hq₁.le,
      g.yp.le,hy.le⟩)
  obtain ⟨i,j,l,h⟩ := he
  have hm := g.positive.2.2.2.2.1
  rw [strip_mass f t y hs hr,scale_M hp hq] at hm
  have hm' := pos_of_mul_pos_right (pos_of_mul_pos_right hm hq'.le) hR.le
  have hv : 0 < axisWeight p t q y := by
    have hy' := g.yp
    unfold axisWeight divisor
    positivity
  have hk : 0 < tiltPrice f p t q y := by
    have he' := (positives g).2.1
    unfold k at he'
    rw [strip_floor f t y hs hr] at he'
    apply pos_of_mul_pos_right _ hR.le
    unfold tiltPrice
    linarith only [he',scale_H (y:=y) (t:=t) hp hq]
  rw [scale hp hq hc]
  exact mul_nonneg (by have ha := g.positive.1; positivity)
    (reduce_price i j l h₀ h₁ h₂ h hB.le hC.le hT.le hm' hk hv)

theorem uniform : Uniform := by
  intro x h τ σ y _ hb f _ g _ _ _
  let t := f.s/f.q
  have hs : f.s=f.q*t := (mul_div_cancel₀ f.s g.qp.ne').symm
  have hr : f.r=f.R-f.q := by simp only [f,frame]; ring
  have he : x*(f.p+f.s)<f.r := by
    have hh := mul_lt_mul_of_pos_left hb.right g.rp
    simp only [f,frame] at hh ⊢
    linarith only [hh]
  have hp : f.p=f.R*(h*σ) := by simp only [f,frame]; ring
  have hq : f.q=f.R*τ := rfl
  rw [strip f t y hs hr]
  exact mul_nonneg (pow_nonneg g.qp.le _)
    (recover rfl rfl rfl g hb.xl hb.xu hb.yu he hr hs hp hq (circle_frame x h τ σ))

theorem wide : WideNegative := uniform_sound uniform

theorem strict {d : Site} (h : d = site1794 ∨ d = site2170) :
    Nine.Canonical (· < R 7) d.key := by
  apply (exclusion_iff d).mpr
  intro y hy
  exact (wide_strict wide h hy).trans_le benchmark_le_R

variable {u : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed {d : Site} (h : d = site1794 ∨ d = site2170)
    (π : Equiv.Perm (Fin 7)) (δ : Fin 7 → ℤˣ) (hc : maxSignedSum u ≤ 1)
    (he : Transport.Exact u (Transport.mask π δ (unpack d.key))) :
    normSum u < R 7 :=
  Nine.signed (strict h) π δ hc he

theorem ratio {d : Site} (h : d = site1794 ∨ d = site2170)
    (π : Equiv.Perm (Fin 7)) (δ : Fin 7 → ℤˣ) (hn : u ≠ 0)
    (he : Thirteen.SixContacts.AtMax u (Transport.mask π δ (unpack d.key))) :
    normSum u / maxSignedSum u < R 7 :=
  Nine.signed_ratio (strict h) π δ hn he

end
end QubitSettings.Seven.Census.Deletion.Ten.Quint
