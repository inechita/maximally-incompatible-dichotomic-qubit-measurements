import QubitMeasurements.Seven.TenWSupportBands

/-! Hold the slope t = s/q fixed. With q+r=R, the sum A+C is
constant in q. In particular both M/q and N/q are affine, and the
combined price is q^5 times a polynomial of degree at most six.
The cancellation below is a polynomial identity, even at zero. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support.Axis
noncomputable section
set_option maxHeartbeats 3500000

variable (f : Frame) (t y z : ℝ)

def bar := f.R*t+f.p
def stem := f.a+y*(f.R-f.p*t)
def brace := f.b*t-y*(f.R-f.p*t)+z*(y*(1+t^2))
def fixed := f.a*f.R+f.b*f.p+y*(f.R^2+f.p^2)
def mass := (f.a+f.b*t)*fixed f y + z*(y*(1+t^2)*fixed f y-stem f t y^2)
def slope := (f.a+f.b*t)*(f.R^2+f.p^2) +
  z*((1+t^2)*(f.a*f.R+f.b*f.p)+2*y*bar f t^2-2*f.a*(f.R-f.p*t))

def floorVal := (5*z*stem f t y+10*z*brace f t y z+10*fixed f y)/4
def tiltVal := 9*f.R^2+7*y*floorVal f t y z
def radial := f.b^2*bar f t^2 - 2*f.a*(2*f.b*f.p*t)*bar f t - (2*f.b*f.p*t)^2
def clipped := 2*f.b*(f.R*t-f.p)*y-y^2*bar f t^2
def denom := (4*y*z*bar f t+2*f.R*(f.p+z*t))*bar f t

def charge (K H m n w v : ℝ) :=
  K*(365/100*d f*J f*f.R^2*v -
    (d f+K)*(J f*(293/125*f.R^2-29/99*(f.a-f.b)^2)*v-3/2*f.b^2*w))*m +
    d f*y*H*J f*v*(365/100*K*m-(d f+K)*(m+y*n))

def evaluate :=
  charge f y (tiltVal f t y z) (floorVal f t y z) (mass f t y z) (slope f t y z)
    (4*f.p*z*(y*radial f t)+f.R*t*denom f t y z*clipped f t y)
    ((4*f.p+2*f.R*t)*denom f t y z)

theorem strip_mass (hs : f.s=f.q*t) (hr : f.r=f.R-f.q) :
    M f y=f.q*mass f t y f.q := by
  unfold M A B C mass fixed stem
  rw [hs,hr]
  ring

theorem strip_slope (hs : f.s=f.q*t) (hr : f.r=f.R-f.q) :
    N f y=f.q*slope f t y f.q := by
  unfold N A B C slope bar
  rw [hs,hr]
  ring

theorem strip_floor (hs : f.s=f.q*t) (hr : f.r=f.R-f.q) :
    lower f y=floorVal f t y f.q := by
  unfold lower A B C floorVal stem brace fixed
  rw [hs,hr]
  ring

theorem strip_radial (hs : f.s=f.q*t) (hr : f.r=f.R-f.q) :
    Z f=f.q^2*radial f t := by
  unfold Z radialTop base offset radial bar
  rw [hs,hr]
  ring

theorem strip_denom (hs : f.s=f.q*t) (hr : f.r=f.R-f.q) :
    V f y=f.q*denom f t y f.q := by
  unfold V L base denom bar
  rw [hs,hr]
  ring

theorem strip_clipped (hs : f.s=f.q*t) (hr : f.r=f.R-f.q) :
    capped f y=f.q^2*clipped f t y := by
  unfold capped L U base signed clipped bar
  rw [hs,hr]
  ring

theorem charge_factor (K H m n w v u : ℝ) :
    2*f.p*f.q*(2*f.q^2)*charge f y K H (f.q*m) (f.q*n) (y*(f.q^2*w)) (f.q*v) +
    f.R*(f.q*t)*(f.q*v)*charge f y K H (f.q*m) (f.q*n) (f.q^2*u) (2*f.q^2) =
    f.q^5*charge f y K H m n
      (4*f.p*f.q*(y*w)+f.R*t*v*u) ((4*f.p+2*f.R*t)*v) := by
  unfold charge
  ring

theorem strip (hs : f.s=f.q*t) (hr : f.r=f.R-f.q) :
    mixed f y=f.q^5*evaluate f t y f.q := by
  have he : f.q+f.r=f.R := by linarith
  have hk : k f y=tiltVal f t y f.q := by
    unfold k tiltVal
    rw [strip_floor f t y hs hr]
  have hb (w v : ℝ) :
      bill f y w v=charge f y (k f y) (lower f y) (M f y) (N f y) w v := rfl
  unfold mixed evaluate
  rw [he,hb,hb,hk,strip_floor f t y hs hr,strip_mass f t y hs hr,
    strip_slope f t y hs hr,strip_denom f t y hs hr,strip_clipped f t y hs hr,
    strip_radial f t hs hr,hs]
  exact charge_factor f t y _ _ _ _ _ _ _

theorem band_floor : Band (floorVal f t y) 2 := by
  have hb := affine_band (f.b*t-y*(f.R-f.p*t)) (y*(1+t^2))
  have hh := ((((coeff 5).times scale_var).times (coeff (stem f t y))).plus
    (((coeff 10).times scale_var).times hb)).plus (coeff (10*fixed f y))
  unfold floorVal
  simp only [div_eq_mul_inv]
  exact hh.times (coeff ((4:ℝ)⁻¹))

theorem band_denom : Band (denom f t y) 1 :=
  ((((coeff (4*y)).times scale_var).times (coeff (bar f t))).plus
    ((coeff (2*f.R)).times ((coeff f.p).plus (scale_var.times (coeff t))))).times
      (coeff (bar f t))

theorem band_evaluate : Band (evaluate f t y) 6 := by
  have hm : Band (mass f t y) 1 :=
    affine_band ((f.a+f.b*t)*fixed f y) (y*(1+t^2)*fixed f y-stem f t y^2)
  have hn : Band (slope f t y) 1 :=
    affine_band ((f.a+f.b*t)*(f.R^2+f.p^2))
      ((1+t^2)*(f.a*f.R+f.b*f.p)+2*y*bar f t^2-2*f.a*(f.R-f.p*t))
  have hh := band_floor f t y
  have hk : Band (tiltVal f t y) 2 :=
    (coeff (9*f.R^2)).plus ((coeff (7*y)).times hh)
  have hv := (coeff (4*f.p+2*f.R*t)).times (band_denom f t y)
  have hw := (((coeff (4*f.p)).times scale_var).times (coeff (y*radial f t))).plus
    (((coeff (f.R*t)).times (band_denom f t y)).times (coeff (clipped f t y)))
  have hg := (((coeff (365/100)).times hk).times hm).minus
    (((coeff (d f)).plus hk).times (hm.plus ((coeff y).times hn)))
  have hp := ((coeff (J f*(293/125*f.R^2-29/99*(f.a-f.b)^2))).times hv).minus
    ((coeff (3/2*f.b^2)).times hw)
  have h₁ := (hk.times (((coeff (365/100*d f*J f*f.R^2)).times hv).minus
    (((coeff (d f)).plus hk).times hp))).times hm
  have h₂ := ((((coeff (d f*y)).times hh).times (coeff (J f))).times hv).times hg
  exact h₁.plus h₂

def left :=
  max 0 ((y*(f.R-f.p*t)-f.b*t)/(y*(1+t^2)))

def right (x : ℝ) := (f.R-x*f.p)/(1+x*t)

def anchor (x p : ℝ) : Frame := ⟨1+x^2,2*x,1-x^2,p,0,1+x^2,0⟩

/-- A single degree-six check in q, with no angular ratio divisions
except at strictly positive denominators. The left cut retains B=0,
and the right cut retains equality in the original slope inequality. -/
def Six : Prop :=
  ∀ x p t y : ℝ, 7/25 < x → x < 561/1000 → 0 < p → 0 < t →
    1/18 < y → y < 23/25 →
    let f := anchor x p
    5217/10000*f.R < f.a → 5217/10000*f.R < f.b →
    f.a*bar f t+f.b*p*t < f.b*f.R →
    left f t y < right f t x →
    Panel 6 (left f t y) (right f t x) (evaluate f t y)

theorem left_cut (hs : f.s=f.q*t) (hr : f.r=f.R-f.q) (g : Slice f y) :
    left f t y < f.q := by
  have hy := g.yp
  have h := g.second
  unfold B at h
  rw [hs,hr] at h
  refine max_lt g.qp ((div_lt_iff₀ (show 0 < y*(1+t^2) by positivity)).mpr ?_)
  apply lt_of_mul_lt_mul_left _ g.qp.le
  linarith only [h]

theorem right_cut (x : ℝ) (hx : 0 < x) (ht : 0 < t)
    (hs : f.s=f.q*t) (hr : f.r=f.R-f.q) (he : x*(f.p+f.s) < f.r) :
    f.q < right f t x := by
  apply (lt_div_iff₀ (show 0 < 1+x*t by positivity)).mpr
  rw [hs,hr] at he
  linarith only [he]

theorem tilt_cut (hs : f.s=f.q*t) (hr : f.r=f.R-f.q)
    (hc : f.R^2=f.a^2+f.b^2) (g : Slice f y) :
    f.a*bar f t+f.b*f.p*t < f.b*f.R := by
  have hh := g.tilt
  rw [hs,hr] at hh
  apply lt_of_mul_lt_mul_left _ (mul_pos g.positive.2.1 g.qp).le
  unfold bar
  linarith only [hh,congrArg (fun w : ℝ => w*f.q*f.R) hc]

theorem six_uniform (hp : Six) : Uniform := by
  intro x h τ σ y _ hb F _ g _ _ _
  let r := F.s/F.q
  have hq : 0 < F.q := g.qp
  have hr : 0 < r := div_pos g.sp hq
  have hs : F.s=F.q*r := (mul_div_cancel₀ F.s hq.ne').symm
  have hw : F.r=F.R-F.q := by simp only [F,frame]; ring
  have hc : x*(F.p+F.s) < F.r := by
    have hh := mul_lt_mul_of_pos_left hb.right g.rp
    simp only [F,frame] at hh ⊢
    linarith only [hh]
  have hx : 0 < x := by linarith only [hb.xl]
  have hl := left_cut F r y hs hw g
  have hu := right_cut F r x hx hr hs hw hc
  have hk := tilt_cut F r y hs hw (circle_frame x h τ σ) g
  have panel : Panel 6 (left F r y) (right F r x) (evaluate F r y) :=
    hp x F.p r y hb.xl hb.xu g.pp hr hb.yl hb.yu g.ap g.bp hk (hl.trans hu)
  rw [strip F r y hs hw]
  exact mul_nonneg (pow_nonneg hq.le 5)
    (panel.nonneg (band_evaluate F r y) hl.le hu.le)

theorem six_sound (hp : Six) : WideNegative :=
  uniform_sound (six_uniform hp)

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support.Axis
