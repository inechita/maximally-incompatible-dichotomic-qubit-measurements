import QubitMeasurements.Seven.TenWSupportAxis

/-! Two-variable interpolation. A table on 12 × 7 sample points
determines the polynomial after the change of variable z = y*q.
Only the signs of the interpolating coefficients are used. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support.Axis
noncomputable section
set_option maxHeartbeats 3600000

def Tensor (l u : ℝ) (P : ℝ → ℝ → ℝ) : Prop :=
  ∃ c : Fin 12 → Fin 7 → ℝ, (∀ i j, 0 ≤ c i j) ∧
    ∀ i : Fin 12, ∀ j : Fin 7, P i.val j.val =
      series (n:=6) 0 1 (fun k => series (n:=11) l u (fun r => c r k) i.val) j.val

theorem Tensor.sound {l u y w : ℝ} {P : ℝ → ℝ → ℝ}
    (h : Tensor l u P) (hy : ∀ w, Band (fun r => P r w) 11)
    (hw : ∀ y, Band (P y) 6) (hl : l ≤ y) (hu : y ≤ u)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 ≤ P y w := by
  obtain ⟨c,hc,he⟩ := h
  let b := fun (r : ℝ) (k : Fin 7) => series (n:=11) l u (fun i => c i k) r
  have hrow (i : Fin 12) : P i.val = series (n:=6) 0 1 (b i.val) :=
    (hw i.val).identify (band_series 0 1 _) (he i)
  have hh : Band (fun r => series (n:=6) 0 1 (b r) w) 11 := by
    apply band_sum Finset.univ (fun k : Fin 7 => fun r =>
      b r k * (w-0)^k.val * (1-w)^(6-k.val))
    intro k
    have hb : Band (fun r => b r k) 11 := band_series l u _
    exact (hb.times (coeff _)).times (coeff _)
  have eq := (hy w).identify hh (fun i => congrFun (hrow i) w)
  have ew := congrFun eq y
  change P y w = series (n:=6) 0 1 (b y) w at ew
  rw [ew]
  apply Finset.sum_nonneg
  intro k _
  have hp : Panel 11 l u (fun r => b r k) :=
    ⟨fun i => c i k,fun i => hc i k,fun _ => rfl⟩
  exact mul_nonneg (mul_nonneg (hp.nonneg (band_series l u _) hl hu)
    (pow_nonneg (sub_nonneg.mpr hw₀) _)) (pow_nonneg (sub_nonneg.mpr hw₁) _)

variable (f : Frame) (t y z : ℝ)

def width := (5*z*stem f t y + 10*z*(f.b*t-y*(f.R-f.p*t)+z*(1+t^2))+10*y*fixed f y)/4
def spanM := y*(f.a+f.b*t)*fixed f y+z*(y*(1+t^2)*fixed f y-stem f t y^2)
def spanN := y*(f.a+f.b*t)*(f.R^2+f.p^2) +
  z*((1+t^2)*(f.a*f.R+f.b*f.p)+2*y*bar f t^2-2*f.a*(f.R-f.p*t))
def foot := (4*y*z*bar f t+2*f.R*(y*f.p+z*t))*bar f t

def planar :=
  charge f 1 (9*f.R^2+7*width f t y z) (width f t y z)
    (spanM f t y z) (y*spanN f t y z)
    (4*f.p*z*(y*radial f t)+f.R*t*foot f t y z*clipped f t y)
    ((4*f.p+2*f.R*t)*foot f t y z)

theorem charge_scale (H m n W v : ℝ) :
    charge f 1 (9*f.R^2+7*(y*H)) (y*H) (y*m) (y*(y*n)) (y*W) (y*v) =
      y^2*charge f y (9*f.R^2+7*y*H) H m n W v := by
  unfold charge
  ring

theorem planar_scale :
    planar f t y (y*z)=y^2*evaluate f t y z := by
  have hh : width f t y (y*z)=y*floorVal f t y z := by
    unfold width floorVal brace
    ring
  have hm : spanM f t y (y*z)=y*mass f t y z := by unfold spanM mass; ring
  have hn : spanN f t y (y*z)=y*slope f t y z := by unfold spanN slope; ring
  have hf : foot f t y (y*z)=y*denom f t y z := by unfold foot denom; ring
  have hw : 4*f.p*(y*z)*(y*radial f t)+f.R*t*(y*denom f t y z)*clipped f t y =
      y*(4*f.p*z*(y*radial f t)+f.R*t*denom f t y z*clipped f t y) := by ring
  have hv : (4*f.p+2*f.R*t)*(y*denom f t y z)=y*((4*f.p+2*f.R*t)*denom f t y z) := by ring
  unfold planar evaluate tiltVal
  rw [hh,hm,hn,hf,hw,hv]
  exact charge_scale f y _ _ _ _ _

theorem planar_band {n : ℕ} {Y Z : ℝ → ℝ} (hn : n ≤ 1)
    (hy : Band Y n) (hz : Band Z 1) :
    Band (fun r => planar f t (Y r) (Z r)) (6+5*n) := by
  have hs : Band (fun r => stem f t (Y r)) n :=
    ((coeff f.a).plus (hy.times (coeff (f.R-f.p*t)))).widen (by omega)
  have hc : Band (fun r => fixed f (Y r)) n :=
    ((coeff (f.a*f.R+f.b*f.p)).plus (hy.times (coeff (f.R^2+f.p^2)))).widen (by omega)
  have hj := (((coeff (f.b*t)).minus (hy.times (coeff (f.R-f.p*t)))).plus
    (hz.times (coeff (1+t^2))))
  have hh : Band (fun r => width f t (Y r) (Z r)) 2 := by
    have h := ((((coeff 5).times hz).times hs).plus (((coeff 10).times hz).times hj)).plus
      (((coeff 10).times hy).times hc)
    unfold width
    simp only [div_eq_mul_inv]
    exact (h.times (coeff ((4:ℝ)⁻¹))).widen (by omega)
  have hm : Band (fun r => spanM f t (Y r) (Z r)) (1+2*n) := by
    have h := ((hy.times (coeff (f.a+f.b*t))).times hc).plus
      (hz.times (((hy.times (coeff (1+t^2))).times hc).minus (hs.raise 2)))
    exact h.widen (by omega)
  have hn₁ : Band (fun r => spanN f t (Y r) (Z r)) (1+n) := by
    have h := ((hy.times (coeff (f.a+f.b*t))).times (coeff (f.R^2+f.p^2))).plus
      (hz.times (((coeff ((1+t^2)*(f.a*f.R+f.b*f.p))).plus
        (((coeff 2).times hy).times (coeff (bar f t^2)))).minus (coeff (2*f.a*(f.R-f.p*t)))))
    exact h.widen (by omega)
  have hf : Band (fun r => foot f t (Y r) (Z r)) (1+n) := by
    have h := (((((coeff 4).times hy).times hz).times (coeff (bar f t))).plus
      ((coeff (2*f.R)).times ((hy.times (coeff f.p)).plus (hz.times (coeff t))))).times
        (coeff (bar f t))
    exact h.widen (by omega)
  have hu : Band (fun r => clipped f t (Y r)) (2*n) := by
    have h := ((coeff (2*f.b*(f.R*t-f.p))).times hy).minus
      ((hy.raise 2).times (coeff (bar f t^2)))
    exact h.widen (by omega)
  have hk := (coeff (9*f.R^2)).plus ((coeff 7).times hh)
  have hv := (coeff (4*f.p+2*f.R*t)).times hf
  have hw := (((coeff (4*f.p)).times hz).times (hy.times (coeff (radial f t)))).plus
    (((coeff (f.R*t)).times hf).times hu)
  have hg := (((coeff (365/100)).times hk).times hm).minus
    (((coeff (d f)).plus hk).times (hm.plus ((coeff 1).times (hy.times hn₁))))
  have hp := ((coeff (J f*(293/125*f.R^2-29/99*(f.a-f.b)^2))).times hv).minus
    ((coeff (3/2*f.b^2)).times hw)
  have h₁ := (hk.times (((coeff (365/100*d f*J f*f.R^2)).times hv).minus
    (((coeff (d f)).plus hk).times hp))).times hm
  have h₂ := ((((coeff (d f*1)).times hh).times (coeff (J f))).times hv).times hg
  exact (h₁.plus h₂).widen (by omega)

def patch (a b d r w : ℝ) :=
  planar f t r ((1-w)*(a+r*b)+w*(r*d))

theorem patch_y (a b d w : ℝ) :
    Band (fun r => patch f t a b d r w) 11 :=
  planar_band f t (by decide : 1 ≤ 1) scale_var
    (((coeff (1-w)).times (affine_band a b)).plus ((coeff w).times (scale_var.times (coeff d))))

theorem patch_w (a b d r : ℝ) :
    Band (patch f t a b d r) 6 :=
  planar_band f t (by decide : 0 ≤ 1) (coeff r)
    ((((coeff 1).minus scale_var).times (coeff (a+r*b))).plus (scale_var.times (coeff (r*d))))

inductive Tiling (P : ℝ → ℝ → ℝ) : ℝ → ℝ → Prop
  | box {l u} : Tensor l u P → Tiling P l u
  | split {l m u} : Tiling P l m → Tiling P m u → Tiling P l u

theorem Tiling.sound {P : ℝ → ℝ → ℝ} {l u r w : ℝ} (h : Tiling P l u)
    (hy : ∀ s, Band (fun z => P z s) 11)
    (hw : ∀ z, Band (P z) 6) (hl : l ≤ r) (hu : r ≤ u)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 ≤ P r w := by
  induction h with
  | box hh => exact hh.sound hy hw hl hu hw₀ hw₁
  | @split a b c _ _ ih₁ ih₂ =>
    rcases le_total r b with h|h
    · exact ih₁ hl h
    · exact ih₂ h hu

theorem projected {a b d l u : ℝ} (h : Tiling (patch f t a b d) l u)
    (hy : 0 < y) (hl : l ≤ y) (hu : y ≤ u)
    (hz : a+y*b < y*z) (hd : z < d) : 0 ≤ evaluate f t y z := by
  have he : y*z < y*d := mul_lt_mul_of_pos_left hd hy
  have hs := sub_pos.mpr (hz.trans he)
  let w := (y*z-(a+y*b))/(y*d-(a+y*b))
  have hw₀ : 0 ≤ w := (div_pos (sub_pos.mpr hz) hs).le
  have hw₁ : w ≤ 1 := (div_le_one hs).mpr (by linarith only [he])
  have hv := h.sound (patch_y f t a b d) (patch_w f t a b d) hl hu hw₀ hw₁
  have e : (1-w)*(a+y*b)+w*(y*d)=y*z := by
    have hh : w*(y*d-(a+y*b))=y*z-(a+y*b) := div_mul_cancel₀ _ hs.ne'
    linarith only [hh]
  unfold patch at hv
  rw [e,planar_scale] at hv
  exact nonneg_of_mul_nonneg_right hv (sq_pos_of_pos hy)

def cutoff (x : ℝ) :=
  if t < x then min (23/25) (f.b*t*(1+x*t)/((x-t)*bar f t)) else 23/25

def bend := f.b*t/(f.R-f.p*t)
def intercept := -(f.b*t)/(1+t^2)
def rate := (f.R-f.p*t)/(1+t^2)

/-- Only x, p and the fixed slope t remain free. Both charts include
the bend if it lies strictly inside the radial interval. -/
def Three : Prop :=
  ∀ x p t : ℝ, 7/25 < x → x < 561/1000 → 0 < p → 0 < t →
    let f := anchor x p
    5217/10000*f.R < f.a → 5217/10000*f.R < f.b →
    f.a*bar f t+f.b*p*t < f.b*f.R →
    Tiling (patch f t 0 0 (right f t x)) 0 (min (bend f t) (cutoff f t x)) ∧
      (bend f t < cutoff f t x →
        Tiling (patch f t (intercept f t) (rate f t) (right f t x))
          (bend f t) (cutoff f t x))

theorem cut_bound {x : ℝ} (hx : 0 < x) (ht : 0 < t) (hp : 0 < f.p)
    (hr : 0 < f.R) (hy : 0 < y) (hu : y < 23/25)
    (hh : left f t y < right f t x) :
    y < cutoff f t x := by
  unfold cutoff
  split
  · rename_i he
    have ha : 0 < bar f t := add_pos (mul_pos hr ht) hp
    refine lt_min hu ((lt_div_iff₀ (mul_pos (sub_pos.mpr he) ha)).mpr ?_)
    unfold left at hh
    have hl := lt_of_le_of_lt (le_max_right _ _) hh
    unfold right at hl
    have hw := (div_lt_div_iff₀ (show 0 < y*(1+t^2) by positivity)
      (show 0 < 1+x*t by positivity)).mp hl
    unfold bar
    linarith only [hw]
  · exact hu

theorem three_uniform (h : Three) : Uniform := by
  intro x h₀ τ σ y _ hb F _ g _ _ _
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
  have hk := tilt_cut F r y hs hw (circle_frame x h₀ τ σ) g
  have hf := cut_bound F r y hx hr g.pp g.rp g.yp hb.yu (hl.trans hu)
  obtain ⟨h₁,h₂⟩ := h x F.p r hb.xl hb.xu g.pp hr g.ap g.bp hk
  rw [strip F r y hs hw]
  apply mul_nonneg (pow_nonneg hq.le 5)
  rcases le_or_gt y (bend F r) with he|he
  · refine projected F r y F.q (a:=0) (b:=0) (d:=right F r x)
      (l:=0) (u:=min (bend F r) (cutoff F r x)) h₁ g.yp g.yp.le
        (le_min he hf.le) ?_ hu
    simpa using mul_pos g.yp hq
  · refine projected F r y F.q (a:=intercept F r) (b:=rate F r) (d:=right F r x)
      (l:=bend F r) (u:=cutoff F r x) (h₂ (he.trans hf)) g.yp he.le hf.le ?_ hu
    have hy := g.yp
    unfold left at hl
    have hv := (div_lt_iff₀ (show 0 < y*(1+r^2) by positivity)).mp
      (lt_of_le_of_lt (le_max_right _ _) hl)
    unfold intercept rate
    rw [← mul_div_assoc y (F.R-F.p*r) (1+r^2),← add_div]
    apply (div_lt_iff₀ (show 0 < 1+r^2 by positivity)).mpr
    linarith only [hv]

theorem three_sound (h : Three) : WideNegative :=
  uniform_sound (three_uniform h)

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar.Support.Axis
