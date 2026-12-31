import QubitMeasurements.Seven.TenWBridge

/-! Degree bookkeeping in the scale y. All bounds allow leading
coefficients to vanish. In particular they include zero polynomials. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 2700000
noncomputable section

def Band (g : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ y, p.eval y = g y

theorem coeff (c : ℝ) : Band (fun _ => c) 0 :=
  ⟨Polynomial.C c,by simp,by simp⟩

theorem scale_var : Band (fun x => x) 1 :=
  ⟨Polynomial.X,by simp,by simp⟩

variable {g k : ℝ → ℝ} {n m : ℕ}

theorem Band.widen (h : Band g n) (he : n ≤ m) : Band g m := by
  obtain ⟨p,hp,hg⟩ := h
  exact ⟨p,hp.trans he,hg⟩

theorem Band.plus (h : Band g n) (l : Band k m) :
    Band (fun x => g x+k x) (max n m) := by
  obtain ⟨p,hp,hg⟩ := h
  obtain ⟨q,hq,hk⟩ := l
  exact ⟨p+q,Polynomial.natDegree_add_le_of_le hp hq,
    by intro x; rw [Polynomial.eval_add,hg,hk]⟩

theorem Band.minus (h : Band g n) (l : Band k m) :
    Band (fun x => g x-k x) (max n m) := by
  obtain ⟨p,hp,hg⟩ := h
  obtain ⟨q,hq,hk⟩ := l
  exact ⟨p-q,Polynomial.natDegree_sub_le_of_le hp hq,
    by intro x; rw [Polynomial.eval_sub,hg,hk]⟩

theorem Band.times (h : Band g n) (l : Band k m) :
    Band (fun x => g x*k x) (n+m) := by
  obtain ⟨p,hp,hg⟩ := h
  obtain ⟨q,hq,hk⟩ := l
  exact ⟨p*q,Polynomial.natDegree_mul_le_of_le hp hq,
    by intro x; rw [Polynomial.eval_mul,hg,hk]⟩

theorem Band.raise (h : Band g n) (d : ℕ) :
    Band (fun x => g x ^ d) (d*n) := by
  obtain ⟨p,hp,hg⟩ := h
  exact ⟨p^d,Polynomial.natDegree_pow_le_of_le d hp,
    by intro x; rw [Polynomial.eval_pow,hg]⟩

theorem affine_band (u v : ℝ) : Band (fun y => u+y*v) 1 :=
  (coeff u).plus (scale_var.times (coeff v))

variable (f : Frame)

theorem band_A : Band (A f) 1 := affine_band (f.a*f.q) ((f.q+f.r)*f.q-f.p*f.s)

theorem band_B : Band (B f) 1 := affine_band (f.b*f.s) ((f.p+f.s)*f.s-f.q*f.r)

theorem band_C : Band (C f) 1 :=
  affine_band (f.a*f.r+f.b*f.p) ((f.q+f.r)*f.r+(f.p+f.s)*f.p)

theorem band_D : Band (D f) 3 :=
  ((band_A f).times (band_B f)).times (band_C f)

theorem band_M : Band (M f) 2 :=
  ((band_A f).times (band_B f)).plus (((band_A f).plus (band_B f)).times (band_C f))

theorem band_N : Band (N f) 1 :=
  (((coeff ((f.q+f.r)^2+f.p^2)).times (band_B f)).plus
    ((coeff (f.q^2+f.s^2)).times (band_C f))).plus
      ((coeff (f.r^2+(f.p+f.s)^2)).times (band_A f))

/-- Common bound. A constant denominator takes n = 0, and an
affine radial denominator takes n = 1. -/
theorem band_test (hw : Band g (2+n)) (hv : Band k n) :
    Band (fun y => discriminant f y (g y) (k y)) (2*(5+n)) := by
  have hx : Band (fun y => head f y (g y) (k y)) (5+n) := by
    have h := (((coeff (J f*(293/125*f.R^2-29/99*(f.a-f.b)^2))).times hv).minus
      ((coeff (3/2*f.b^2)).times hw)).times (band_D f)
    exact h.widen (by omega)
  have hy : Band (fun y => tail f y (k y)) (5+n) :=
    ((coeff (J f)).times ((scale_var.times (band_M f)).times
      ((band_M f).plus (scale_var.times (band_N f))))).times hv
  have hz : Band (fun y => total f y (k y)) (5+n) :=
    ((coeff (365/100*J f)).times (((coeff (f.R^2)).times (band_D f)).plus
      (scale_var.times ((band_M f).raise 2)))).times hv
  have hh := ((((hz.minus hx).minus hy).raise 2).minus
    (((coeff 4).times hx).times hy))
  exact hh.widen (by omega)

theorem band_zero : Band (fun y => discriminant f y 0 1) 10 :=
  band_test f ((coeff 0).widen (by decide : 0 ≤ 2+0)) (coeff 1)

theorem band_stationary : Band (fun y => discriminant f y (U f^2) (2*L f^2)) 10 :=
  band_test f ((coeff (U f^2)).widen (by decide : 0 ≤ 2+0)) (coeff (2*L f^2))

theorem band_capped : Band (fun y => discriminant f y (capped f y) (2*f.q^2)) 10 := by
  have h : Band (capped f) (2+0) :=
    ((coeff (2*U f*f.q)).times scale_var).minus
      ((scale_var.raise 2).times (coeff (L f^2)))
  exact band_test f h (coeff (2*f.q^2))

theorem band_radial : Band (fun y => discriminant f y (y*Z f) (V f y)) 12 := by
  have h : Band (V f) 1 :=
    ((((coeff 4).times scale_var).times (coeff (L f))).plus
      (coeff (2*f.R*(f.p+f.s)))).times (coeff (L f))
  exact band_test f ((scale_var.times (coeff (Z f))).widen (by decide : 1+0 ≤ 2+1)) h

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar

/-! Sample equalities certify the polynomial, not its sign. It is
the nonnegative Bernstein coefficients that imply the interval bound.
Binomial factors are absorbed into the coefficients. Both ends of the
interval are included and sample locations are allowed outside it. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 2800000
noncomputable section

variable {g k : ℝ → ℝ} {n : ℕ} {l u y : ℝ}

theorem Band.identify (hg : Band g n) (hk : Band k n)
    (hs : ∀ i : Fin (n+1), g i.val = k i.val) : g = k := by
  obtain ⟨p,hp,he⟩ := hg
  obtain ⟨q,hq,hf⟩ := hk
  have hi : Function.Injective (fun i : Fin (n+1) => (i.val : ℝ)) := by
    intro i j hh
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at hh
    exact_mod_cast hh
  have hh := Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q hi
    (by intro i; exact (he _).trans ((hs i).trans (hf _).symm))
    (by rw [Fintype.card_fin]; omega)
  subst q
  funext x
  exact (he x).symm.trans (hf x)

theorem band_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Band (f i) n) : Band (fun z => ∑ i ∈ s, f i z) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (coeff 0).widen (Nat.zero_le n)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((hf i).plus ih).widen (by omega)

def series (l u : ℝ) (c : Fin (n+1) → ℝ) (z : ℝ) :=
  ∑ i : Fin (n+1), c i * (z-l)^i.val * (u-z)^(n-i.val)

theorem band_series (l u : ℝ) (c : Fin (n+1) → ℝ) : Band (series l u c) n := by
  apply band_sum Finset.univ (fun i : Fin (n+1) => fun z =>
    c i * (z-l)^i.val * (u-z)^(n-i.val))
  intro i
  have h := ((coeff (c i)).times ((scale_var.minus (coeff l)).raise i.val)).times
    (((coeff u).minus scale_var).raise (n-i.val))
  exact h.widen (by simp; omega)

def Panel (n : ℕ) (l u : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ c : Fin (n+1) → ℝ, (∀ i, 0 ≤ c i) ∧
    ∀ i : Fin (n+1), g i.val = series l u c i.val

theorem Panel.nonneg (h : Panel n l u g) (hg : Band g n)
    (hl : l ≤ y) (hu : y ≤ u) : 0 ≤ g y := by
  obtain ⟨c,hc,he⟩ := h
  rw [hg.identify (band_series l u c) he]
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (hc i) (pow_nonneg (sub_nonneg.mpr hl) _))
    (pow_nonneg (sub_nonneg.mpr hu) _)

theorem Panel.either {α β : ℝ}
    (h : Panel n l u (fun z => α*g z + β*k z))
    (hg : Band g n) (hk : Band k n)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hp : 0 < α+β) (hl : l ≤ y) (hu : y ≤ u) :
    0 ≤ g y ∨ 0 ≤ k y := by
  have hs := (((coeff α).times hg).plus ((coeff β).times hk)).widen
    (show max (0+n) (0+n) ≤ n by omega)
  exact overlap ha hb hp (h.nonneg hs hl hu)

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar

/-! The strict tilt forces a positive radial payment on every
admissible ray. A fixed mixture of the two relevant discriminants may
certify an entire interval crossing a change in the larger price. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 3000000
noncomputable section

def radialSign (f : Frame) (y : ℝ) := discriminant f y (y*Z f) (V f y)
def stationarySign (f : Frame) (y : ℝ) := discriminant f y (U f^2) (2*L f^2)
def endSign (f : Frame) (y : ℝ) := discriminant f y (capped f y) (2*f.q^2)

variable {f : Frame} {y l u : ℝ}

theorem circle_frame (x h τ σ : ℝ) :
    (frame x h τ σ).R^2 = (frame x h τ σ).a^2 + (frame x h τ σ).b^2 := by
  simp only [frame]
  ring

theorem Slice.Z_pos (g : Slice f y) (hr : f.R^2 = f.a^2+f.b^2) : 0 < Z f := by
  have hb := g.positive.2.1
  have ht : f.a*L f+f.b*f.p*f.s < f.b*f.q*(f.q+f.r) := by
    apply lt_of_mul_lt_mul_left _ hb.le
    unfold L base
    linarith only [g.tilt,congrArg (fun z : ℝ => z*f.q*(f.q+f.r)) hr]
  have he : Z f = U f^2+4*f.b*f.p*f.s*
      (f.b*f.q*(f.q+f.r)-(f.a*L f+f.b*f.p*f.s)) := by
    unfold Z U L radialTop signed offset base
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos
    (mul_pos (mul_pos (mul_pos (by norm_num) hb) g.pp) g.sp) (sub_pos.mpr ht))

theorem Slice.L_pos (g : Slice f y) : 0 < L f :=
  add_pos (mul_pos (add_pos g.qp g.rr) g.sp) (mul_pos g.qp g.pp)

theorem Slice.radial (g : Slice f y) (hr : f.R^2 = f.a^2+f.b^2)
    (hd : 0 ≤ radialSign f y) : RayTest f y := by
  have hv : 0 < V f y := mul_pos (add_pos
    (mul_pos (mul_pos (by norm_num) g.yp) g.L_pos)
    (mul_pos (mul_pos (by norm_num) g.rp) (add_pos g.pp g.sp))) g.L_pos
  exact Or.inr (Or.inr (Or.inr ⟨(mul_pos g.yp (g.Z_pos hr)).le,hv,hd⟩))

theorem Slice.stationary (g : Slice f y)
    (hu : 0 ≤ U f) (hs : U f*f.q ≤ y*L f^2)
    (hd : 0 ≤ stationarySign f y) : RayTest f y :=
  Or.inr (Or.inl ⟨hu,hs,sq_nonneg _,mul_pos (by norm_num) (sq_pos_of_pos g.L_pos),hd⟩)

theorem Slice.endpoint (g : Slice f y)
    (hs : y*L f^2 ≤ U f*f.q) (hd : 0 ≤ endSign f y) : RayTest f y := by
  have hw : 0 ≤ capped f y := by
    unfold capped
    linarith only [mul_le_mul_of_nonneg_left hs g.yp.le,sq_nonneg (y*L f)]
  exact Or.inr (Or.inr (Or.inl ⟨hw,mul_pos (by norm_num) (sq_pos_of_pos g.qp),hd⟩))

def Blend (l u : ℝ) (g k : ℝ → ℝ) : Prop :=
  ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α+β ∧
    Panel 12 l u (fun z => α*g z + β*k z)

def Cell (f : Frame) (l u : ℝ) : Prop :=
  Panel 12 l u (radialSign f) ∨
  (0 ≤ U f ∧ U f*f.q ≤ l*L f^2 ∧ Blend l u (radialSign f) (stationarySign f)) ∨
  (u*L f^2 ≤ U f*f.q ∧ Blend l u (radialSign f) (endSign f))

theorem Cell.sound (h : Cell f l u) (hr : f.R^2 = f.a^2+f.b^2) (g : Slice f y)
    (hl : l ≤ y) (hu : y ≤ u) : RayTest f y := by
  have hx : Band (radialSign f) 12 := band_radial f
  rcases h with h | ⟨ht,he,α,β,ha,hb,hp,k⟩ | ⟨he,α,β,ha,hb,hp,k⟩
  · exact g.radial hr (h.nonneg hx hl hu)
  · have hz : Band (stationarySign f) 12 := (band_stationary f).widen (by decide)
    rcases Panel.either k hx hz ha hb hp hl hu with hr'|hi
    · exact g.radial hr hr'
    · exact g.stationary ht (he.trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))) hi
  · have hz : Band (endSign f) 12 := (band_capped f).widen (by decide)
    rcases Panel.either k hx hz ha hb hp hl hu with hr'|hi
    · exact g.radial hr hr'
    · exact g.endpoint ((mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans he) hi

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar

/-! Checked closed subdivision. A node may use a discriminant panel,
an exact incompatible sign, or both children. A midpoint belongs to
both children. Coverage of the remaining four parameters is separate. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
local notation "Vec₃" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3000000
noncomputable section

def Vacant (f : Frame) (l u : ℝ) : Prop :=
  Panel 1 l u (fun y => 0-A f y) ∨
  Panel 1 l u (fun y => 0-B f y) ∨
  Panel 2 l u (fun y => 153*M f y-500*y*N f y) ∨
  Panel 5 l u (fun y => (509/1000*f.R)^2*D f y-y*M f y^2) ∨
  Panel 5 l u (fun y => 4*y*M f y^2-21*f.R^2*D f y)

variable {f : Frame} {y l u : ℝ}

theorem Vacant.sound (h : Vacant f l u) (g : Slice f y) (hl : l ≤ y) (hu : y ≤ u) :
    False := by
  rcases h with h|h|h|h|h
  · have hh := h.nonneg ((coeff 0).minus (band_A f)) hl hu
    linarith only [hh,g.first]
  · have hh := h.nonneg ((coeff 0).minus (band_B f)) hl hu
    linarith only [hh,g.second]
  · have hh := h.nonneg (((coeff 153).times (band_M f)).minus
      (((coeff 500).times scale_var).times (band_N f))) hl hu
    linarith only [hh,g.share]
  · have hh := h.nonneg (((coeff ((509/1000*f.R)^2)).times (band_D f)).minus
      (scale_var.times ((band_M f).raise 2))) hl hu
    linarith only [hh,g.low]
  · have hh := h.nonneg ((((coeff 4).times scale_var).times ((band_M f).raise 2)).minus
      ((coeff (21*f.R^2)).times (band_D f))) hl hu
    linarith only [hh,g.high]

inductive Cover (f : Frame) : ℝ → ℝ → Prop
  | good {a b : ℝ} : Cell f a b → Cover f a b
  | out {a b : ℝ} : Vacant f a b → Cover f a b
  | split {a b c : ℝ} : Cover f a b → Cover f b c → Cover f a c

theorem Cover.sound (h : Cover f l u) (hr : f.R^2 = f.a^2+f.b^2) (g : Slice f y) :
    l ≤ y → y ≤ u → RayTest f y := by
  induction h with
  | good he => exact he.sound hr g
  | out he => exact fun hl hu => (he.sound g hl hu).elim
  | @split a b c _ _ ih ij =>
    intro hl hu
    rcases le_total y b with hy|hy
    · exact ih hl hy
    · exact ij hy hu

def View (x h τ σ : ℝ) : Prop :=
  7/25 < x ∧ x < 561/1000 ∧ 0 < h ∧ h < 5/3 ∧
  0 < τ ∧ τ < 1 ∧ 0 < σ ∧ σ < 1 ∧ x*h < 1-τ ∧
  let f := frame x h τ σ
  5217/10000*f.R < f.a ∧ 5217/10000*f.R < f.b ∧
    (f.a*f.q+f.b*f.s)*(f.a*(f.q+f.r)+f.b*f.p) < f.R^2*f.q*(f.q+f.r)

/-- One quantified family of univariate certificates remains. -/
def Four : Prop :=
  ∀ x h τ σ, View x h τ σ → Cover (frame x h τ σ) (1/18) (min (23/25) (23/25/h))

theorem covered (hc : Four) : Coverage := by
  intro x h τ σ y hb g
  have hv : View x h τ σ :=
    ⟨hb.xl,hb.xu,hb.hp,hb.hu,hb.tl,hb.tu,hb.sl,hb.su,hb.right,g.ap,g.bp,g.tilt⟩
  exact (hc x h τ σ hv).sound (circle_frame x h τ σ) g hb.yl.le
    (le_min hb.yu.le ((le_div_iff₀ hb.hp).mpr hb.py.le))

theorem four_reduction (hc : Four) {d : Site} {x : Fin 7 → Vec₃}
    (hd : d = site1794 ∨ d = site2170) (h : Model d x) : normSum x < benchmark :=
  reduction (covered hc) hd h

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar

/-! An optional sharpening of the radial interval. The share bound
forces one sufficiently wide planar span. B has a positive intercept,
so a failed lower-end test excludes a whole ray. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
local notation "Vec₃" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3000000
noncomputable section

def start (f : Frame) :=
  max (1/18) (min (9/50*f.a/(f.q+f.r)) (9/50*f.b/(f.p+f.s)))
def fall (f : Frame) := f.q*f.r-(f.p+f.s)*f.s
def finish (f : Frame) (h : ℝ) :=
  let u := min (23/25) (23/25/h)
  if 0 < fall f then min u (f.b*f.s/fall f) else u

variable {f : Frame} {y z : ℝ}

theorem Slice.start_lt (g : Slice f y) (hy : 1/18 < y) : start f < y := by
  refine max_lt hy ?_
  by_contra! he
  have hu := (le_div_iff₀ (add_pos g.qp g.rr)).mp (le_min_iff.mp he).1
  have hv := (le_div_iff₀ (add_pos g.pp g.sp)).mp (le_min_iff.mp he).2
  obtain ⟨_,_,hc,_,hm,_⟩ := g.positive
  have h₁ : 59*y*((f.q+f.r)^2+f.p^2) ≤ 9*(A f y+C f y) := by
    unfold A C
    linarith only [mul_le_mul_of_nonneg_right hu (add_pos g.qp g.rr).le,
      mul_le_mul_of_nonneg_right hv g.pp.le,mul_pos g.yp (mul_pos g.pp g.sp)]
  have h₂ : 59*y*(f.q^2+f.s^2) ≤ 9*(A f y+B f y) := by
    unfold A B
    linarith only [mul_le_mul_of_nonneg_right hu g.qp.le,
      mul_le_mul_of_nonneg_right hv g.sp.le,mul_pos g.yp (mul_pos g.pp g.sp),
      mul_pos g.yp (mul_pos g.qp g.rr)]
  have h₃ : 59*y*(f.r^2+(f.p+f.s)^2) ≤ 9*(B f y+C f y) := by
    unfold B C
    linarith only [mul_le_mul_of_nonneg_right hv (add_pos g.pp g.sp).le,
      mul_le_mul_of_nonneg_right hu g.rr.le,mul_pos g.yp (mul_pos g.qp g.rr)]
  have hn : 59*y*N f y ≤ 18*M f y := by
    unfold N M
    linarith only [mul_le_mul_of_nonneg_right h₁ g.second.le,
      mul_le_mul_of_nonneg_right h₂ hc.le,mul_le_mul_of_nonneg_right h₃ g.first.le]
  linarith only [hn,g.share,hm]

theorem Slice.before (g : Slice f y) (hz : 0 ≤ z) (he : z < y) : 0 < B f z := by
  have hh := g.second
  have hb := g.positive.2.1
  unfold B at hh ⊢
  apply lt_of_mul_lt_mul_left _ g.yp.le
  linarith only [mul_nonneg hz hh.le,mul_pos (sub_pos.mpr he) (mul_pos hb g.sp)]

theorem Slice.finish_gt (g : Slice f y) {h : ℝ} (hu : y < min (23/25) (23/25/h)) :
    y < finish f h := by
  unfold finish
  dsimp only
  split
  · rename_i hf
    have hh := g.second
    refine lt_min hu ((lt_div_iff₀ hf).mpr ?_)
    unfold B at hh
    unfold fall
    linarith only [hh]
  · exact hu

def Trimmed : Prop :=
  ∀ x h τ σ, View x h τ σ →
    let f := frame x h τ σ
    0 < B f (start f) → start f < finish f h → Cover f (start f) (finish f h)

theorem trimmed (hc : Trimmed) : Coverage := by
  intro x h τ σ y hb g
  have hv : View x h τ σ :=
    ⟨hb.xl,hb.xu,hb.hp,hb.hu,hb.tl,hb.tu,hb.sl,hb.su,hb.right,g.ap,g.bp,g.tilt⟩
  have hl := g.start_lt hb.yl
  have hu := g.finish_gt (lt_min hb.yu ((lt_div_iff₀ hb.hp).mpr hb.py))
  have hh := g.before (le_trans (by norm_num : (0:ℝ) ≤ 1/18) (le_max_left _ _)) hl
  exact (hc x h τ σ hv hh (hl.trans hu)).sound (circle_frame x h τ σ) g hl.le hu.le

theorem trimmed_reduction (hc : Trimmed) {d : Site} {x : Fin 7 → Vec₃}
    (hd : d = site1794 ∨ d = site2170) (h : Model d x) : normSum x < benchmark :=
  reduction (trimmed hc) hd h

/-- A nonempty subfamily of angular data has no admissible scale,
including h = 1/100 and either endpoint of the interval for τ. -/
theorem no_narrow {x h τ σ : ℝ} (hb : Bounds x h τ σ y)
    (hh : h ≤ 1/100) (ht : 1/4 ≤ τ) (hu : τ ≤ 3/4) :
    ¬ Slice (frame x h τ σ) y := by
  intro g
  have hz := g.before (by norm_num : (0:ℝ) ≤ 1/18) hb.yl
  let f := frame x h τ σ
  have he : f.p+f.s = f.R*h := by simp only [f,frame]; ring
  have h₁ : f.p+f.s ≤ f.R/100 := by
    rw [he]
    have hr : 0 < f.R := g.rp
    linarith only [mul_le_mul_of_nonneg_left hh hr.le]
  have h₂ : f.b ≤ f.R := by
    simp only [f,frame]
    linarith only [sq_nonneg x]
  have h₃ : f.q*f.r ≥ 3/16*f.R^2 := by
    change f.R*τ*(f.R*(1-τ)) ≥ 3/16*f.R^2
    linarith only [mul_nonneg (sq_nonneg f.R)
      (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu))]
  have h₄ : f.s ≤ f.R/100 := by
    have hp : 0 < f.p := g.pp
    linarith only [hp,h₁]
  have h₅ : 0 < f.R := g.rp
  change 0 < B f (1/18) at hz
  unfold B at hz
  linarith only [hz,h₃,mul_le_mul h₂ h₄ g.sp.le h₅.le,
    mul_le_mul h₁ h₄ g.sp.le (by positivity),sq_nonneg f.R]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
