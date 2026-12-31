import QubitMeasurements.Seven.TenWRadius

/-! The scale K is (ρ+b)/2. The parameter x is the half-angle
coordinate a/(ρ+b), so the circle is exact without square roots.
The two open tail ratios retain every strictly positive column. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
set_option maxHeartbeats 3000000
noncomputable section

structure Frame where
  R : ℝ
  a : ℝ
  b : ℝ
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ

def frame (x h τ σ : ℝ) : Frame :=
  ⟨1+x^2, 2*x, 1-x^2, (1+x^2)*h*σ, (1+x^2)*τ, (1+x^2)*(1-τ), (1+x^2)*h*(1-σ)⟩

structure Bounds (x h τ σ y : ℝ) : Prop where
  xl : 7/25 < x
  xu : x < 561/1000
  hp : 0 < h
  hu : h < 5/3
  tl : 0 < τ
  tu : τ < 1
  sl : 0 < σ
  su : σ < 1
  right : x*h < 1-τ
  yl : 1/18 < y
  yu : y < 23/25
  py : y*h < 23/25

def Dilation (f : Frame) (K y : ℝ) : Prop :=
  Region (K*f.R) (K*f.a) (K*f.b) (K*y*f.p) (K*y*f.q) (K*y*f.r) (K*y*f.s)

variable {ρ a b p q r s : ℝ}

theorem circle (h : Region ρ a b p q r s) {K x : ℝ}
    (hk : 2*K = ρ+b) (hx : (ρ+b)*x = a) :
    K*(1+x^2) = ρ ∧ K*(2*x) = a ∧ K*(1-x^2) = b ∧ a*x = ρ-b := by
  have hr : 0 < ρ := by linarith only [h.radius]
  have hb : 0 < b := by linarith only [h.bp,hr]
  have hy : a*x = ρ-b := by
    apply mul_left_cancel₀ (add_pos hr hb).ne'
    linarith only [h.radial,congrArg (fun u : ℝ => a*u) hx]
  have ht : K*(2*x) = a := by linarith only [hx,congrArg (fun u : ℝ => u*x) hk]
  exact ⟨by linarith only [hk,hy,congrArg (fun u : ℝ => x*u) ht],ht,
    by linarith only [hk,hy,congrArg (fun u : ℝ => x*u) ht],hy⟩

theorem coordinates (g : Region ρ a b p q r s) :
    ∃ K x h τ σ y : ℝ, 0 < K ∧ Bounds x h τ σ y ∧
      let f := frame x h τ σ
      K*f.R = ρ ∧ K*f.a = a ∧ K*f.b = b ∧ K*y*f.p = p ∧
      K*y*f.q = q ∧ K*y*f.r = r ∧ K*y*f.s = s := by
  have hr : 0 < ρ := by linarith only [g.radius]
  have ha : 0 < a := by linarith only [g.ap,hr]
  have hb : 0 < b := by linarith only [g.bp,hr]
  have hu := sector_axis hr g.ap g.radial
  have hv := sector_axis hr g.bp (show ρ^2 = b^2+a^2 by linarith only [g.radial])
  have hQ := add_pos g.qp g.rp
  have hP := add_pos g.pp g.sp
  let K := (ρ+b)/2
  let x := a/(ρ+b)
  let h := (p+s)/(q+r)
  let τ := q/(q+r)
  let σ := p/(p+s)
  let y := (q+r)/ρ
  have hk : 2*K = ρ+b := by unfold K; ring
  have hx : (ρ+b)*x = a := mul_div_cancel₀ _ (add_pos hr hb).ne'
  have hh : (q+r)*h = p+s := mul_div_cancel₀ _ hQ.ne'
  have ht : (q+r)*τ = q := mul_div_cancel₀ _ hQ.ne'
  have hs : (p+s)*σ = p := mul_div_cancel₀ _ hP.ne'
  have hy : ρ*y = q+r := mul_div_cancel₀ _ hr.ne'
  obtain ⟨h₀,h₁,h₂,h₃⟩ := circle g hk hx
  refine ⟨K,x,h,τ,σ,y,by unfold K; positivity,?_,h₀,h₁,h₂,?_,?_,?_,?_⟩
  · refine ⟨?_,?_,div_pos hP hQ,?_,div_pos g.qp hQ,?_,div_pos g.pp hP,?_,?_,?_,?_,?_⟩
    · apply lt_of_mul_lt_mul_left _ (add_pos hr hb).le
      linarith only [hx,g.ap,hu,hr]
    · apply lt_of_mul_lt_mul_left _ (add_pos hr hb).le
      linarith only [hx,g.bp,hv,hr]
    · apply lt_of_mul_lt_mul_left _ hQ.le
      linarith only [width g,hh]
    · apply lt_of_mul_lt_mul_left _ hQ.le
      linarith only [ht,g.rp]
    · apply lt_of_mul_lt_mul_left _ hP.le
      linarith only [hs,g.sp]
    · apply lt_of_mul_lt_mul_left _ hQ.le
      apply lt_of_mul_lt_mul_left _ ha.le
      linarith only [g.cap,congrArg (fun u : ℝ => a*x*u) hh,
        congrArg (fun u : ℝ => u*(p+s)) h₃,congrArg (fun u : ℝ => a*u) ht]
    · apply lt_of_mul_lt_mul_left _ hr.le
      linarith only [hy,lower g]
    · apply lt_of_mul_lt_mul_left _ hr.le
      linarith only [hy,(upper g).1]
    · apply lt_of_mul_lt_mul_left _ hr.le
      linarith only [congrArg (fun u : ℝ => u*h) hy,hh,(upper g).2]
  · change K*y*((1+x^2)*h*σ) = p
    rw [show K*y*((1+x^2)*h*σ) = (K*(1+x^2)*y)*h*σ by ring,h₀,hy,hh,hs]
  · change K*y*((1+x^2)*τ) = q
    rw [show K*y*((1+x^2)*τ) = K*(1+x^2)*y*τ by ring,h₀,hy,ht]
  · change K*y*((1+x^2)*(1-τ)) = r
    rw [show K*y*((1+x^2)*(1-τ)) = K*(1+x^2)*y*(1-τ) by ring,h₀,hy]
    linarith only [ht]
  · change K*y*((1+x^2)*h*(1-σ)) = s
    rw [show K*y*((1+x^2)*h*(1-σ)) = K*(1+x^2)*y*h*(1-σ) by ring,h₀,hy,hh]
    linarith only [hs]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail.Polar
