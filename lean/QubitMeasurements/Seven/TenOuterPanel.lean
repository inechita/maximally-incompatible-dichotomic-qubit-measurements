import QubitMeasurements.Seven.TenJPolynomial

/-!
# Two-variable certificate for the outer pair
A chord bounds the normalized product from below. The determinant at
this endpoint is bi-affine in two copies of the squared axial ratio.
Each of its three polarizations is quartic along the chord.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.Outer
noncomputable section
set_option maxHeartbeats 5000000

def D : ℝ := 287/1000
def F (t y : ℝ) := y^2 - D^2*(1-t^2-2*t*y-D^2)
def gap (t y u : ℝ) := (1-t)^2+2*t*y+(2+6/25*t)*u
def det (t y u v : ℝ) :=
  gap t y u * gap t y v - 4*u*v - 2*(u+v)*(1-t^2-2*t*y) - 4*y^2

def Good (l h p q u v : ℝ) : Prop :=
  let f := fun t => det t (p+q*t) u v
  Samples (f l) (f ((3*l+h)/4)) (f ((l+h)/2)) (f ((l+3*h)/4)) (f h)

theorem quartic (p q u v : ℝ) : ∃ a b c d e : ℝ, ∀ t : ℝ,
    det t (p+q*t) u v = Poly t a b c d e := by
  let A := 1+2*u
  let B := 1+2*v
  let U := -2+2*p+6/25*u
  let V := -2+2*p+6/25*v
  let W := 1+2*q
  refine ⟨A*B-4*u*v-2*(u+v)-4*p^2,
    A*V+B*U+4*(u+v)*p-8*p*q,
    (A+B)*W+U*V+2*(u+v)*W-4*q^2, (U+V)*W, W^2, ?_⟩
  intro t
  unfold Poly det gap
  dsimp only [A,B,U,V,W]
  ring

variable {l h p q u v t x y : ℝ}
theorem Good.holds (g : Good l h p q u v) (hl : l ≤ t) (hh : t ≤ h) :
    0 < det t (p+q*t) u v := by
  obtain ⟨a,b,c,d,e,eq⟩ := quartic p q u v
  dsimp only [Good] at g
  simp only [eq] at g
  rw [eq]
  exact poly_samples hl hh g

def Panel (l h p q u v : ℝ) : Prop :=
  0 < p+q*l ∧ 0 < p+q*h ∧ F l (p+q*l) ≤ 0 ∧ F h (p+q*h) ≤ 0 ∧
  Good l h p q u u ∧ Good l h p q u v ∧ Good l h p q v v

theorem interpolate_axis (hu : u ≤ x) (hv : x ≤ v) (huv : u < v)
    (a : 0 < det t y u u) (b : 0 < det t y u v) (c : 0 < det t y v v) :
    0 ≤ det t y x x := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sub_pos.mpr huv))
  rw [mul_zero]
  have id : (v-u)^2*det t y x x =
      (v-x)^2*det t y u u + 2*(v-x)*(x-u)*det t y u v + (x-u)^2*det t y v v := by
    unfold det gap
    ring
  rw [id]
  have hx := sub_nonneg.mpr hu
  have hz := sub_nonneg.mpr hv
  positivity

theorem Panel.holds (g : Panel l h p q u v) (hl : l ≤ t) (hh : t ≤ h)
    (hu : u ≤ x) (hv : x ≤ v) (hlh : l < h) (huv : u < v) :
    ∃ y : ℝ, 0 ≤ y ∧ F t y ≤ 0 ∧ 0 ≤ det t y x x := by
  obtain ⟨a,b,c,e,i,j,k⟩ := g
  refine ⟨p+q*t,?_,?_,interpolate_axis hu hv huv (i.holds hl hh) (j.holds hl hh) (k.holds hl hh)⟩
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hlh)
    linarith only [mul_nonneg (sub_nonneg.mpr hh) a.le, mul_nonneg (sub_nonneg.mpr hl) b.le]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hlh)
    have hn : 0 ≤ q^2 + 2*q*D^2 + D^2 := by
      unfold D
      linarith only [sq_nonneg (q+(287/1000 : ℝ)^2)]
    have hm := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh))
      (sub_nonneg.mpr hlh.le)) hn
    have ha := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) c
    have hb := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) e
    unfold F at ha hb ⊢
    linarith only [hm,ha,hb]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.Outer
