import QubitMeasurements.Seven.TenJLinear

/-! Remove the positive radial square root from both signed comparisons.
The disjunction covers vanishing slopes, intercepts, and equality of
squares. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
noncomputable section

variable {x y z W a K k r v w : ℝ}

def Line (W x y : ℝ) : Prop :=
  (0 ≤ x ∧ 0 ≤ y) ∨ (0 ≤ y ∧ x^2 ≤ W*y^2) ∨ (0 ≤ x ∧ W*y^2 ≤ x^2)

theorem line_iff (hz : 0 ≤ z) (he : z^2 = W) : Line W x y ↔ 0 ≤ x+z*y := by
  subst W
  unfold Line
  rw [← mul_pow]
  constructor
  · rintro (⟨hx,hy⟩ | ⟨hy,he⟩ | ⟨hx,he⟩)
    · exact add_nonneg hx (mul_nonneg hz hy)
    · have hn : -x ≤ z*y := le_of_sq_le_sq (by rwa [neg_sq]) (mul_nonneg hz hy)
      linarith only [hn]
    · have hn : -(z*y) ≤ x := le_of_sq_le_sq (by rwa [neg_sq]) hx
      linarith only [hn]
  intro h
  rcases le_total 0 y with hy|hy
  · rcases le_total 0 x with hx|hx
    · exact .inl ⟨hx,hy⟩
    right; left
    have he := pow_le_pow_left₀ (neg_nonneg.mpr hx) (show -x ≤ z*y by linarith only [h]) 2
    rw [neg_sq] at he
    exact ⟨hy,he⟩
  have hzy := mul_nonpos_of_nonneg_of_nonpos hz hy
  have he := pow_le_pow_left₀ (neg_nonneg.mpr hzy) (show -(z*y) ≤ x by linarith only [h]) 2
  rw [neg_sq] at he
  exact .inr (.inr ⟨by linarith only [h,hzy],he⟩)

def Signs (W Z E x y m n : ℝ) : Prop :=
  Line W x y ∧
  Line W (Z*(x^2+W*y^2)-E*(m^2+W*n^2)) (2*(Z*x*y+E*m*n))

theorem signs_iff (hz : 0 ≤ z) (he : z^2 = W) (Z E x y m n : ℝ) :
    Signs W Z E x y m n ↔
      0 ≤ x+z*y ∧ (m-z*n)^2*E ≤ Z*(x+z*y)^2 := by
  unfold Signs
  rw [line_iff hz he,line_iff hz he]
  subst W
  refine and_congr Iff.rfl ?_
  constructor <;> intro h <;> linarith only [h]

def Algebra (a k r v w : ℝ) : Prop :=
  let s := 2*v*k^2
  let j := coeff r v s
  let Z := radial k r v
  let W := k^2*Z
  let B := 2-1307/1000*a^2
  let m := (2+2*a^2+36/25-24/5*a)*(2-w)
  let n := B*(2-w)
  let P := a*((1-W)-j*(1-s))
  let x := (12/5)*((47767/25000-a-(r+v)*k)^2-(2+2*a^2)+4*a^2)*(1-W)+m*P
  let y := (12/5)*B*(1-W)-n*P
  Signs W Z (j^2*(1-a^2-W)*disc k r v w) x y m n

set_option maxHeartbeats 5000000 in
theorem algebra_iff (hc : Cube a K z k r v w) :
    Algebra a k r v w ↔ Affine a z k r v w := by
  have hz : 0 ≤ z := by linarith only [hc.domain.floorZ]
  let s := 2*v*k^2
  let j := coeff r v s
  let f := (r+v)*k
  let B := 2-1307/1000*a^2
  let m := (2+2*a^2+36/25-24/5*a)*(2-w)
  let n := B*(2-w)
  let P := a*((1-z^2)-j*(1-s))
  let x := (12/5)*((47767/25000-a-f)^2-(2+2*a^2)+4*a^2)*(1-z^2)+m*P
  let y := (12/5)*B*(1-z^2)-n*P
  let t := (upper a z+36/25-24/5*a)*(2-w)
  let H := 12/5*((47767/25000-a-f)^2-upper a z+4*a^2)*(1-z^2)+t*P
  have he : m-z*n = t := by unfold t m n B upper; ring
  have ht : x+z*y = H := by
    unfold x y H
    rw [← he]
    unfold B upper
    ring
  dsimp only [Algebra]
  rw [signs_iff hz hc.length,← hc.length]
  change (0 ≤ x+z*y ∧
    (m-z*n)^2*(j^2*(1-a^2-z^2)*disc k r v w) ≤ radial k r v*(x+z*y)^2) ↔ _
  rw [ht,he]
  have he' : t^2*(j^2*(1-a^2-z^2)*disc k r v w) = (t*j)^2*(1-a^2-z^2)*disc k r v w := by ring
  have he'' : H = (12/5)*((47767/25000-a-f)^2-upper a z+4*a^2)*(1-z^2)+
      t*a*((1-z^2)-j*(1-s)) := by unfold H P; ring
  rw [he',he'']
  rfl

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
