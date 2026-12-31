import QubitMeasurements.Seven.TenHexHinge

/-!
## The right outer pair in the four flow charts

The oriented right difference has coordinates (q,r) in the axial and
horizontal directions. Word 17 is tight. The projection complementary
to 17 can use its own nonnegative slack c. Keeping this slack fixes
the side of the line-circle intersection even when c vanishes.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon
noncomputable section
set_option maxHeartbeats 2000000

structure Arc (a h B U c q r : ℝ) : Prop where
  axis : 0 < a
  length : 0 < h
  charge : 0 < q
  remaining : q < B
  slack : 0 ≤ c
  circle : q^2 + 2*a*q + r^2 = h^2
  line : (2*a+B)*q = (h+r)*U-c

namespace Arc
variable {a h B U c q r q' r' : ℝ}

def cut (a h B U c t : ℝ) := 2*(U-(2*a+B)*t)*(h-a*t)-c*(1+t^2)

theorem width (x : Arc a h B U c q r) : 0 < h+r ∧ 0 < h-r := by
  have hl : |r| < h := by
    apply lt_of_pow_lt_pow_left₀ 2 x.length.le
    rw [sq_abs]
    linarith only [x.circle,mul_pos x.axis x.charge,sq_nonneg q]
  rw [abs_lt] at hl
  constructor <;> linarith only [hl.1,hl.2]

theorem coordinates (x : Arc a h B U c q r) {t : ℝ} (ht : t*(h+r) = q) :
    (1+t^2)*(h+r) = 2*(h-a*t) ∧
    (1+t^2)*q = 2*t*(h-a*t) ∧
    (1+t^2)*r = h*(1-t^2)-2*a*t := by
  have e : t*(q+2*a) = h-r := by
    apply mul_left_cancel₀ x.width.1.ne'
    linear_combination (q+2*a)*ht + x.circle
  have p : (1+t^2)*(h+r) = 2*(h-a*t) := by linear_combination t*ht + e
  exact ⟨p,by linear_combination t*p - (1+t^2)*ht,by linarith only [p]⟩

theorem parameters (x : Arc a h B U c q r) :
    let t := q/(h+r)
    0 < t ∧ a*t < h ∧ cut a h B U c t = 0 := by
  let t := q/(h+r)
  have ht : t*(h+r) = q := div_mul_cancel₀ _ x.width.1.ne'
  have e := (x.coordinates ht).1
  have hp : 0 < 1+t^2 := by positivity
  refine ⟨div_pos x.charge x.width.1,?_,?_⟩
  · change a*t < h
    linarith only [e,mul_pos hp x.width.1]
  change cut a h B U c t = 0
  unfold cut
  linear_combination -(U-(2*a+B)*t)*e - (1+t^2)*x.line - (1+t^2)*(2*a+B)*ht

theorem signs {t y : ℝ} (ha : 0 < a) (hT : 0 < 2*a+B) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (hu : a*t < h) (he : cut a h B U c t = 0)
    (hy : 0 ≤ y) (hw : a*y < h) :
    (cut a h B U c y ≤ 0 ↔ t ≤ y) ∧ (cut a h B U c y = 0 ↔ y = t) := by
  let C := 2*(2*a+B)*(h-a*y)*(h-a*t)+c*((h-a*t)*y+h*t+a)
  have hh : 0 < h := (mul_nonneg ha.le ht).trans_lt hu
  have hp : 0 < C := by
    have h₁ := sub_pos.mpr hw
    have h₂ := sub_pos.mpr hu
    unfold C
    positivity
  have hi : (h-a*t)*cut a h B U c y = (t-y)*C := by
    unfold cut at he ⊢
    unfold C
    linear_combination (h-a*y)*he
  have hk := sub_pos.mpr hu
  constructor
  · constructor
    · intro hn
      by_contra! hlt
      have hu' := mul_nonpos_of_nonneg_of_nonpos hk.le hn
      rw [hi] at hu'
      exact hu'.not_gt (mul_pos (sub_pos.mpr hlt) hp)
    · intro hn
      apply le_of_mul_le_mul_left _ hk
      rw [hi,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hp.le
  · constructor
    · intro hy'
      rw [hy',mul_zero] at hi
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_right hp.ne')).symm
    · rintro rfl
      exact he

theorem test (x : Arc a h B U c q r) {y : ℝ} (hy : 0 ≤ y) (hu : a*y < h) :
    (cut a h B U c y ≤ 0 ↔ q/(h+r) ≤ y) ∧
    (cut a h B U c y = 0 ↔ y = q/(h+r)) := by
  obtain ⟨ht,hl,he⟩ := x.parameters
  have hT : 0 < 2*a+B := by linarith only [x.axis,x.remaining,x.charge]
  exact signs x.axis hT x.slack ht.le hl he hy hu

theorem unique (x : Arc a h B U c q r) (y : Arc a h B U c q' r') : q = q' ∧ r = r' := by
  obtain ⟨ht,hl,he⟩ := y.parameters
  have e := ((x.test ht.le hl).2.mp he)
  have u := x.coordinates (div_mul_cancel₀ _ x.width.1.ne')
  have v := y.coordinates (div_mul_cancel₀ _ y.width.1.ne')
  rw [e] at v
  have hp : 0 < 1+(q/(h+r))^2 := by positivity
  exact ⟨mul_left_cancel₀ hp.ne' (u.2.1.trans v.2.1.symm),
    mul_left_cancel₀ hp.ne' (u.2.2.trans v.2.2.symm)⟩

theorem tangent_defect (x : Arc a h B U c q r) {t : ℝ} (ht : t*(h+r) = q) :
    (1+t^2)*(rise a h-q)*(2*a+rise a h) = ((2*a+rise a h)*t-h)^2 := by
  linear_combination rise_eq a h - (2*a+rise a h)*(x.coordinates ht).2.1

end Arc
end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
