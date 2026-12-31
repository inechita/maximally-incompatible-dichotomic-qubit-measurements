import QubitMeasurements.Seven.TenHexBalancePrice
import QubitMeasurements.Seven.TenHexAngle

/-! For 748 the direction of the right outer pair is unique once the
marked data are fixed. A signed quadratic test works at zero and at a
root as well as on open intervals. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon
noncomputable section
set_option maxHeartbeats 3100000

def angular (K z c U V A t : ℝ) : ℝ :=
  K^2*t*V - (c-z*t)*(z*(A+U)+t*c*U)

theorem angle_sign {K z c U V A t : ℝ} (hz : 0 < z) (hc : 0 < c)
    (hu : 0 < U) (ha : 0 < A) (ht : 0 < t) (he : angular K z c U V A t = 0)
    {w : ℝ} (hw : 0 ≤ w) :
    (angular K z c U V A w ≤ 0 ↔ w ≤ t) ∧
    (angular K z c U V A w = 0 ↔ w = t) := by
  have hh : 0 < c*z*(A+U+t*w*U) := by positivity
  have h : t*angular K z c U V A w = (w-t)*(c*z*(A+U+t*w*U)) := by
    unfold angular at he ⊢
    linear_combination w*he
  constructor
  · constructor
    · intro hn
      by_contra! hlt
      exact (mul_nonpos_of_nonneg_of_nonpos ht.le hn).not_gt
        (h.symm ▸ mul_pos (sub_pos.mpr hlt) hh)
    · intro hn
      apply le_of_mul_le_mul_left _ ht
      rw [h,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hh.le
  · constructor
    · intro hn
      rw [hn,mul_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hh.ne')
    · rintro rfl
      exact he

theorem angle_eq {K g z h c y U V A t : ℝ}
    (hy : 0 < y) (hy' : y^2 = K^2-h^2) (hc : K*g+z*h = c*y) (ht : y*t=h)
    (hb : V*((K^2-h^2)*h*K) =
      (K^2-h^2)*g*z*A + K*g*(h*g+K*z)*U) :
    angular K z c U V A t = 0 := by
  have hg : K*g=(c-z*t)*y := by rw [sub_mul]; linear_combination hc + z*ht
  have hd : K*(h*g+K*z)=y^2*(t*c+z) := by
    linear_combination h*hc - c*y*ht - z*hy'
  apply mul_left_cancel₀ (pow_ne_zero 3 hy.ne')
  rw [mul_zero]
  unfold angular
  rw [← hy'] at hb
  linear_combination K*hb + (K^2*V*y^2)*ht + (K*g*U)*hd +
    (y^2*(z*A+(t*c+z)*U))*hg

variable {L : ℝ}

def Frame.chordCos (b : Frame L) := √(b.K^2-b.z^2)
def Frame.slope (b : Frame L) := b.h / √(b.K^2-b.h^2)

theorem Frame.cosine (b : Frame L) :
    b.K*b.g+b.z*b.h = b.chordCos*√(b.K^2-b.h^2) := by
  have hc := b.Kpos
  have hg := b.left.gpos
  have hz := b.marked.gpos
  have hh := b.right.gpos
  unfold Frame.chordCos
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt b.marked.cpos.le,Real.sq_sqrt b.right.cpos.le]
  linear_combination b.K*b.plane

namespace Coupled
variable (b : Coupled L)
def first : ℝ :=
  b.marked.cross * (b.marked.α*(b.s-b.ξ*b.marked.α))
def second : ℝ :=
  b.marked.cross * (b.marked.β*(b.s-b.ξ*b.marked.β))
def axialPrice : ℝ :=
  b.marked.cross*(b.ξ-b.marked.cost) +
    b.a*(b.marked.cost*b.marked.q-b.marked.cross*b.ξ*(b.a+b.marked.q))

def orientation := angular b.K b.z b.chordCos b.first b.second b.axialPrice

theorem oriented (hb : Balanced b.toFrame) : b.orientation b.slope = 0 := by
  have h := Real.sqrt_pos.mpr b.right.cpos
  have e := b.marked_balance hb
  refine angle_eq h (Real.sq_sqrt b.right.cpos.le) b.toFrame.cosine
    (mul_div_cancel₀ _ h.ne') ?_
  unfold first second axialPrice Pair.cross
  linarith only [e]

theorem direction (hb : Balanced b.toFrame) {t : ℝ} (ht : 0 ≤ t) :
    (b.orientation t ≤ 0 ↔ t ≤ b.slope) ∧ (b.orientation t = 0 ↔ t = b.slope) := by
  have he := b.toLoose.law
  have hp : 0 < b.marked.cross := mul_pos (mul_pos (by norm_num) b.marked.αpos) b.marked.βpos
  have hm := mul_pos he.multiplier he.outer
  rw [he.equation] at hm
  have hn := pos_of_mul_pos_right hm (sub_pos.mpr he.price).le
  have h₁ : 0 < b.first :=
    mul_pos hp (mul_pos b.marked.αpos (sub_pos.mpr b.low))
  have h₂ : 0 < b.axialPrice :=
    add_pos (mul_pos hp (sub_pos.mpr b.above)) (mul_pos b.apos hn)
  exact angle_sign b.marked.gpos (Real.sqrt_pos.mpr b.marked.cpos) h₁ h₂
    (div_pos b.right.gpos (Real.sqrt_pos.mpr b.right.cpos)) (b.oriented hb) ht

end Coupled
end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
