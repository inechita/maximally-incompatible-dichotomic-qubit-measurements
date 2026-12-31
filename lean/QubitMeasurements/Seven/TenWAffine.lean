import QubitMeasurements.Seven.TenWFinal

/-! Two lower prices for the tilt and unequal lengths, obtained
without evaluating the positive root. Both tests retain the same
signed equations and allow equality on the testing boundaries. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
set_option maxHeartbeats 2500000
noncomputable section

def base (p q r s : ℝ) := (q+r)*s+q*p
def signed (b p q r s : ℝ) := b*((q+r)*s-q*p)
def offset (b p s : ℝ) := 2*b*p*s

/-- A lower bound for H e + m²/2. The first test is the supporting
line of the square at an arbitrary feasible nonnegative parameter.
The second test uses the full radial equation. -/
def Paid (ρ a b p q r s w : ℝ) : Prop :=
  (∃ z : ℝ, 0 ≤ z ∧ z*q ≤ base p q r s ∧
    (w+z^2/2)*base p q r s ≤ z*signed b p q r s) ∨
  w*(4*base p q r s + 2*ρ*(p+s))*base p q r s ≤
    b^2*base p q r s^2-2*a*offset b p s*base p q r s-offset b p s^2

variable {ρ a b H p q r s t u v n m e A B z w : ℝ}

theorem Shape.base_pos (h : Shape a b H p q r s t u v) : 0 < base p q r s :=
  add_pos (mul_pos (add_pos h.qp h.rp) h.sp) (mul_pos h.qp h.pp)

theorem Chart.affine (h : Chart a b H p q r s t u v n m e) :
    offset b p s ≤ n*base p q r s ∧
    n*base p q r s ≤ offset b p s + e*H*(p+s) ∧
    signed b p q r s ≤ m*base p q r s + e*H*q := by
  obtain ⟨A,B,h₀,hl,hr⟩ := h.charges
  have he : 0 < A ∧ A ≤ H ∧ 0 < B ∧ B ≤ H := by
    rcases h₀ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h.tp,h.up,h.vp,h.total]
  have hn : n*base p q r s = offset b p s + e*(A*s+B*p) := by
    unfold base offset
    linear_combination s*hl + p*hr
  have hm : m*base p q r s = signed b p q r s + e*((q+r)*B-q*A) := by
    unfold base signed
    linear_combination (q+r)*hr - q*hl
  have hu : A*s+B*p ≤ H*(p+s) := by
    linarith only [mul_le_mul_of_nonneg_right he.2.1 h.sp.le,
      mul_le_mul_of_nonneg_right he.2.2.2 h.pp.le]
  have hv : -H*q ≤ (q+r)*B-q*A := by
    linarith only [mul_le_mul_of_nonneg_left he.2.1 h.qp.le,
      mul_pos (add_pos h.qp h.rp) he.2.2.1]
  refine ⟨?_,?_,?_⟩
  · rw [hn]
    exact le_add_of_nonneg_right (mul_pos h.ep (add_pos (mul_pos he.1 h.sp)
      (mul_pos he.2.2.1 h.pp))).le
  · linarith only [hn,mul_le_mul_of_nonneg_left hu h.ep.le]
  · linarith only [hm,mul_le_mul_of_nonneg_left hv h.ep.le]

theorem Chart.line (h : Chart a b H p q r s t u v n m e)
    (hz : 0 ≤ z) (hk : z*q ≤ base p q r s) :
    z*signed b p q r s ≤ (H*e + m^2/2 + z^2/2)*base p q r s := by
  linarith only [mul_le_mul_of_nonneg_left h.affine.2.2 hz,
    mul_le_mul_of_nonneg_left hk (mul_pos h.ep h.hp).le,
    mul_nonneg (sq_nonneg (m-z)) h.base_pos.le]

theorem Chart.radial (h : Chart a b H p q r s t u v n m e)
    (hr : 0 < ρ) (hh : ρ ≤ 2*H) (hrd : ρ^2 = a^2+b^2) :
    b^2*base p q r s^2-2*a*offset b p s*base p q r s-offset b p s^2 ≤
      (H*e+m^2/2)*(4*base p q r s + 2*ρ*(p+s))*base p q r s := by
  have hx : n+a ≤ ρ := le_of_sq_le_sq (by
    linarith only [h.cap,hrd,sq_nonneg m,sq_nonneg e,mul_pos h.hp h.ep]) hr.le
  have hy : e ≤ 2*H := le_trans (le_of_sq_le_sq (by
    linarith only [h.cap,hrd,sq_nonneg (n+a),sq_nonneg m,mul_pos h.hp h.ep]) hr.le) hh
  let D := base p q r s
  let Z := offset b p s
  have hd : 0 < D := h.base_pos
  have hz : 0 < Z := mul_pos (mul_pos (mul_pos (by norm_num) h.bp) h.pp) h.sp
  have hv : (n*D-Z)*(n*D+Z+2*a*D) ≤ e*H*(p+s)*(2*ρ*D) := by
    have h₁ : n*D-Z ≤ e*H*(p+s) := by unfold D Z; linarith only [h.affine.2.1]
    have h₂ : n*D+Z+2*a*D ≤ 2*ρ*D := by
      have he : Z ≤ n*D := h.affine.1
      linarith only [he,mul_le_mul_of_nonneg_right hx hd.le]
    exact mul_le_mul h₁ h₂ (add_nonneg (add_nonneg (mul_pos h.np hd).le hz.le)
      (mul_pos (mul_pos (by norm_num) h.ap) hd).le)
      (mul_pos (mul_pos h.ep h.hp) (add_pos h.pp h.sp)).le
  have hw : b^2-n^2-2*a*n ≤ 4*H*e + m^2 := by
    linarith only [h.cap,mul_le_mul_of_nonneg_left hy h.ep.le]
  change b^2*D^2-2*a*Z*D-Z^2 ≤ (H*e+m^2/2)*(4*D + 2*ρ*(p+s))*D
  linarith only [hv,mul_le_mul_of_nonneg_right hw (sq_nonneg D),
    mul_nonneg (sq_nonneg m) (sq_nonneg D),
    mul_nonneg (sq_nonneg m) (mul_pos (mul_pos hr (add_pos h.pp h.sp)) hd).le]

theorem Chart.price (h : Chart a b H p q r s t u v n m e)
    (hr : 0 < ρ) (hh : ρ ≤ 2*H) (hrd : ρ^2 = a^2+b^2)
    (hw : Paid ρ a b p q r s w) : w ≤ H*e+m^2/2 := by
  rcases hw with ⟨z,hz,hk,hw⟩ | hw
  · apply le_of_mul_le_mul_right _ h.base_pos
    linarith only [hw,h.line hz hk]
  · have hd := h.base_pos
    have h₀ : 0 < 4*base p q r s+2*ρ*(p+s) :=
      add_pos (mul_pos (by norm_num) hd) (mul_pos (by positivity) (add_pos h.pp h.sp))
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_right
      (hw.trans (h.radial hr hh hrd)) hd) h₀

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
