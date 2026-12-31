import QubitMeasurements.Seven.TenWChart

/-! The signs of the two linear factors select a unique positive
root. At slope zero this gives a strict cut on the remaining tail. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail

set_option maxHeartbeats 2800000
noncomputable section
variable {a b H p q r s t u v n m e A B X Y : ℝ}

def factorL (a b H p q r A X : ℝ) :=
  b*(q+r)-a*p-X*(b*A+H*p)

def factorR (a b H s q B X : ℝ) :=
  b*q-a*s-X*(b*B+H*s)

def test (a b H p q r s A B X : ℝ) :=
  factorL a b H p q r A X * factorR a b H s q B X -
    p*s*(b^2*(1+X^2)+(a+H*X)^2)

structure Branch (a b H p q r s A B X : ℝ) : Prop where
  xp : 0 < X
  left : 0 < factorL a b H p q r A X
  right : 0 < factorR a b H s q B X
  zero : test a b H p q r s A B X = 0

theorem Shape.hp (h : Shape a b H p q r s t u v) : 0 < H :=
  h.total ▸ add_pos (add_pos h.tp h.up) h.vp

theorem Chart.branch (h : Chart a b H p q r s t u v n m e)
    (hl : n*(q+r) = (b+m)*p+e*A) (hr : n*q = (b-m)*s+e*B) :
    Branch a b H p q r s A B (e/n) := by
  have hn := h.np
  have he := h.ep
  have hw : n*(e/n) = e := mul_div_cancel₀ _ hn.ne'
  have h₁ : n*factorL a b H p q r A (e/n) = (b*(b+m)-a*n-H*e)*p := by
    unfold factorL
    linear_combination b*hl - (b*A+H*p)*hw
  have h₂ : n*factorR a b H s q B (e/n) = (b*(b-m)-a*n-H*e)*s := by
    unfold factorR
    linear_combination b*hr - (b*B+H*s)*hw
  have h₃ : 0 < b*(b+m)-a*n-H*e := by
    linarith only [h.cap,sq_nonneg (b+m),sq_pos_of_pos hn,sq_nonneg e]
  have h₄ : 0 < b*(b-m)-a*n-H*e := by
    linarith only [h.cap,sq_nonneg (b-m),sq_pos_of_pos hn,sq_nonneg e]
  refine ⟨div_pos he hn,
    pos_of_mul_pos_right ((mul_pos h₃ h.pp).trans_eq h₁.symm) hn.le,
    pos_of_mul_pos_right ((mul_pos h₄ h.sp).trans_eq h₂.symm) hn.le,?_⟩
  unfold test
  apply mul_left_cancel₀ (pow_ne_zero 2 hn.ne')
  rw [mul_zero,mul_sub,pow_two n,mul_mul_mul_comm n n,h₁,h₂]
  have hd : (b*(b+m)-a*n-H*e)*(b*(b-m)-a*n-H*e) =
      b^2*(n^2+e^2)+(a*n+H*e)^2 := by
    linear_combination -(b^2)*h.cap
  rw [mul_mul_mul_comm _ p _ s,hd]
  linear_combination -(p*s*(b^2*(n*(e/n)+e)+H*(2*a*n+H*(n*(e/n)+e))))*hw

theorem Shape.decrease (h : Shape a b H p q r s t u v)
    (ha : 0 < A) (hb : 0 < B) (hx : 0 ≤ X) (hy : X < Y)
    (hl : 0 ≤ factorL a b H p q r A Y) (hr : 0 ≤ factorR a b H s q B Y) :
    test a b H p q r s A B Y < test a b H p q r s A B X := by
  have h₁ : factorL a b H p q r A Y < factorL a b H p q r A X :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right hy
      (add_pos (mul_pos h.bp ha) (mul_pos h.hp h.pp))) _
  have h₂ : factorR a b H s q B Y < factorR a b H s q B X :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right hy
      (add_pos (mul_pos h.bp hb) (mul_pos h.hp h.sp))) _
  have h₃ := mul_le_mul h₁.le h₂.le hr (hl.trans h₁.le)
  have h₄ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hy hx (by decide : (2 : ℕ) ≠ 0))
    (sq_pos_of_pos h.bp)
  have h₅ := pow_le_pow_left₀ (add_nonneg h.ap.le (mul_nonneg h.hp.le hx))
    (show a+H*X ≤ a+H*Y by linarith only [mul_le_mul_of_nonneg_left hy.le h.hp.le]) 2
  have h₆ : b^2*(1+X^2)+(a+H*X)^2 < b^2*(1+Y^2)+(a+H*Y)^2 := by
    linarith only [h₄,h₅]
  unfold test
  linarith only [h₃,mul_lt_mul_of_pos_left h₆ (mul_pos h.pp h.sp)]

theorem Shape.unique (h : Shape a b H p q r s t u v)
    (ha : 0 < A) (hb : 0 < B)
    (hx : Branch a b H p q r s A B X) (hy : Branch a b H p q r s A B Y) :
    X = Y := by
  rcases lt_trichotomy X Y with he|he|he
  · have h₁ := h.decrease ha hb hx.xp.le he hy.left.le hy.right.le
    rw [hx.zero,hy.zero] at h₁
    exact (lt_irrefl _ h₁).elim
  · exact he
  · have h₁ := h.decrease ha hb hy.xp.le he hx.left.le hx.right.le
    rw [hx.zero,hy.zero] at h₁
    exact (lt_irrefl _ h₁).elim

theorem Chart.wedge (h : Chart a b H p q r s t u v n m e) :
    (a*q+b*s)*(a*(q+r)+b*p) < (a^2+b^2)*q*(q+r) := by
  obtain ⟨A,B,h₁,h₂,h₃⟩ := h.charges
  have hab : 0 < A ∧ 0 < B := by
    rcases h₁ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h.tp,add_pos h.tp h.vp⟩
    · exact ⟨add_pos h.up h.vp,h.up⟩
  have hw := h.branch h₂ h₃
  have hz := h.toShape.decrease hab.1 hab.2 le_rfl hw.xp hw.left.le hw.right.le
  rw [hw.zero] at hz
  unfold test factorL factorR at hz
  linarith only [hz]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
