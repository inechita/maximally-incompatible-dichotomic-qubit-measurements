import QubitMeasurements.Seven.RectanglePolar

/-! A positive constant on the right suffices to select the root. No assumption on the sign of the linear term or discriminant computation is needed. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def curve (q M J a b s t : ℝ) :=
  (M*J*s^2+q*J+q*M*b^2)*t^2 + q*M*(2*a*b+J*(1+s-b))*t - q*M*a*(J-a)

theorem curve_zero {q M J a b s t G S I : ℝ}
    (hs : S = s*t) (hi : I = a+b*t) (hg : I = G+S+t)
    (hr : q*M*J*G = M*J*S^2 + q*J*t^2 + q*M*I^2) :
    curve q M J a b s t = 0 := by
  have hG : G = a+b*t-s*t-t := by linarith only [hs,hi,hg]
  rw [hG,hs,hi] at hr
  unfold curve
  linear_combination -hr

theorem curve_sign {q M J a b s t : ℝ} (hq : 0 < q) (hM : 0 < M) (hJ : 0 < J)
    (ha : 0 < a) (hj : a < J) (ht : 0 < t) (he : curve q M J a b s t = 0)
    {z : ℝ} (hz : 0 ≤ z) :
    (curve q M J a b s z ≤ 0 ↔ z ≤ t) ∧ (0 ≤ curve q M J a b s z ↔ t ≤ z) := by
  let A := M*J*s^2+q*J+q*M*b^2
  let C := q*M*a*(J-a)
  have hp : 0 < A*z*t+C := by
    have hp := sub_pos.mpr hj
    unfold A C
    positivity
  have hid : t * curve q M J a b s z = (z-t)*(A*z*t+C) := by
    unfold curve at he ⊢
    unfold A C
    linear_combination z * he
  constructor
  · constructor
    · intro hc
      apply sub_nonpos.mp
      apply le_of_mul_le_mul_right _ hp
      rw [← hid,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le hc
    · intro hz'
      apply le_of_mul_le_mul_left _ ht
      rw [hid,mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz') hp.le
  · constructor
    · intro hc
      apply sub_nonneg.mp
      apply le_of_mul_le_mul_right _ hp
      rw [← hid,zero_mul]
      exact mul_nonneg ht.le hc
    · intro hz'
      apply le_of_mul_le_mul_left _ ht
      rw [hid,mul_zero]
      exact mul_nonneg (sub_nonneg.mpr hz') hp.le

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
