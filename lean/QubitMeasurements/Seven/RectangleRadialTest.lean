import QubitMeasurements.Seven.RectangleFinish

/-! A polynomial test at the radial weight. All divisions needed to reach the test are isolated in the input adapter. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem curve_at_split {q M J W t z p A B s : ℝ} (hM : 0 < M)
    (hc : J*(t^2+M*t) = M*W*(J-W))
    (hz : q*M*p*(1-p) = z*(q+z))
    (hi : A+B*(p*t) = p*(J-W)) (ht : M*(s*(p*t)) = t*(q+z)) :
    curve q M J A B s (p*t) = (q+z)*(J-W)*(q*W-z*(J-W)) := by
  have hd : J*t^2 + M*(J-W)^2 = M*J*(J-W-t) := by
    linear_combination hc
  have he : curve q M J A B s (p*t) =
      M*J*(s*(p*t))^2+q*J*(p*t)^2+q*M*(A+B*(p*t))^2 -
      q*M*J*(A+B*(p*t)-p*t-s*(p*t)) := by
    unfold curve
    ring
  have hf : curve q M J A B s (p*t) =
      M*J*(s*(p*t))^2 + q*M*J*(s*(p*t)) - J*(J-W-t)*(z*(q+z)) := by
    rw [he,hi,← hz]
    linear_combination q*p^2*hd
  rw [hf]
  apply mul_left_cancel₀ hM.ne'
  linear_combination J*(M*(s*(p*t))+t*(q+z)+q*M)*ht + (q+z)^2*hc

theorem cut_at_zero {q M J W t z A h : ℝ}
    (hq : 0 < q) (hM : 0 < M) (hJ : 0 < J) (_hW : 0 < W) (hlt : W < J)
    (ht : 0 < t) (hz : 0 < z) (he : t = A+h)
    (hs : t^2*z*(q+z) = A*h*q*M) (hr : q*W < z*(J-W)) :
    q*W*J*t^2 < A*h*M*(J-W)^2 ∧ 4*q*W*J < M*(J-W)^2 := by
  have hp := sub_pos.mpr hlt
  have hk : q*J < (q+z)*(J-W) := by linarith only [hr]
  have hu := mul_lt_mul hr hk.le (mul_pos hq hJ) (mul_pos hz hp).le
  have hb : q*W*J*t^2 < A*h*M*(J-W)^2 := by
    apply lt_of_mul_lt_mul_left _ hq.le
    have hv := mul_lt_mul_of_pos_left hu (pow_pos ht 2)
    linear_combination hv + (J-W)^2*hs
  refine ⟨hb,?_⟩
  apply lt_of_mul_lt_mul_right _ (pow_pos ht 2).le
  have h0 : 4*A*h ≤ t^2 := by rw [he]; nlinarith only [sq_nonneg (A-h)]
  linarith only [hb,mul_le_mul_of_nonneg_right h0 (mul_nonneg hM.le (sq_nonneg (J-W)))]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
