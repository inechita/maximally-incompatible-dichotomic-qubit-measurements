import QubitMeasurements.Seven.RectangleBasis

/-! An exact bound for the three lengths D₁, C₁ and C₂. The proof also retains a square measuring displacement from the largest sum. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem triple_estimate {d u v r z : ℝ}
    (hd : 0 < d) (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (he : r^2 = d^2+u^2+v^2+2*z)
    (ha : d^2*(u*v)^2 = z^2*r^2) :
    d+u+v ≤ 3*r/2 ∧ (d+u+v)^2 + (d-r/2)^2 ≤ 9*r^2/4 := by
  have hx : d*(u*v) = z*r := by
    have hq : (d*(u*v))^2 = (z*r)^2 := by rw [mul_pow,mul_pow z,ha]
    have hn : 0 ≤ d*(u*v) := by positivity
    have hm : 0 ≤ z*r := by positivity
    nlinarith only [hn,hm,hq]
  have hu' : d ≤ r := by
    nlinarith only [hr,he,sq_nonneg u,sq_nonneg v,hz]
  have hk : 0 ≤ d*(r-d)-2*z := by
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos hr hd)
    rw [mul_zero]
    have hp := mul_nonneg hd.le (sq_nonneg (u-v))
    linarith only [hp,hx,congrArg (fun t => d*t) he]
  have hpair : (u+v)^2 + (d-r/2)^2 ≤ (3*r/2-d)^2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hx,mul_nonneg (sub_nonneg.mpr hu') hk,congrArg (fun t => d*t) he]
  have ht : u+v ≤ 3*r/2-d := by
    nlinarith only [hpair,sq_nonneg (d-r/2),hu',hr]
  exact ⟨by linarith only [ht],by linarith only [hpair,mul_le_mul_of_nonneg_left ht hd.le]⟩

variable {s : State}

def State.radius (s : State) : ℝ := Real.sqrt (s.q+s.M)
def State.three (s : State) : ℝ := Real.sqrt s.q + Real.sqrt s.U + Real.sqrt s.V

theorem Weak.pair_area (hw : Weak s) (hr : RankData s) :
    s.q * (s.U*s.V) = (s.w 3)^2*(s.q+s.M) := by
  have hl := hw.left
  have hv := hw.right
  have he : s.w 6 * (s.U+s.w 3) = alpha s.w * (s.V+s.w 3) := by
    apply mul_left_cancel₀ hw.lengths.2.2.1.ne'
    linear_combination hl - hv
  have ha : splitMass s.w * (s.U+s.w 3) = alpha s.w*s.M := by
    unfold State.M splitMass
    unfold alpha at he ⊢
    linear_combination he
  have hb : splitMass s.w * (s.V+s.w 3) = s.w 6*s.M := by
    unfold State.M splitMass
    unfold alpha at he
    linear_combination -he
  have hh : s.q*(s.U+s.w 3)*(s.V+s.w 3) = s.w 3*(s.q+s.w 3)*s.M := by
    apply mul_left_cancel₀ (pow_pos hw.mass 2).ne'
    linear_combination s.q*splitMass s.w*(s.V+s.w 3)*ha +
      s.q*alpha s.w*s.M*hb - s.M*hr.split
  unfold State.M at hh ⊢
  linear_combination hh

theorem Weak.triple (hw : Weak s) (hr : RankData s) :
    s.three ≤ 3*s.radius/2 ∧
      s.three^2 + (Real.sqrt s.q-s.radius/2)^2 ≤ 9*s.radius^2/4 := by
  obtain ⟨_,_,hq,_,_,hu,hv,_⟩ := hw.lengths
  have he := Real.sq_sqrt (add_pos hq hr.domain.1).le
  apply triple_estimate (z := s.w 3) (Real.sqrt_pos.2 hq) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hw.strict.2.1.le
  · rw [he,Real.sq_sqrt hq.le,Real.sq_sqrt hu,Real.sq_sqrt hv,State.M]
    ring
  · rw [he,mul_pow,Real.sq_sqrt hq.le,Real.sq_sqrt hu,Real.sq_sqrt hv]
    exact hw.pair_area hr

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
