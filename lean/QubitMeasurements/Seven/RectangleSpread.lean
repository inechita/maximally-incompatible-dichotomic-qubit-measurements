import QubitMeasurements.Seven.RectangleHigh

/-! A global inequality on the coordinate image. Every square retained here has a nonnegative coefficient. The rate test does not require a cell or numerical ceilings. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {s : State}

def State.loss (s : State) (x : ℝ) :=
  2*(splitMass s.w+(1+s.path)*x-alpha s.w-s.a*s.l) +
  (s.f-Real.sqrt s.C)^2/2 + (s.f+Real.sqrt s.C-2*Real.sqrt s.E)^2/6 +
  (2*Real.sqrt s.q-s.radius)^2/9

theorem Weak.mass_budget (hw : Weak s) (hr : RankData s) :
    s.f^2+s.C+s.E = s.J-2*(splitMass s.w+(1+s.path)*shift s.w-alpha s.w-s.a*s.l) := by
  have h := hw.basis hr
  have hs : s.path * shift s.w = slope s.w := by
    rw [State.path,div_mul_eq_mul_div,div_eq_iff (mul_pos h.mass h.z).ne']
    linarith only [hw.singleton]
  have he := hr.last
  unfold State.I State.W at he
  simp only [splitMass,alpha,shift] at he hs ⊢
  linarith only [he,hs,hw.gapEq]

theorem grouped_bound {J R d T f c e L K : ℝ} (hR : R^2 = 1-J)
    (hT : T^2+(d-R/2)^2 ≤ 9*R^2/4) (hL : L = T+f+c+e)
    (hK : f^2+c^2+e^2 = J-2*K) :
    4*L^2 ≤ 21*(1-(2*K+(f-c)^2/2+(f+c-2*e)^2/6+(2*d-R)^2/9)) := by
  rw [hL]
  linarith only [hR,hT,hK,sq_nonneg (4*T-3*(f+c+e))]

theorem Weak.score_budget (hw : Weak s) (hr : RankData s) :
    4*s.score^2 ≤ 21*(1-s.loss (shift s.w)) := by
  have h := hw.basis hr
  have he : s.radius^2 = 1-s.J := by
    rw [State.radius,Real.sq_sqrt (add_pos h.q hr.domain.1).le,State.J]
    ring
  unfold State.loss
  apply grouped_bound he (hw.triple hr).2
  · unfold State.score State.three State.f State.remaining
    ring
  · rw [Real.sq_sqrt hw.lengths.2.2.2.2.1,Real.sq_sqrt hw.lengths.2.2.2.1]
    exact hw.mass_budget hr

theorem Budget.loss_lt (hb : Budget s) (hw : Weak s) (hr : RankData s) {v : ℝ}
    (hv : 0 ≤ v) (he : s.eval v ≤ 0) : s.loss v < 61/200 := by
  have hh : s.loss v ≤ s.loss (shift s.w) := by
    have hp := (hw.basis hr).path_pos
    unfold State.loss
    linarith only [mul_le_mul_of_nonneg_left ((hr.bracket v hv).1.mp he)
      (add_pos zero_lt_one hp).le]
  have hl : 19106/10000 ≤ s.score := by
    refine le_trans ?_ hb.score
    unfold benchmark
    linarith only [sqrt_lower]
  linarith only [hh,hw.score_budget hr,pow_le_pow_left₀
    (by norm_num : (0:ℝ) ≤ 19106/10000) hl 2]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
