import QubitMeasurements.Seven.RectangleSecond

/-! Monotone bounds on the exceptional length from an enclosing pair of scalar tests. The hinge denominator is bounded away from zero by q throughout. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {s : State}

def State.floorH (s : State) (u v : ℝ) :=
  s.q + max 0 (s.second v) + 2*s.path*u
def State.maxA (s : State) (u v : ℝ) :=
  s.b^2 + 2*(v-alpha s.w) + (v-alpha s.w)^2/(s.floorH u v * s.b^2)
def State.upper (s : State) (u v : ℝ) :=
  Real.sqrt (s.maxA u v) + s.b + Real.sqrt (s.second u) + Real.sqrt s.C + 3*s.radius/2

structure Encloses (s : State) (u v : ℝ) : Prop where
  left : 0 ≤ u
  right : 0 ≤ v
  lower : s.eval u ≤ 0
  upper : 0 ≤ s.eval v

variable {u v : ℝ}

theorem Encloses.bounds (e : Encloses s u v) (hr : RankData s) :
    u ≤ shift s.w ∧ shift s.w ≤ v :=
  ⟨(hr.bracket u e.left).1.mp e.lower,(hr.bracket v e.right).2.mp e.upper⟩

theorem Encloses.hinge (e : Encloses s u v) (hw : Weak s) (hr : RankData s) :
    0 < s.floorH u v ∧ s.floorH u v ≤ s.H := by
  have h := hw.basis hr
  obtain ⟨hl,hu⟩ := e.bounds hr
  have he : s.second v ≤ s.E := by
    rw [hw.second_eq hr]
    exact h.second_anti.antitone hu
  have hs : s.path * shift s.w = slope s.w := by
    rw [State.path,div_mul_eq_mul_div,div_eq_iff (mul_pos h.mass h.z).ne']
    linarith only [hw.singleton]
  have ht := mul_le_mul_of_nonneg_left hl h.path_pos.le
  rw [hs] at ht
  unfold State.floorH State.H
  refine ⟨add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h.q (le_max_left _ _))
    (mul_nonneg (by have := h.path_pos; positivity) e.left),?_⟩
  linarith only [ht,max_le hw.lengths.2.2.2.1 he]

theorem Encloses.first (e : Encloses s u v) (hw : Weak s) (hr : RankData s) :
    s.a^2 ≤ s.maxA u v := by
  have hb := pow_pos hw.lengths.1 2
  have hk := hw.strict.1
  have hd : s.w 0 ≤ v-alpha s.w := by
    have he := (e.bounds hr).2
    unfold shift at he
    linarith only [he]
  obtain ⟨hf,hh⟩ := e.hinge hw hr
  have ah : 0 < s.H*s.b^2 := mul_pos (hf.trans_le hh) hb
  have ha : s.a^2-s.b^2-2*s.w 0 = s.w 0^2/(s.H*s.b^2) := by
    rw [eq_div_iff ah.ne',mul_comm]
    exact hw.lengthEq
  have hq : s.w 0^2 / (s.H*s.b^2) ≤ (v-alpha s.w)^2/(s.floorH u v*s.b^2) := by
    rw [div_le_div_iff₀ ah (mul_pos hf hb)]
    exact mul_le_mul (pow_le_pow_left₀ hk.le hd 2) (mul_le_mul_of_nonneg_right hh hb.le)
      (mul_pos hf hb).le (sq_nonneg _)
  unfold State.maxA
  linarith only [ha,hq,hd]

theorem Encloses.score (e : Encloses s u v) (hw : Weak s) (hr : RankData s) :
    s.score ≤ s.upper u v := by
  have ha := Real.sqrt_le_sqrt (e.first hw hr)
  rw [Real.sqrt_sq (hw.lengths.1.trans hw.lengths.2.1).le] at ha
  have he := Real.sqrt_le_sqrt (hw.second_bound hr e.left e.lower)
  have ht := (hw.triple hr).1
  unfold State.three at ht
  unfold State.score State.remaining State.f State.upper
  linarith only [ha,he,ht]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
