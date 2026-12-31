import QubitMeasurements.Seven.RectangleBranches

/-! Recover the shorter length and the pair objective at the retained root. Score comparisons use only positive denominators and can include equality. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

def Quartic.short (q : Quartic) (p : ℝ) := Real.sqrt (q.B p/(2*p))
def Quartic.pair (q : Quartic) (p : ℝ) := q.X p/q.short p
def Quartic.scoreTest (q : Quartic) (p r : ℝ) := 2*p*(q.X p)^2-r^2*q.B p

variable {q : Quartic} {a b l p : ℝ}

theorem Admissible.short_pos (h : Admissible q p) : 0 < q.short p :=
  Real.sqrt_pos.mpr (div_pos h.den (mul_pos (by norm_num) h.pos))

theorem PivotData.recover (h : PivotData q a b l p) :
    q.short p = b ∧ q.pair p = a+b := by
  have he : q.short p = b := by
    have hd : q.B p/(2*p) = b^2 := by
      rw [div_eq_iff (mul_pos (by norm_num) h.pos).ne',h.denominator,mul_comm (b^2)]
    rw [Quartic.short,hd,Real.sqrt_sq h.short.le]
  refine ⟨he,?_⟩
  rw [Quartic.pair,he,h.x_eq,div_eq_iff h.short.ne',mul_comm b]

theorem Admissible.pair_pos (h : Admissible q p) : 0 < q.pair p :=
  div_pos h.x h.short_pos

theorem Admissible.pair_sq (h : Admissible q p) : (q.pair p)^2*q.B p = 2*p*(q.X p)^2 := by
  have hp := mul_pos (show (0:ℝ) < 2 by norm_num) h.pos
  rw [Quartic.pair,div_pow,Quartic.short,Real.sq_sqrt (div_pos h.den hp).le]
  have hb := h.den
  field_simp

theorem Admissible.test_lt (h : Admissible q p) {r : ℝ} (hr : 0 ≤ r) :
    q.pair p < r ↔ q.scoreTest p r < 0 := by
  rw [Quartic.scoreTest,← h.pair_sq,sub_neg]
  constructor
  · intro hlt
    apply mul_lt_mul_of_pos_right _ h.den
    nlinarith only [hlt,h.pair_pos]
  · intro hlt
    have ht := lt_of_mul_lt_mul_right hlt h.den.le
    exact lt_of_not_ge fun hn => ht.not_ge (pow_le_pow_left₀ hr hn 2)

theorem Admissible.test_eq (h : Admissible q p) {r : ℝ} (hr : 0 ≤ r) :
    q.pair p = r ↔ q.scoreTest p r = 0 := by
  rw [Quartic.scoreTest,← h.pair_sq,sub_eq_zero]
  constructor
  · intro he
    rw [he]
  · intro he
    have hs := mul_right_cancel₀ h.den.ne' he
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (add_pos_of_pos_of_nonneg h.pair_pos hr).ne'
    rw [zero_mul]
    linear_combination hs

variable {s t : State}

theorem SameAxes.quartic (e : SameAxes s t) (hs : Weak s) (ht : Weak t)
    (rs : RankData s) (rt : RankData t) : s.quartic = t.quartic := by
  obtain ⟨_,_,_,hl,hk,hg,he⟩ := e.ordinary hs ht rs rt
  unfold State.quartic State.H
  rw [e.base,he,hl,hk,hg]

theorem SameAxes.at_pivot (e : SameAxes s t) (hs : Weak s) (ht : Weak t)
    (rs : RankData s) (rt : RankData t) (he : s.pivot = t.pivot) :
    s.b = t.b ∧ s.a = t.a ∧ s.score = t.score := by
  have hb := hs.pivot_data.recover.1
  rw [e.quartic hs ht rs rt,he,ht.pivot_data.recover.1] at hb
  exact ⟨hb.symm,e.lengths hs ht rs rt hb.symm⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
