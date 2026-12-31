import QubitMeasurements.Seven.RectangleTriple

/-! Convert a polynomial sign into a one-sided bound for the length of D₂. The upper bound is strict at the left endpoint α. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {s : State}

def State.second (s : State) (v : ℝ) :=
  s.J - s.W - s.offset + alpha s.w - s.w 6 - (1+s.path+s.rate)*v

theorem BasisData.rate_pos (h : BasisData s) : 0 < s.rate :=
  div_pos (mul_pos h.rank.domain.2.1 h.mass) (mul_pos h.rank.domain.1 h.arm)

theorem BasisData.path_pos (h : BasisData s) : 0 < s.path :=
  div_pos (mul_pos h.h h.q) (mul_pos h.mass h.z)

theorem BasisData.intercept (h : BasisData s) :
    s.I = s.offset + s.rate*shift s.w := by
  have hm := h.rank.domain.1
  have hw := h.arm
  unfold State.offset State.rate
  field_simp
  linarith only [h.rank.radial]

theorem Weak.second_eq (hw : Weak s) (hr : RankData s) :
    s.E = s.second (shift s.w) := by
  have h := hw.basis hr
  have hs : slope s.w = s.path * shift s.w := by
    rw [State.path,div_mul_eq_mul_div,eq_div_iff (mul_pos h.mass h.z).ne']
    linarith only [hw.singleton]
  unfold State.second
  linarith only [hr.last,h.intercept,hs]

theorem BasisData.second_anti (h : BasisData s) : StrictAnti s.second := by
  intro u v he
  have hp := add_pos (add_pos zero_lt_one h.path_pos) h.rate_pos
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left he hp) _

theorem Weak.second_bound (hw : Weak s) (hr : RankData s) {v : ℝ} (hv : 0 ≤ v)
    (he : s.eval v ≤ 0) : s.E ≤ s.second v := by
  rw [hw.second_eq hr]
  exact (hw.basis hr).second_anti.antitone ((hr.bracket v hv).1.mp he)

theorem Weak.second_strict (hw : Weak s) (hr : RankData s) {v : ℝ} (hv : 0 ≤ v)
    (he : s.eval v < 0) : s.E < s.second v := by
  rw [hw.second_eq hr]
  exact (hw.basis hr).second_anti (lt_of_not_ge fun h =>
    he.not_ge ((hr.bracket v hv).2.mpr h))

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
