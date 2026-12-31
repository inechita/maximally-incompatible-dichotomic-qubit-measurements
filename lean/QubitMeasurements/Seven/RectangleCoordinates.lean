import QubitMeasurements.Seven.RectangleGuard

/-! Four coordinates determine the transverse data. The polynomial root test fixes the shift, including when the linear term changes sign. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {s t : State}

structure SameAxes (s t : State) : Prop where
  base : s.q = t.q
  width : s.M = t.M
  arm : s.W = t.W
  split : alpha s.w = alpha t.w

theorem Weak.mass (h : Weak s) : 0 < splitMass s.w :=
  add_pos h.strict.2.2.2.2.2.2 h.strict.2.2.2.2.1

theorem Weak.positive_shift (h : Weak s) : 0 < shift s.w :=
  add_pos h.strict.2.2.2.2.2.2 h.strict.1

theorem SameAxes.pole (e : SameAxes s t) : s.J = t.J := by
  rw [State.J,State.J,e.base,e.width]

theorem SameAxes.mass (e : SameAxes s t) (hs : Weak s) (ht : Weak t)
    (rs : RankData s) (rt : RankData t) : splitMass s.w = splitMass t.w := by
  have hh := rs.circle
  rw [e.pole,e.arm,e.width] at hh
  have hq := mul_left_cancel₀ rt.domain.2.1.ne' (hh.trans rt.circle.symm)
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (add_pos (add_pos hs.mass ht.mass) rt.domain.1).ne'
  rw [mul_zero]
  linear_combination hq

theorem SameAxes.rows (e : SameAxes s t) (hs : Weak s) (ht : Weak t)
    (rs : RankData s) (rt : RankData t) :
    s.w 6 = t.w 6 ∧ s.w 3 = t.w 3 := by
  have ht' := e.mass hs ht rs rt
  have ha := e.split
  have hh : s.w 6 = t.w 6 := by
    unfold splitMass at ht'
    unfold alpha at ha
    linarith only [ht',ha]
  have hb := rs.split
  rw [ht',e.base,e.width,e.split,hh] at hb
  refine ⟨hh,?_⟩
  apply sub_eq_zero.mp
  have hp := add_pos (add_pos ht.lengths.2.2.1 hs.strict.2.1) ht.strict.2.1
  apply mul_left_cancel₀ (mul_pos (pow_pos ht.mass 2) hp).ne'
  rw [mul_zero]
  linear_combination hb - rt.split

theorem SameAxes.eval (e : SameAxes s t) (hs : Weak s) (ht : Weak t)
    (rs : RankData s) (rt : RankData t) : s.eval = t.eval := by
  obtain ⟨hh,hz⟩ := e.rows hs ht rs rt
  unfold State.eval State.offset State.rate State.path
  rw [e.base,e.width,e.pole,e.arm,e.split,e.mass hs ht rs rt,hh,hz]

theorem SameAxes.shift_eq (e : SameAxes s t) (hs : Weak s) (ht : Weak t)
    (rs : RankData s) (rt : RankData t) :
    shift s.w = shift t.w := by
  apply (rt.unique hs.positive_shift.le).mp
  rw [← e.eval hs ht rs rt]
  exact rs.root

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
