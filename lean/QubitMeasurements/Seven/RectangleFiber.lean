import QubitMeasurements.Seven.RectangleCoordinates

/-! Fixing the shorter exceptional length in addition to the four transverse coordinates fixes every length and the score. The remaining ray weights need not be unique. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {s t : State}

theorem SameAxes.ordinary (e : SameAxes s t) (hs : Weak s) (ht : Weak t)
    (rs : RankData s) (rt : RankData t) :
    s.C = t.C ∧ s.U = t.U ∧ s.V = t.V ∧ slope s.w = slope t.w ∧
    s.w 0 = t.w 0 ∧ s.G = t.G ∧ s.E = t.E := by
  have hT := e.mass hs ht rs rt
  have hx := e.shift_eq hs ht rs rt
  obtain ⟨hh,hz⟩ := e.rows hs ht rs rt
  have hC := e.arm
  unfold State.W at hC
  rw [hT] at hC
  have hU := hs.left
  rw [hh,hT,e.base,hz] at hU
  have hu := mul_left_cancel₀ (mul_pos ht.strict.2.2.2.2.1 ht.lengths.2.2.1).ne'
    (hU.trans ht.left.symm)
  have hV := hs.right
  rw [e.split,hT,e.base,hz] at hV
  have hv := mul_left_cancel₀ (mul_pos ht.strict.2.2.2.2.2.2 ht.lengths.2.2.1).ne'
    (hV.trans ht.right.symm)
  have hS := hs.singleton
  rw [hT,hz,hh,e.base,hx] at hS
  have hsl := mul_left_cancel₀ (mul_pos ht.mass ht.strict.2.1).ne' (hS.trans ht.singleton.symm)
  have hi := rs.radial
  rw [e.width,e.arm,e.pole,e.split,hT,hx] at hi
  have hW := ht.strict.2.2.2.2.2.2.trans rt.domain.2.2.1
  have hr := mul_left_cancel₀ (mul_pos rt.domain.1 hW).ne' (hi.trans rt.radial.symm)
  have hl := rs.last
  rw [e.pole,e.arm,hr,hx,hh,e.split,hsl] at hl
  have he : s.E = t.E := by linarith only [hl,rt.last]
  unfold State.I at hr
  rw [hsl,hx] at hr
  unfold shift at hx
  rw [e.split] at hx
  exact ⟨add_right_cancel hC,add_right_cancel hu,add_right_cancel hv,hsl,
    add_left_cancel hx,add_right_cancel (add_right_cancel hr),he⟩

theorem SameAxes.lengths (e : SameAxes s t) (hs : Weak s) (ht : Weak t)
    (rs : RankData s) (rt : RankData t) (hb : s.b = t.b) :
    s.a = t.a ∧ s.score = t.score := by
  obtain ⟨hc,hu,hv,hsl,hk,_,he⟩ := e.ordinary hs ht rs rt
  have hH : s.H = t.H := by rw [State.H,State.H,e.base,he,hsl]
  have hp : 0 < t.H :=
    add_pos (add_pos_of_pos_of_nonneg ht.lengths.2.2.1 ht.lengths.2.2.2.1)
      (mul_pos (by norm_num) (add_pos ht.strict.2.2.2.1 ht.strict.2.2.2.2.2.1))
  have hl := hs.lengthEq
  rw [hH,hb,hk] at hl
  have hh := mul_left_cancel₀ (mul_pos hp (pow_pos ht.lengths.1 2)).ne'
    (hl.trans ht.lengthEq.symm)
  have ha : s.a = t.a := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (add_pos (hs.lengths.1.trans hs.lengths.2.1)
      (ht.lengths.1.trans ht.lengths.2.1)).ne'
    rw [mul_zero]
    linear_combination hh
  refine ⟨ha,?_⟩
  unfold State.score State.f State.remaining
  rw [ha,hb,e.base,he,hc,hu,hv]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
