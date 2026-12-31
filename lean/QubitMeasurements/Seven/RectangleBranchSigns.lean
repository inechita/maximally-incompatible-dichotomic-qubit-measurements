import QubitMeasurements.Seven.RectanglePivot

/-! Sign constraints and multiple roots. A zero of both formal derivatives at an admissible root is impossible. A double root is deliberately retained. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

variable {q : Quartic} {p : ℝ}

theorem Admissible.pos (h : Admissible q p) : 0 < p := by
  exact h.k.trans (sub_pos.mp h.x)

theorem Admissible.c_pos (h : Admissible q p) : 0 < q.c :=
  div_pos (mul_pos h.beta (pow_pos h.k 2)) h.hinge

theorem Admissible.num (h : Admissible q p) : 0 < q.A p :=
  add_pos (pow_pos h.pos 2) h.c_pos

theorem Admissible.tilt (h : Admissible q p) : 0 < q.T p := by
  have hb : q.B p < p*q.X p := by
    unfold Quartic.B Quartic.X
    linarith only [mul_pos h.k h.pos,h.c_pos]
  unfold Quartic.T
  apply sub_pos.mpr
  apply lt_of_mul_lt_mul_left _ h.pos.le
  linarith only [h.order,mul_lt_mul_of_pos_left hb h.beta]

theorem Admissible.gap (h : Admissible q p) : q.X p < q.G := by
  have hz : 0 < q.beta*q.B p*(q.G-q.X p) := by
    have eq : q.beta*q.B p*(q.G-q.X p) = q.P p + q.A p*q.T p := by
      unfold Quartic.P Quartic.T Quartic.A Quartic.B Quartic.X
      ring
    rw [eq,h.root,zero_add]
    exact mul_pos h.num h.tilt
  exact sub_pos.mp (pos_of_mul_pos_right hz (mul_pos h.beta h.den).le)

theorem Admissible.const_neg (h : Admissible q p) : q.constTerm < 0 := by
  have hx := mul_lt_mul_of_pos_left h.gap h.beta
  have he := h.tilt
  unfold Quartic.T Quartic.A at he
  exact mul_neg_of_pos_of_neg h.c_pos (by linarith only [he,hx,sq_nonneg p])

theorem Admissible.small (h : Admissible q p) (hd : q.D p ≤ 0) : 2*p < q.beta := by
  have hx : q.X p < p := sub_lt_self p h.k
  unfold Quartic.D at hd
  apply lt_of_mul_lt_mul_right _ h.den.le
  linarith only [hd,h.order,mul_lt_mul_of_pos_right hx h.num]

theorem Admissible.sign (h : Admissible q p) :
    q.B p*q.dP p = -2*q.D p*q.T p := by
  simpa only [h.root,mul_zero,sub_zero] using q.firstIdentity p

theorem Admissible.common (h : Admissible q p) : q.dP p = 0 ↔ q.D p = 0 := by
  have he := h.sign
  constructor
  · intro hd
    rw [hd,mul_zero] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right h.tilt.ne')).resolve_left
      (by norm_num)
  · intro hd
    apply mul_left_cancel₀ h.den.ne'
    rw [he,hd]
    ring

theorem Admissible.double (h : Admissible q p) (hc : q.dP p = 0) :
    q.ddP p = -6*q.T p ∧ q.ddP p < 0 := by
  have he := q.secondIdentity p
  rw [h.root,(h.common.mp hc)] at he
  have hs : q.ddP p = -6*q.T p := by
    apply mul_left_cancel₀ h.den.ne'
    linarith only [he]
  exact ⟨hs,by linarith only [hs,h.tilt]⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
