import QubitMeasurements.Seven.OmitSignedPrice

/-! Charging the three signed inequalities to the same total omitted deficit gives a strict contradiction on both closed boxes. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

variable {r k p v a b : ℝ} {g : Gram}

theorem Rates.charge (h : Rates r k p v a b) (s : Region g r k) :
    g.E+v*(2*g.d+g.B)+a*g.A +
    (g.turn.E+v*(2*g.turn.d+g.turn.B)+a*g.turn.A) +
    (g.turn.turn.E+v*(2*g.turn.turn.d+g.turn.turn.B)+a*g.turn.turn.A) +
    (g.d+g.e+g.f) < 3*p-3*r/2-1/2 := by
  let D := g.d+g.e+g.f
  have hd : 0 ≤ D := add_nonneg (add_nonneg s.d s.e) s.f
  have he : 0 ≤ D^2 - (g.d^2+g.e^2+g.f^2) := by
    unfold D
    linarith only [mul_nonneg s.d s.e,mul_nonneg s.e s.f,mul_nonneg s.f s.d]
  have h1 := mul_le_mul_of_nonneg_right h.pay he
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd s.limit 2)
    (show 0 ≤ 60*(a+v) by linarith only [h.pay])
  have h3 := mul_le_mul_of_nonneg_left s.limit (show 0 ≤ 1+2*v by linarith only [h.first])
  unfold D at h1
  simp only [Gram.turn,Gram.E,Gram.A,Gram.B]
  linarith only [h.margin,h1,h2,h3]

theorem Rates.conflict (h : Rates r k p v a b) (s : Region g r k) {y : Row}
    (h1 : Sheet g y.x) (h2 : Sheet g.turn y.y) (h3 : Sheet g.turn.turn y.z)
    (hm : 0 ≤ 1+g.trace+2*(g.d+g.e+g.f)-2*y.total) : False := by
  have hx := h.price_bound s h1
  have hy := h.price_bound s.turn h2
  have hz := h.price_bound s.turn.turn h3
  have hc := h.charge s
  simp only [Gram.turn,Gram.trace,Row.total] at hy hz hc hm
  linarith only [hx,hy,hz,hc,hm]

theorem Rates.axis {l : Fin 7 → ℝ} {w y q z : Row} {m c : ℝ}
    (h : Rates (c^2) k p v a b) (t : Trial l w y q z m)
    (hc : 0 ≤ c) (hw : w.total ≤ k) :
    l 0 < c ∨ l 1 < c ∨ l 2 < c := by
  by_contra! hn
  have hs : Region (data l w) (c^2) k :=
    ⟨pow_le_pow_left₀ hc hn.1 2,pow_le_pow_left₀ hc hn.2.1 2,pow_le_pow_left₀ hc hn.2.2 2,
      t.first.paid.le,t.second.paid.le,t.third.paid.le,t.small.le,hw⟩
  exact h.conflict hs (y:=y) t.first.sheet t.second.sheet t.third.sheet
    (t.positive.trans t.mass.le)

end

end QubitSettings.Seven.Census.Thirteen.Omissions
