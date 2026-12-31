import QubitMeasurements.Seven.OmitCell

/-! A common affine support eliminates an entire region by the nonnegativity of the shared squared norm. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def ask (g : Gram) := 1/6 + 1/50 + 1/1000 + (g.a-1/25) - (g.b+g.c-2/25)/4

theorem affine_square {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (hs : u+t ≤ 33/1000) :
    (1884/10000+u-t/4)^2 < (393/10000+u)*(9133/10000-t) := by
  have hb : t ≤ 33/1000 := by linarith only [hu,hs]
  linarith only [mul_le_mul_of_nonneg_right hs hu, mul_le_mul_of_nonneg_right hb ht,
    mul_nonneg hu ht,hu,ht]

theorem Cell.lower {g : Gram} {p : ℝ} (h : Cell g) (k : Sheet g p) :
    ask g < p := by
  have hs := h.total
  unfold Gram.trace at hs
  have hu : 0 ≤ g.a-1/25 := by linarith only [h.a]
  have ht : 0 ≤ g.b+g.c-2/25 := by linarith only [h.b,h.c]
  have hh := affine_square hu ht (by linarith only [hs])
  have hd : (ask g + 7/10000)^2 < (g.a-7/10000)*(1-g.b-g.c-6/1000-7/10000) := by
    have hn : 0 ≤ ask g+7/10000 := by unfold ask; linarith only [hs,h.a]
    have hl : ask g+7/10000 ≤ 1884/10000+(g.a-1/25)-(g.b+g.c-2/25)/4 := by
      unfold ask; linarith
    linarith only [pow_le_pow_left₀ hn hl 2,hh]
  obtain ⟨hc,hv,he⟩ := h.corrections
  have hz : 0 ≤ g.area*(1-g.b-g.c-6/1000-7/10000) :=
    mul_nonneg k.area.le (by linarith only [hs,h.a])
  have hb := mul_le_mul hc hv hz k.rank.le
  by_contra! hp
  have hx := (he p).trans (mul_le_mul_of_nonneg_left (add_le_add_left hp _) k.area.le)
  linarith only [k.root,hb,mul_lt_mul_of_pos_left hd (sq_pos_of_pos k.area),
    pow_le_pow_left₀ k.signed.le hx 2]

variable {l : Fin 7 → ℝ} {w p q v : Row} {m : ℝ}

theorem Trial.outside (h : Trial l w p q v m) : ¬ Cell (data l w) := by
  intro c
  have hh := c.lower h.first.sheet
  have hi := c.turn.lower h.second.sheet
  have hj := c.turn.turn.lower h.third.sheet
  have hm := h.mass
  have hs := c.paid
  simp only [ask,Gram.trace,Gram.turn,Row.turn,Row.total,data] at hh hi hj hm hs
  linarith only [hm,hh,hi,hj,hs,h.positive]

theorem Trial.alternative (h : Trial l w p q v m) :
    3/1000 < w.total ∨ l 0 < 1/5 ∨ l 1 < 1/5 ∨ l 2 < 1/5 := by
  by_contra! he
  apply h.outside
  exact ⟨by change 1/25 ≤ l 0 ^ 2; nlinarith only [he.2.1],
    by change 1/25 ≤ l 1 ^ 2; nlinarith only [he.2.2.1],
    by change 1/25 ≤ l 2 ^ 2; nlinarith only [he.2.2.2],
    h.small.le,h.first.paid.le,h.second.paid.le,h.third.paid.le,he.1⟩

end

end QubitSettings.Seven.Census.Thirteen.Omissions
