import QubitMeasurements.Seven.TenHexCut

/-!
# A common floor for the three merged lengths

The deletion charge makes the adjusted upper bound impossible at or below
half the plane radius. In this range even a tilted pair obeys the regular
gain inequality. We need no restriction on which pair is marked.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Thirteen.A4
set_option maxHeartbeats 2400000

variable {a K g h z L : ℝ}

/-- A strict necessary condition for exceeding the regular gain. -/
theorem Pair.charged_adjusted (p : Pair a K g) (ha : 0 ≤ a)
    (hc : 10389/10000*g < p.cost) (he : rise a g*p.q < p.gain) :
    2*K^2 + 13*a*p.q < 8*g^2 := by
  have hg : g^2 < 13*p.gain := by
    have hp : 0 ≤ 10389/10000*g :=
      mul_nonneg (by norm_num) p.gpos.le
    have hh := pow_lt_pow_left₀ hc hp (by decide : (2 : ℕ) ≠ 0)
    unfold Pair.gain
    linarith only [hh,sq_nonneg g]
  have hd : 0 < 4*K^2-3*g^2 := by linarith only [p.cpos,sq_nonneg g]
  apply lt_of_mul_lt_mul_left _ (sq_nonneg g)
  linarith only [mul_lt_mul_of_pos_right hg hd,p.adjusted ha he]

/-- This is a bound on gain. It does not force the tilt to vanish. -/
theorem Pair.charged_regular (p : Pair a K g) (ha : 0 ≤ a)
    (hc : 10389/10000*g < p.cost) (hs : g ≤ K/2) :
    p.gain ≤ rise a g*p.q := by
  by_contra! he
  linarith only [p.charged_adjusted ha hc he,pow_le_pow_left₀ p.gpos.le hs 2,
    mul_nonneg ha p.qpos.le]

/-- The two variance supports use the other four components symmetrically. -/
theorem Pair.charged_floor (p : Pair a K g) (q : Pair a K h) (r : Pair a K z)
    (ha : 0 < a) (hk : 0 < K) (hcircle : K^2+a^2 = 1)
    (ha' : a < 47/100) (hbox : 293/1000 < p.cost)
    (hc : 10389/10000*g < p.cost) (hl : benchmark ≤ L)
    (hs : L = a + p.cost + q.cost + r.cost)
    (hb : a^2 + p.α^2 + p.β^2 + q.α^2 + q.β^2 + r.α^2 + r.β^2 + 2/3*L^2 ≤ 3) :
    5/19 < g := by
  by_contra! hg
  have hg₂ := pow_le_pow_left₀ p.gpos.le hg 2
  have hK : 10/19 < K := by
    by_contra! hn
    linarith only [hcircle,pow_le_pow_left₀ hk.le hn 2,pow_le_pow_left₀ ha.le ha'.le 2]
  have hv := p.charged_regular ha.le hc (by linarith only [hg,hK])
  unfold Pair.gain at hv
  have hp := rise_pos a p.gpos
  have hu := mul_le_mul_of_nonneg_left (p.height_cap ha.le) hp.le
  have hh := benchmark_lower.trans_le hl
  have hL := pow_lt_pow_left₀ hh (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  unfold Pair.cost at hs
  rcases le_total a (3/20) with h₁ | h₁
  · have ht : 38/100 < p.cost := by
      unfold Pair.cost
      linarith only [hh,hL,hs,hb,h₁,sq_nonneg (a-15/100),
        sq_nonneg (p.α-19/100),sq_nonneg (p.β-19/100),
        sq_nonneg (q.α-345/1000),sq_nonneg (q.β-345/1000),
        sq_nonneg (r.α-345/1000),sq_nonneg (r.β-345/1000)]
    linarith only [hu,hv,hg₂,rise_eq a g,mul_pos ha hp,
      pow_lt_pow_left₀ ht (by norm_num) (by decide : (2 : ℕ) ≠ 0)]
  rcases le_total a (11/50) with h₂ | h₂
  · have ht : 31/100 < p.cost := by
      unfold Pair.cost
      linarith only [hh,hL,hs,hb,h₂,sq_nonneg (a-22/100),
        sq_nonneg (p.α-155/1000),sq_nonneg (p.β-155/1000),
        sq_nonneg (q.α-345/1000),sq_nonneg (q.β-345/1000),
        sq_nonneg (r.α-345/1000),sq_nonneg (r.β-345/1000)]
    linarith only [hu,hv,hg₂,
      rise_cut p.gpos ha (show (0:ℝ) < 154/1000 by norm_num) (by linarith only [hg₂,h₁]),
      pow_lt_pow_left₀ ht (by norm_num) (by decide : (2 : ℕ) ≠ 0)]
  · linarith only [hu,hv,hg₂,
      rise_cut p.gpos ha (show (0:ℝ) < 124/1000 by norm_num) (by linarith only [hg₂,h₂]),
      pow_lt_pow_left₀ hbox (by norm_num) (by decide : (2 : ℕ) ≠ 0)]

theorem Window.floors {b : Frame L} (w : Window b) (hl : benchmark ≤ L) :
    5/19 < b.g ∧ 5/19 < b.z ∧ 5/19 < b.h := by
  obtain ⟨h₁,h₂,h₃⟩ := w.charge
  exact ⟨b.left.charged_floor b.marked b.right b.apos b.Kpos b.circle w.axis.2
      w.left.2.2.1 h₁ hl b.score w.total,
    b.marked.charged_floor b.left b.right b.apos b.Kpos b.circle w.axis.2
      w.marked.2.2.1 h₂ hl (by linarith only [b.score]) (by linarith only [w.total]),
    b.right.charged_floor b.left b.marked b.apos b.Kpos b.circle w.axis.2
      w.right.2.2.1 h₃ hl (by linarith only [b.score]) (by linarith only [w.total])⟩

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
