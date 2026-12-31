import QubitMeasurements.Seven.A4Ranges

/-!
# Lower bounds on the two marked costs

For the coefficient of the square use the lower endpoint of k even
inside the denominator, holding the slope fixed at its true value.
Only the positive part of a lower bound may be squared directly.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4.Boxes

def bottom (a : Band) : Band := ⟨a.lo,a.lo⟩

def den (k t m : Band) :=
  let y := plus (pt 1) (ratio (times 2 t) (prod m floorLen))
  plus (complement (times 8 k)) (prod (per (times 3 k) 2) (pow2 y))

def factor (k m : Band) := ratio (times 2 (bottom k)) (den (bottom k) k m)

def fee (k m y : Band) :=
  prod (factor k m) (pow2 (minus (plus y m) (ratio (times 2 k) m)))

noncomputable def denom (k t m : ℝ) :=
  1 - 8 * k + (3 * k / 2) * slope t m (77 / 1000) ^ 2

theorem denom_floor {k t m : ℝ} (hk : 0 ≤ k) (ha : 9 / 2500 < 1 - 8 * k) :
    val 1 ≤ denom k t m := by
  unfold denom
  exact le_add_of_le_of_nonneg (by linarith [tick]) (by positivity)

theorem increase {l k m : ℝ} (hl : 0 ≤ l) (hk : l ≤ k)
    (ha : 9 / 2500 < 1 - 8 * k) :
    2 * l / denom l k m ≤ 2 * k / denom k k m := by
  have hu : 0 < val 1 := by norm_num [val, scale]
  rw [div_le_div_iff₀ (hu.trans_le (denom_floor hl (by linarith)))
    (hu.trans_le (denom_floor (hl.trans hk) ha))]
  unfold denom
  linarith only [hk]

theorem coeff_lower {l k m : ℝ} {a b c : Band} (hl : In l a) (hk : In k c) (hm : In m b)
    (hp : 77 / 1000 < m) (ha : 9 / 2500 < 1 - 8 * l) :
    In (2 * l / denom l k m) (ratio (times 2 a) (den a c b)) := by
  have hy : In (slope k m (77 / 1000)) (plus (pt 1) (ratio (times 2 c) (prod b floorLen))) :=
    one_in.add (hk.twice.div (hm.mul floor_in) (by linarith [tick]))
  have h8 : In (8 * l) (times 8 a) := by simpa using hl.smul 8
  have h3 : In (3 * l) (times 3 a) := by simpa using hl.smul 3
  exact hl.twice.div ((h8.comp (by linarith)).add (h3.half.mul hy.square))
    (denom_floor hl.nn ha)

theorem fee_lower {k m y : ℝ} {a b c : Band} (hk : In k a) (hm : In m b) (hy : In y c)
    (hp : 77 / 1000 < m) (ha : 9 / 2500 < 1 - 8 * k) :
    val (fee a b c).lo ≤ relaxed k m y := by
  let l := val a.lo
  have hl : In l (bottom a) := ⟨le_rfl, le_rfl⟩
  have hle : l ≤ k := hk.1
  have hc : In (2 * l / denom l k m) (factor a b) :=
    coeff_lower hl hk hm hp (by linarith)
  have hq := hk.twice.div hm (by linarith [tick])
  have hr : In (max (y + charge k m) 0) (minus (plus c b) (ratio (times 2 a) b)) := by
    rw [charge, ← add_sub_assoc]
    simp only [In, minus, val_sub]
    exact ⟨max_le_max (sub_le_sub (hy.add hm).1 hq.2) le_rfl,
      max_le_max (sub_le_sub (hy.add hm).2 hq.1) le_rfl⟩
  have hu : (max (y + charge k m) 0) ^ 2 ≤ (y + charge k m) ^ 2 := by
    rcases le_total (y + charge k m) 0 with h|h
    · rw [max_eq_right h]; simpa using sq_nonneg (y + charge k m)
    · rw [max_eq_left h]
  have he := increase (m := m) hl.nn hle ha
  refine (hc.mul hr.square).1.trans ((mul_le_mul he hu (sq_nonneg _) (hc.nn.trans he)).trans ?_)
  unfold relaxed denom
  rw [div_mul_eq_mul_div, show 3 * k / 2 = 3 / 4 * (2 * k) by ring]

def y6 (b : Box) := prod (plus (bandG b) b.d)
  (complement (ratio (times 2 (prod (bandB b) b.p)) (bandG b)))

def y7 (b : Box) := prod (plus (bandB b) b.d) (complement (times 2 b.p))

variable {b : Box} {s : Parameters}

theorem six_in (h : Shape s) (i : Fits b s) :
    In ((s.g + s.d) * (1 - 2 * s.k / (s.g * s.d))) (y6 b) := by
  have hd : 0 < s.d := by linarith [h.d]
  have hg := h.hd.contrast
  have he : 2 * s.k / (s.g * s.d) = 2 * (s.b * s.p) / s.g := by
    rw [h.hd.price]; field_simp
  rw [he]
  have hz : 2 * (s.b * s.p) / s.g ≤ 1 := by
    rw [div_le_iff₀ hg]
    nlinarith [h.g_bounds.2.2, h.b, h.pu]
  have gv := g_in h i
  exact (gv.add i.d).mul ((((b_in h i).mul i.p).twice.div gv
    (by linarith [tick,h.b,h.g_bounds.2.2])).comp hz)

theorem seven_in (h : Shape s) (i : Fits b s) :
    In (charge s.k s.b + charge s.k s.d) (y7 b) := by
  have hd : 0 < s.d := by linarith [h.d]
  have hb : 0 < s.b := by linarith [h.b]
  have he : charge s.k s.b + charge s.k s.d = (s.b + s.d) * (1 - 2 * s.p) := by
    unfold charge
    rw [h.hd.price]
    field_simp
    ring
  rw [he]
  exact ((b_in h i).add i.d).mul (i.p.twice.comp (by linarith [h.pu]))

end QubitSettings.Seven.Census.Thirteen.A4.Boxes
