import QubitMeasurements.Seven.A4Cost

/-!
# Enclosing the two frame budgets and the separation penalty

Complete the squares around the barycenter before enclosing any
squares. This avoids losing the variance when an interval contains
its center. The gap term is retained even at a zero lower endpoint.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4.Boxes


def distance (a b : Band) : Band :=
  ⟨max (a.lo - b.hi) (b.lo - a.hi), a.hi + b.hi⟩

def dev (a b : Band) := pow2 (distance a b)

theorem In.dev {x y : ℝ} {a b : Band} (hx : In x a) (hy : In y b) :
    In ((x - y) ^ 2) (Boxes.dev a b) := by
  have h : In |x - y| (distance a b) := by
    simp only [In, distance, val_max, val_sub, val_add]
    refine ⟨max_le (max_le ((sub_le_sub hx.1 hy.2).trans (le_abs_self _)) (abs_nonneg _))
      (max_le ?_ (abs_nonneg _)), abs_le.mpr ?_⟩
    · rw [← abs_sub_comm]
      exact (sub_le_sub hy.1 hx.2).trans (le_abs_self _)
    · constructor <;> linarith [hx.2,hy.2,hx.nn,hy.nn]
  simpa only [sq_abs, Boxes.dev, pow2] using h.square

def pen (b : Box) :=
  prod (pow2 (bandDelta b)) (plus (per (pt 4) 3)
    (times 4 (prod (complement (bandZ b))
      (plus (pt 1) (ratio (pt 1) (complement (bandH b)))))))

def geom6 (b : Box) :=
  let L := minus ref (bandDelta b)
  let g := bandG b
  plus (plus (plus (per (times 5 (pow2 L)) 6) (dev g (per L 6)))
    (dev b.d (per L 6))) (per (dev (plus g b.d) (per L 3)) 4)

def geom7 (b : Box) :=
  plus (plus (plus (plus (per (times 17 (pow2 ref)) 21)
    (per (dev b.f (per (times 2 ref) 7)) 2)) (per (pow2 (gapRange b)) 2))
    (dev b.d (per ref 7))) (per (dev (plus b.f b.d) (per (times 3 ref) 7)) 4)

def cost6 (b : Box) := (geom6 b).lo + (fee (bandK b) (bandM b) (y6 b)).lo
def cost7 (b : Box) := (geom7 b).lo + (fee (bandK b) (bandM b) (y7 b)).lo

variable {s : Parameters} {b : Box}

theorem Shape.penalty (h : Shape s) :
    s.T = s.delta ^ 2 * (4 / 3 + 4 * ((1 - s.zeta) * (1 + 1 / (1 - frac s)))) := by
  have hf : 0 < s.f := by linarith [h.f]
  have hg := h.hd.contrast
  have ht : 1 - frac s = s.g / s.f := by
    unfold frac Parameters.delta
    field_simp
    ring
  have hj : s.J = s.delta * (s.f + s.g) := by
    unfold Parameters.delta
    linarith only [h.hd.second]
  rw [ht, Parameters.T, hj]
  field_simp
  ring

theorem pen_in (h : Shape s) (i : Fits b s) : In s.T (pen b) := by
  rw [h.penalty]
  have hh := (frac_in h i).comp (by linarith [h.frac_bounds.2])
  have hu := one_in.div hh (by linarith [tick,h.frac_bounds.2])
  have hz := (z_in h i).comp (by linarith [h.zu])
  have hv : In (4 / 3) (per (pt 4) 3) := by simpa using (in_pt 4).per 3 (by decide)
  exact (delta_in h i).square.mul (hv.add (hz.mul (one_in.add hu)).four)

theorem cost6_bound (h : Shape s) (i : Fits b s) :
    s.bound6 ≤ 3 - val (cost6 b) := by
  have hg := g_in h i
  have hL := ref_in.sub (delta_in h i) (by
    unfold Parameters.delta
    linarith [h.hd.pair.2,h.hd.contrast,benchmark_lower])
  have hc := hL.per 6 (by decide)
  have he := ((((hL.square.smul 5).per 6 (by decide)).add (hg.dev hc)).add
    (i.d.dev hc)).add (((hg.add i.d).dev (hL.per 3 (by decide))).quarter)
  have hp := fee_lower (k_in h i) (mean_in h i) (six_in h i)
    (s.mean_box h.hd).1 h.hd.missing
  have hb := he.1
  change val (geom6 b).lo ≤ _ at hb
  norm_num only [Nat.cast_ofNat] at hb
  rw [Parameters.bound6, cost6, val_add]
  apply le_trans _ (sub_le_sub_left (add_le_add hb hp) 3)
  unfold Parameters.mean Parameters.delta
  exact le_of_eq (by ring)

theorem cost7_bound (h : Shape s) (i : Fits b s) :
    s.bound7 ≤ 3 - val (cost7 b) := by
  have hc := (ref_in.twice.per 7 (by decide))
  have he := (((((ref_in.square.smul 17).per 21 (by decide)).add
    (i.f.dev hc).half).add (gap_in h i).square.half).add
    (i.d.dev (ref_in.per 7 (by decide)))).add
    (((i.f.add i.d).dev ((ref_in.smul 3).per 7 (by decide))).quarter)
  have hp := fee_lower (k_in h i) (mean_in h i) (seven_in h i)
    (s.mean_box h.hd).1 h.hd.missing
  have hb := he.1
  change val (geom7 b).lo ≤ _ at hb
  norm_num only [Nat.cast_ofNat] at hb
  rw [Parameters.bound7, cost7, val_add]
  apply le_trans _ (sub_le_sub_left (add_le_add hb hp) 3)
  unfold Parameters.mean Parameters.f gap
  exact le_of_eq (by ring)


end QubitSettings.Seven.Census.Thirteen.A4.Boxes
