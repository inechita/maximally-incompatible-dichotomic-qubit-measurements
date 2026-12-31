import QubitMeasurements.Seven.A4Shape

/-!
# Directed bounds on the scalar parameters

The gap expression is monotone in its normalized variables. In the
product for b we preserve that dependence via the gap. Three updates
of the contrast interval suffice for the proposed subdivision.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4.Boxes

def lengths : Band := ⟨77000000,470000000⟩
def ref : Band := ⟨1910683602,1910683603⟩
def floorLen : Band := ⟨77000000,77000000⟩
def pow2 (a : Band) := prod a a
def complement (a : Band) := minus (pt 1) a
def gapRange (b : Box) :=
  let t := ratio b.p b.f
  prod b.p (complement (ratio (prod (complement b.d) (complement t))
    (plus (pt 1) (prod b.d t))))
def bandA (b : Box) := trim (per (plus b.f (gapRange b)) 2) lengths
def bandB (b : Box) := trim (per (minus b.f (gapRange b)) 2) lengths
def bandK (b : Box) := prod (prod (bandB b) b.d) b.p
def bandZ (b : Box) := trim
  (ratio (plus (plus (pow2 b.f) (times 2 (prod b.f (prod b.d b.p)))) (pow2 b.p))
    (times 4 (rad b))) ⟨0,333333334⟩
def bandM (b : Box) := trim (per (minus (minus ref b.f) b.d) 4) lengths
def bandD (b : Box) := prod (complement (pow2 (ratio (gapRange b) b.f))) (bandZ b)
def refineFrac (b : Box) (a : Band) := ratio (bandD b) (minus (pt 2) a)
def bandH (b : Box) := refineFrac b (refineFrac b (refineFrac b ⟨0,200000000⟩))
def bandG (b : Box) := prod b.f (complement (bandH b))
def bandDelta (b : Box) := prod b.f (bandH b)

theorem tick : val 1 ≤ 1 / 1000 := by norm_num [val, scale]

theorem two_in : In 2 (pt 2) := by simpa using in_pt 2

theorem ref_in : In benchmark ref := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_nonneg (3 : ℝ)
  norm_num [benchmark, In, val, ref, scale]
  constructor <;> nlinarith

theorem floor_in : In (77 / 1000) floorLen := by norm_num [In, val, floorLen, scale]

theorem lengths_in {x : ℝ} (h : 77 / 1000 < x ∧ x < 47 / 100) : In x lengths := by
  norm_num [In, val, lengths, scale]
  constructor <;> linarith

variable {a : Band} {x : ℝ}
theorem In.twice (ha : In x a) : In (2 * x) (times 2 a) := by simpa using ha.smul 2
theorem In.four (ha : In x a) : In (4 * x) (times 4 a) := by simpa using ha.smul 4
theorem In.half (ha : In x a) : In (x / 2) (Boxes.per a 2) := by simpa using ha.per 2 (by decide)
theorem In.quarter (ha : In x a) : In (x / 4) (Boxes.per a 4) := by simpa using ha.per 4 (by decide)
theorem In.comp (ha : In x a) (hx : x ≤ 1) : In (1 - x) (complement a) :=
  one_in.sub ha hx

variable {b : Box} {s : Parameters}

theorem gap_in (h : Shape s) (i : Fits b s) : In (gap s) (gapRange b) := by
  have hf : 0 < s.f := by linarith [h.f]
  have hu := i.p.div i.f (by linarith [h.f,tick])
  have hz := (i.d.comp (by linarith [h.du])).mul
    (hu.comp ((div_le_one hf).mpr h.pf.le))
  have hm := i.d.mul hu
  have hn := hz.div (one_in.add hm) (by linarith [tick,hm.nn])
  have he := h.gap_formula
  have hp : 0 ≤ 1 - (1 - s.d) * (1 - s.p / s.f) / (1 + s.d * (s.p / s.f)) := by
    apply nonneg_of_mul_nonneg_right _ h.p
    rw [← he]
    exact h.q
  rw [he]
  exact i.p.mul (hn.comp (sub_nonneg.mp hp))

theorem a_in (h : Shape s) (i : Fits b s) : In s.a (bandA b) := by
  have ha := (i.f.add (gap_in h i)).half
  rw [show (s.f + gap s) / 2 = s.a by unfold Parameters.f gap; ring] at ha
  exact ha.trim (lengths_in (h.hd.lengths _ (by simp)))

theorem b_in (h : Shape s) (i : Fits b s) : In s.b (bandB b) := by
  have hb := (i.f.sub (gap_in h i) (h.qp.trans h.pf.le)).half
  rw [show (s.f - gap s) / 2 = s.b by unfold Parameters.f gap; ring] at hb
  exact hb.trim (lengths_in (h.hd.lengths _ (by simp)))

theorem k_in (h : Shape s) (i : Fits b s) : In s.k (bandK b) := by
  rw [h.hd.price]
  exact ((b_in h i).mul i.d).mul i.p

theorem z_in (h : Shape s) (i : Fits b s) : In s.zeta (bandZ b) := by
  have ht : In s.zeta ⟨0,333333334⟩ := by
    norm_num [In, val, scale]
    constructor <;> linarith [h.z,h.zu]
  refine In.trim ?_ ht
  rw [h.zeta_formula]
  exact ((i.f.square.add (i.f.mul (i.d.mul i.p)).twice).add i.p.square).div
    (rad_in i h.hd).four (by linarith [h.r,tick])

theorem mean_in (h : Shape s) (i : Fits b s) : In s.mean (bandM b) := by
  have hf := h.hd.pair.2
  have hd := h.du
  exact (((ref_in.sub i.f (by linarith [benchmark_lower])).sub i.d
    (by linarith [benchmark_lower])).quarter).trim (lengths_in (s.mean_box h.hd))

theorem discr_in (h : Shape s) (i : Fits b s) : In (discr s) (bandD b) := by
  have hf : 0 < s.f := by linarith [h.f]
  have ht := (gap_in h i).div i.f (by linarith [tick,h.f])
  have hu : gap s / s.f ≤ 1 := (div_le_one hf).mpr (h.qp.trans h.pf.le)
  exact (ht.square.comp (by nlinarith [ht.nn])).mul (z_in h i)

theorem refine_in (h : Shape s) (i : Fits b s) (hx : In (frac s) a) :
    In (frac s) (refineFrac b a) := by
  rw [h.frac_eq]
  exact (discr_in h i).div (two_in.sub hx (by linarith [h.frac_bounds.2]))
    (by linarith [tick,h.frac_bounds.2])

theorem frac_in (h : Shape s) (i : Fits b s) : In (frac s) (bandH b) := by
  apply refine_in h i
  apply refine_in h i
  apply refine_in h i
  norm_num [In, val, scale]
  exact h.frac_bounds

theorem delta_in (h : Shape s) (i : Fits b s) : In s.delta (bandDelta b) := by
  have he := i.f.mul (frac_in h i)
  rwa [frac, mul_div_cancel₀ _ (show s.f ≠ 0 by linarith [h.f])] at he

theorem g_in (h : Shape s) (i : Fits b s) : In s.g (bandG b) := by
  have he := i.f.mul ((frac_in h i).comp (by linarith [h.frac_bounds.2]))
  rwa [mul_sub, mul_one, frac, mul_div_cancel₀ _ (show s.f ≠ 0 by linarith [h.f]),
    Parameters.delta, sub_sub_cancel] at he

end QubitSettings.Seven.Census.Thirteen.A4.Boxes
