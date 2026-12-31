import QubitMeasurements.Seven.RectangleHull

/-! Five closed input intervals and independent evidence for the two auxiliary lengths, the root bracket, and the final four square roots. All integer endpoints use scale 10⁹. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

open A4.Boxes

structure Cell where
  q : Band
  M : Band
  W : Band
  a : Band
  b : Band

structure Evidence where
  t : Band
  z : Band
  u : ℕ
  v : ℕ
  capA : ℕ
  capE : ℕ
  capC : ℕ
  capR : ℕ

structure Covers (c : Cell) (s : State) : Prop where
  q : In s.q c.q
  M : In s.M c.M
  W : In s.W c.W
  a : In (alpha s.w) c.a
  b : In s.b c.b

def tickBand (n : ℕ) : Band := ⟨n,n⟩

theorem tick_in (n : ℕ) : In (val n) (tickBand n) := ⟨le_rfl,le_rfl⟩

theorem band_order {x y : ℝ} {a b : Band} (ha : In x a) (hb : In y b)
    (he : a.hi ≤ b.lo) : x ≤ y :=
  ha.2.trans ((val_le.mpr he).trans hb.1)

theorem band_pos {x : ℝ} {a : Band} (ha : In x a) (he : 0 < a.lo) :
    val 1 ≤ x := (val_le.mpr he).trans ha.1

theorem band_clip {x y : ℝ} {a b : Band} (ha : In x a) (hb : In y b) :
    In (max 0 (x-y)) (minus a b) := by
  simp only [In,minus,val_sub]
  rw [max_comm 0]
  exact ⟨max_le_max (sub_le_sub ha.1 hb.2) le_rfl,
    max_le_max (sub_le_sub ha.2 hb.1) le_rfl⟩

theorem band_one : In 1 (pt 1) := by simpa using in_pt 1

theorem band_twice {x : ℝ} {a : Band} (h : In x a) :
    In (2*x) (times 2 a) := by simpa using h.smul 2

theorem enclose_increasing {a : Band} {x t : ℝ} (f : ℝ → ℝ)
    (hm : ∀ u v, 0 ≤ u → u < v → f u < f v)
    (hx : 0 ≤ x) (he : f x = t)
    (hl : f (val a.lo) ≤ t) (hr : t ≤ f (val a.hi)) : In x a := by
  rw [← he] at hl hr
  exact ⟨le_of_not_gt fun hn => hl.not_gt (hm _ _ hx hn),
    le_of_not_gt fun hn => hr.not_gt (hm _ _ (val_nn _) hn)⟩

theorem growth {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u)
    (h : u < v) : a*(u*(u+b)) < a*(v*(v+b)) := by
  apply mul_lt_mul_of_pos_left _ ha
  exact mul_lt_mul h (add_le_add h.le le_rfl) (add_pos_of_nonneg_of_pos hu hb) (hu.trans h.le)

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
