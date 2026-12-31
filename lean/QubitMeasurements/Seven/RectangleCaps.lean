import QubitMeasurements.Seven.RectanglePrices

/-! The second length is clipped only when forming a proven nonnegative lower bound on H. All comparisons are weak, including ties at the enclosed root. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

open A4.Boxes

variable {s : State} {c : Cell} {e : Evidence}

def Cell.E (c : Cell) (e : Evidence) (n : ℕ) :=
  minus (plus c.J c.a) (plus (plus (plus c.W c.offset) (c.h e))
    (prod (plus (plus (pt 1) (c.path e)) (c.rate e)) (tickBand n)))

def Cell.H (c : Cell) (e : Evidence) :=
  plus (plus c.q (c.E e e.v)) (times 2 (prod (c.path e) (tickBand e.u)))
def Cell.den (c : Cell) (e : Evidence) := prod (c.H e) (prod c.b c.b)
def Cell.A (c : Cell) (e : Evidence) :=
  let k := minus (tickBand e.v) c.a
  plus (plus (prod c.b c.b) (times 2 k)) (ratio (prod k k) (c.den e))

theorem Prices.clip (p : Prices c e s) (n : ℕ) :
    In (max 0 (s.second (val n))) (c.E e n) := by
  have ht := band_clip (p.J.add p.cover.a)
    (((p.cover.W.add p.offset).add p.h).add (((band_one.add p.path).add p.rate).mul (tick_in n)))
  have eq : s.second (val n) = s.J+alpha s.w -
      (s.W+s.offset+s.w 6+(1+s.path+s.rate)*val n) := by unfold State.second; ring
  rw [eq]
  exact ht

theorem Prices.floor (p : Prices c e s) :
    In (s.floorH (val e.u) (val e.v)) (c.H e) := by
  have ht := (p.cover.q.add (p.clip e.v)).add (band_twice (p.path.mul (tick_in e.u)))
  unfold State.floorH
  rwa [mul_assoc]

theorem Prices.A (p : Prices c e s) (hw : Weak s) (hr : RankData s)
    (ok : signsOK c e = true) (hd : 0 < (c.den e).lo) :
    In (s.maxA (val e.u) (val e.v)) (c.A e) := by
  have hv := ((p.enclose ok).bounds hr).2
  have ha : alpha s.w ≤ val e.v := (le_add_of_nonneg_right hw.strict.1.le).trans hv
  have hk := (tick_in e.v).sub p.cover.a ha
  have hh := p.floor.mul p.cover.b.square
  exact (p.cover.b.square.add (band_twice hk)).add (hk.square.div hh (band_pos hh hd))

theorem Prices.E (p : Prices c e s) (hw : Weak s) (hr : RankData s)
    (ok : signsOK c e = true) :
    In (s.second (val e.u)) (c.E e e.u) := by
  have h := p.enclose ok
  have hp := hw.lengths.2.2.2.1.trans (hw.second_bound hr h.left h.lower)
  simpa only [max_eq_right hp] using p.clip e.u

theorem Prices.C (p : Prices c e s) (hw : Weak s) : In s.C (minus c.W e.t) := by
  have he : splitMass s.w ≤ s.W := le_add_of_nonneg_left hw.lengths.2.2.2.2.1
  have h := p.cover.W.sub p.t he
  rwa [State.W,add_sub_cancel_right] at h

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
