import QubitMeasurements.Seven.RectangleCircle

/-! Bounds for the three coefficients of the root comparison. Test the lower endpoints of all divisors explicitly. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

open A4.Boxes

variable {s : State} {c : Cell} {e : Evidence}

def Cell.offset (c : Cell) := ratio (prod c.J c.a) c.W
def Cell.rate (c : Cell) (e : Evidence) := ratio (prod c.J e.t) (prod c.M c.W)
def Cell.path (c : Cell) (e : Evidence) := ratio (prod (c.h e) c.q) (prod e.t e.z)
def divisionsOK (c : Cell) (e : Evidence) : Bool :=
  decide (0 < c.W.lo ∧ 0 < (prod c.M c.W).lo ∧ 0 < (prod e.t e.z).lo)

structure Prices (c : Cell) (e : Evidence) (s : State) : Prop where
  cover : Covers c s
  J : In s.J c.J
  t : In (splitMass s.w) e.t
  h : In (s.w 6) (c.h e)
  offset : In s.offset c.offset
  rate : In s.rate (c.rate e)
  path : In s.path (c.path e)

theorem Covers.prices (hc : Covers c s) (h : BasisData s) (ok : radialOK c e = true)
    (od : divisionsOK c e = true) : Prices c e s := by
  unfold divisionsOK at od
  obtain ⟨d1,d2,d3⟩ := of_decide_eq_true od
  have hj := hc.J h.rank
  have ht := hc.mass h ok
  have hz := hc.small h ok
  have hh : In (s.w 6) (c.h e) := by
    have ha : alpha s.w ≤ splitMass s.w := le_add_of_nonneg_right h.h.le
    have he := ht.sub hc.a ha
    rw [show splitMass s.w-alpha s.w = s.w 6 by unfold splitMass alpha; ring] at he
    exact he
  exact ⟨hc,hj,ht,hh,(hj.mul hc.a).div hc.W (band_pos hc.W d1),
    (hj.mul ht).div (hc.M.mul hc.W) (band_pos (hc.M.mul hc.W) d2),
    (hh.mul hc.q).div (ht.mul hz) (band_pos (ht.mul hz) d3)⟩

def Cell.common (c : Cell) := prod (prod c.q c.M) c.J
def Cell.proj (c : Cell) (e : Evidence) (n : ℕ) :=
  plus c.offset (prod (c.rate e) (tickBand n))
def Cell.pos (c : Cell) (e : Evidence) (n : ℕ) : Band :=
  let v := tickBand n
  let u := prod (c.path e) v
  let i := c.proj e n
  plus (plus (plus (prod (prod c.M c.J) (prod u u))
      (prod (prod c.q c.J) (prod v v))) (prod (prod c.q c.M) (prod i i)))
    (prod c.common (plus v u))
def Cell.neg (c : Cell) (e : Evidence) (n : ℕ) :=
  prod c.common (c.proj e n)
def signsOK (c : Cell) (e : Evidence) : Bool :=
  decide ((c.pos e e.u).hi ≤ (c.neg e e.u).lo ∧ (c.neg e e.v).hi ≤ (c.pos e e.v).lo)

theorem Prices.evaluate (p : Prices c e s) (n : ℕ) :
    ∃ a b, In a (c.pos e n) ∧ In b (c.neg e n) ∧ s.eval (val n) = a-b := by
  have v := tick_in n
  have u := p.path.mul v
  have i := p.offset.add (p.rate.mul v)
  have q := p.cover.q
  have m := p.cover.M
  have r := (q.mul m).mul p.J
  refine ⟨_,_,((((m.mul p.J).mul u.square).add
    ((q.mul p.J).mul v.square)).add ((q.mul m).mul i.square)).add
    (r.mul (v.add u)),r.mul i,?_⟩
  unfold State.eval curve
  ring

theorem Prices.enclose (p : Prices c e s) (ok : signsOK c e = true) :
    Encloses s (val e.u) (val e.v) := by
  unfold signsOK at ok
  obtain ⟨hl,hr⟩ := of_decide_eq_true ok
  obtain ⟨_,_,a,b,he⟩ := p.evaluate e.u
  obtain ⟨_,_,d,f,hf⟩ := p.evaluate e.v
  exact ⟨val_nn _,val_nn _,he.trans_le (sub_nonpos.mpr (band_order a b hl)),
    hf.symm ▸ sub_nonneg.mpr (band_order f d hr)⟩

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
