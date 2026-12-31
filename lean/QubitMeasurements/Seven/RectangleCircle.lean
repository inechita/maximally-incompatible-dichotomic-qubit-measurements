import QubitMeasurements.Seven.RectangleGrid

/-! Recover the two positive auxiliary roots by monotonicity on the nonnegative half-line. Neither inversion uses a floating-point square root. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

open A4.Boxes

variable {s : State} {c : Cell} {e : Evidence}

def Cell.J (c : Cell) := minus (pt 1) (plus c.q c.M)
def Cell.circ (c : Cell) := prod (prod c.M c.W) (minus c.J c.W)
def Cell.tc (c : Cell) (n : ℕ) := prod c.J (prod (tickBand n) (plus (tickBand n) c.M))
def Cell.h (c : Cell) (e : Evidence) := minus e.t c.a
def Cell.mix (c : Cell) (e : Evidence) := prod (prod (prod c.a (c.h e)) c.q) c.M
def Cell.zc (c : Cell) (e : Evidence) (n : ℕ) :=
  prod (prod (prod e.t e.t) (tickBand n)) (plus c.q (tickBand n))

def radialOK (c : Cell) (e : Evidence) : Bool :=
  decide ((c.tc e.t.lo).hi ≤ c.circ.lo ∧ c.circ.hi ≤ (c.tc e.t.hi).lo ∧
    (c.zc e e.z.lo).hi ≤ (c.mix e).lo ∧ (c.mix e).hi ≤ (c.zc e e.z.hi).lo)

theorem Covers.J (hc : Covers c s) (hr : RankData s) : In s.J c.J := by
  have hh := hr.domain.2.1
  unfold State.J at hh
  rw [State.J,sub_sub]
  exact band_one.sub (hc.q.add hc.M) (by linarith only [hh])

theorem Covers.mass (hc : Covers c s) (h : BasisData s) (ok : radialOK c e = true) :
    In (splitMass s.w) e.t := by
  unfold radialOK at ok
  obtain ⟨lo,hi,_⟩ := of_decide_eq_true ok
  have hj := hc.J h.rank
  have hh := (hc.M.mul hc.W).mul (hj.sub hc.W h.rank.domain.2.2.2.le)
  have ht (n : ℕ) : In (s.J*(val n*(val n+s.M))) (c.tc n) :=
    hj.mul ((tick_in n).mul ((tick_in n).add hc.M))
  refine enclose_increasing (fun x => s.J*(x*(x+s.M)))
    (fun _ _ => growth h.rank.domain.2.1 h.rank.domain.1) h.mass.le ?_
    (band_order (ht _) hh lo) (band_order hh (ht _) hi)
  linarith only [h.rank.circle]

theorem Covers.small (hc : Covers c s) (h : BasisData s) (ok : radialOK c e = true) :
    In (s.w 3) e.z := by
  have ht := hc.mass h ok
  have hh : In (s.w 6) (c.h e) := by
    have ha : alpha s.w ≤ splitMass s.w := le_add_of_nonneg_right h.h.le
    have he := ht.sub hc.a ha
    rw [show splitMass s.w-alpha s.w = s.w 6 by unfold splitMass alpha; ring] at he
    exact he
  unfold radialOK at ok
  obtain ⟨_,_,lo,hi⟩ := of_decide_eq_true ok
  have hm := ((hc.a.mul hh).mul hc.q).mul hc.M
  have hs (n : ℕ) : In (splitMass s.w^2 * (val n * (val n+s.q))) (c.zc e n) := by
    rw [add_comm (val n),← mul_assoc]
    exact (ht.square.mul (tick_in n)).mul (hc.q.add (tick_in n))
  refine enclose_increasing (fun x => splitMass s.w^2*(x*(x+s.q)))
    (fun _ _ => growth (pow_pos h.mass 2) h.q) h.z.le ?_
    (band_order (hs _) hm lo) (band_order hm (hs _) hi)
  linarith only [h.rank.split]

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
