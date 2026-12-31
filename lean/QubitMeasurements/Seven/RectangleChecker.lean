import QubitMeasurements.Seven.RectangleCaps

/-! Soundness of the certificate on the entire closed cell. Upper caps are verified by directed multiplication. The total uses integer arithmetic and no square root approximation. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

open A4.Boxes

variable {s : State} {c : Cell} {e : Evidence}

def lowSquare (k : ℕ) := (prod (tickBand k) (tickBand k)).lo

def capsOK (c : Cell) (e : Evidence) : Bool :=
  decide (0 < (c.den e).lo ∧ (c.A e).hi ≤ lowSquare e.capA ∧
    (c.E e e.u).hi ≤ lowSquare e.capE ∧ (minus c.W e.t).hi ≤ lowSquare e.capC ∧
    (plus c.q c.M).hi ≤ lowSquare e.capR ∧
    2*(e.capA+c.b.hi+e.capE+e.capC)+3*e.capR ≤ 3818000000)

def accepts (c : Cell) (e : Evidence) : Bool :=
  radialOK c e && divisionsOK c e && signsOK c e && capsOK c e

theorem sqrt_cap {x : ℝ} {a : Band} {k : ℕ} (hx : In x a) (hk : a.hi ≤ lowSquare k) :
    Real.sqrt x ≤ val k := by
  have ht : x ≤ val k ^ 2 := band_order hx (tick_in k).square hk
  exact (Real.sqrt_le_sqrt ht).trans_eq (Real.sqrt_sq (val_nn _))

theorem Prices.cap (p : Prices c e s) (hw : Weak s) (hr : RankData s)
    (hs : signsOK c e = true) (ok : capsOK c e = true) :
    s.upper (val e.u) (val e.v) ≤ 1909/1000 := by
  unfold capsOK at ok
  obtain ⟨hd,ha,he,hc,hrd,hb⟩ := of_decide_eq_true ok
  have h1 := sqrt_cap (p.A hw hr hs hd) ha
  have h2 := sqrt_cap (p.E hw hr hs) he
  have h3 := sqrt_cap (p.C hw) hc
  have h4 := sqrt_cap (p.cover.q.add p.cover.M) hrd
  have total := val_le.mpr hb
  rw [val_add,val_mul,val_mul,val_add,val_add,val_add] at total
  have ht : val 3818000000 = 3818/1000 := by norm_num [val,scale]
  rw [ht,Nat.cast_ofNat,Nat.cast_ofNat] at total
  unfold State.upper State.radius
  linarith only [h1,h2,h3,h4,p.cover.b.2,total]

theorem checked_bound (ok : accepts c e = true) (hc : Covers c s)
    (hw : Weak s) (hr : RankData s) : s.score ≤ 1909/1000 := by
  simp only [accepts,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := ok
  have hp := hc.prices (hw.basis hr) h1 h2
  exact ((hp.enclose h3).score hw hr).trans (hp.cap hw hr h3 h4)

theorem rate_lt : (1909:ℝ)/1000 < benchmark := by
  unfold benchmark
  linarith only [sqrt_lower]

theorem excludes_cell (ok : accepts c e = true) (hc : Covers c s)
    (hw : Weak s) (hr : RankData s) (hb : Budget s) : False :=
  rate_lt.not_ge (hb.score.trans (checked_bound ok hc hw hr))

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
