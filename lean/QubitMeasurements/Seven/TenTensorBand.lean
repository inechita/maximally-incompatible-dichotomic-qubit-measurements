import QubitMeasurements.Seven.TenCharge
import QubitMeasurements.Seven.TenJTable

namespace QubitSettings.Seven.Census.Deletion.Ten.Tensor
open Hexagon.Joint Hexagon.Joint.FlowCube
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

def band (c : Box) (l h : Form) (d : ℕ) : Bool :=
  let q := charge (axis dk c.k c.K) (axis dr c.r c.R) (axis dw c.w c.W) ((Form.n d).div 1000)
  five (q l) (q ((((Form.n 3).mul l).add h).div 4)) (q ((l.add h).div 2))
    (q ((l.add ((Form.n 3).mul h)).div 4)) (q h)

theorem band_sound {c : Box} {k r w a b : ℝ} {l h : Form} {d : ℕ}
    (hh : c.InBox k r w) (hl : ∀ p : P, Rep p l a) (hu : ∀ p : P, Rep p h b)
    (hp : 0 < d) (ok : band c l h d = true) :
    Strip a b k r (r+w*(1-r)) w (d/1000) := by
  obtain ⟨p,hk,hr,hw⟩ := chart hh
  have hd : Rep p ((Form.n d).div 1000) (d/1000) := by
    simpa only [Nat.cast_ofNat] using (nat p d).div 1000 (by decide)
  have q := fun {v : Form} {V : ℝ} (hv : Rep p v V) => charge_rep hk hr hw hd hv
  refine ⟨by positivity,?_⟩
  simpa only [Nat.cast_ofNat] using five_sound (q (hl p))
    (q ((((nat p 3).mul (hl p)).add (hu p)).div 4 (by decide)))
    (q (((hl p).add (hu p)).div 2 (by decide)))
    (q (((hl p).add ((nat p 3).mul (hu p))).div 4 (by decide)))
    (q (hu p)) ok

def test (c : Box) (x y z : ℕ) :=
  band c ((Form.n 77).div 1000) ((Form.n 3).div 10) x &&
  band c ((Form.n 3).div 10) ((Form.n 7).div 20) y &&
  band c ((Form.n 7).div 20) ((Form.n 2).div 5) z

theorem test_sound {c : Box} {x y z : ℕ} (g : Plan.ok c (.pay x y z) = true)
    (h : test c x y z = true) : Plan.SignsOn c (.pay x y z) := by
  simp only [test,Bool.and_eq_true] at h
  simp only [Plan.ok,decide_eq_true_eq] at g
  rw [Plan.SignsOn]
  intro k r w hbox
  unfold Plan.Prices
  have f (n d : ℕ) (hp : 0 < d) (p : P) := (nat p n).div d hp
  simpa only [Nat.cast_ofNat] using And.intro
    (band_sound hbox (f 77 1000 (by decide)) (f 3 10 (by decide)) g.1 h.1.1)
    (And.intro (band_sound hbox (f 3 10 (by decide)) (f 7 20 (by decide)) g.2.1 h.1.2)
      (band_sound hbox (f 7 20 (by decide)) (f 2 5 (by decide)) g.2.2 h.2))

def verify (c : Box) : Plan → Bool
  | .cut => true
  | .pay x y z => test c x y z
  | .join j a b => verify (c.halve j).1 a && verify (c.halve j).2 b

theorem verify_sound {c : Box} {t : Plan} (g : t.ok c = true) (h : verify c t = true) :
    t.SignsOn c := by
  induction t generalizing c with
  | cut => simp [Plan.SignsOn]
  | pay x y z => exact test_sound g h
  | join j a b ha hb =>
    simp only [Plan.ok,Bool.and_eq_true] at g
    simp only [verify,Bool.and_eq_true] at h
    rw [Plan.SignsOn]
    exact ⟨ha g.1 h.1,hb g.2 h.2⟩

theorem uniform (h : verify Plan.start Plan.table = true) : Plan.Residual :=
  verify_sound Plan.pruned h

end QubitSettings.Seven.Census.Deletion.Ten.Tensor
