import QubitMeasurements.Seven.TenAxisCut
import QubitMeasurements.Seven.TenJChart
import QubitMeasurements.Seven.TenJSign

/-! Four independent real parameters for all flow charts. Axial and
merged radii are positive roots. The strict pivot sign eliminates the
spurious branch created by squaring the bound on the marked transverse
component. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint

noncomputable section
open Compression
set_option maxHeartbeats 3200000
variable {a K z s L : ℝ}

theorem pivot {p : Pair a K z} (h : Selected p s)
    (ha : 0 < a) (hc : K^2+a^2 = 1) (hv : 0 < p.v) :
    s < 1 ∧ a^2 < (a^2+z^2)*(1-s)^2 := by
  have hp : 0 < p.cross := mul_pos (mul_pos (by norm_num) p.αpos) p.βpos
  have hs : s < 1 := by
    apply sub_pos.mp
    exact pos_of_mul_pos_right ((add_pos (mul_pos ha p.qpos) hv).trans_eq h.dot) hp.le
  refine ⟨hs,?_⟩
  have he : p.cross^2*(K^2-z^2) =
      (a*p.q+p.v)^2*(K^2-z^2)+z^2*(p.q^2*(K^2-z^2)+p.v^2) := by
    unfold Pair.cross
    linarith only [p.projection]
  have hm : a^2*(p.q^2*(K^2-z^2)+p.v^2) < (a*p.q+p.v)^2*(K^2-z^2) := by
    linarith only [mul_pos (mul_pos ha hv) (h.orientation ha hc),
      mul_pos (mul_pos (mul_pos ha p.qpos) hv) p.cpos,
      mul_pos (sq_pos_of_pos hv) p.cpos]
  rw [h.dot] at he hm
  apply lt_of_mul_lt_mul_left _ (mul_pos (sq_pos_of_pos hp) p.cpos).le
  linarith only [mul_lt_mul_of_pos_left hm (sq_pos_of_pos p.gpos),
    congrArg (fun v => a^2*v) he]

structure Domain (a K z A b s : ℝ) : Prop where
  axis : 77/1000 < a
  high : a < 435/1000*K
  radius : 22/25 < K
  circle : K^2 + a^2 = 1
  left : 77/1000 < A
  right : b < 47/100
  order : A < b
  lower : 293/1000 < A+b
  upper : A+b < 4/5
  floorZ : 5/19 < z
  charge : 10389/10000*z < A+b
  length : z^2 = (A+b)^2-(2*A*b)*s
  floorS : 146/1000 < s
  minor : 2*b^2 ≤ s
  sign : s < 1
  cap : a^2 < (a^2+z^2)*(1-s)^2
  disc : 0 < 2*s-s^2-z^2

theorem domain (e : Flow L) (w : Window e.toFrame) (hl : benchmark ≤ L) :
    Domain e.a e.K e.z e.marked.α e.marked.β (e.marked.β*e.ξ) := by
  obtain ⟨_,hm,_⟩ := w.charge
  have hz := (w.floors hl).2.1
  have hc := e.circle
  have hh := Envelope.axis_bound w hl
  have hk : 22/25 < e.K := by nlinarith only [e.Kpos,e.apos,w.axis.2,hc]
  obtain ⟨hs,he⟩ := pivot e.select e.apos hc e.tilt
  have hn := mul_le_mul_of_nonneg_left e.lower e.marked.βpos.le
  have ht : 2*e.marked.β^2 ≤ e.marked.β*e.ξ := by linarith only [hn]
  refine ⟨w.axis.1,hh,hk,hc,w.marked.1.1,w.marked.2.1.2,e.order,w.marked.2.2.1,
    w.marked.2.2.2,hz,hm,e.j_length,?_,ht,hs,he,(e.select.root e.apos hc).1⟩
  have hc' := pow_lt_pow_left₀ hm (mul_nonneg (by norm_num) e.marked.gpos.le)
    (by decide : (2 : ℕ) ≠ 0)
  have hp : 0 < e.marked.cross := mul_pos (mul_pos (by norm_num) e.marked.αpos) e.marked.βpos
  apply lt_of_mul_lt_mul_left _ hp.le
  have hq : 2*e.marked.cross ≤ e.marked.cost^2 := by
    unfold Pair.cross Pair.cost
    linarith only [sq_nonneg (e.marked.α-e.marked.β)]
  linarith only [hq,hc',e.j_length,hp]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
