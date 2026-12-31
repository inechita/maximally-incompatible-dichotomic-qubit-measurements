import QubitMeasurements.Seven.TenFlowFloor
import QubitMeasurements.Seven.TenFlowPlacement
import QubitMeasurements.Seven.TenHexLoss

/-! A single sign comparison for the two possible left-pair estimates.
Deletion separates the price from zero before either squaring. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Thirteen.A4 (benchmark_lower)
noncomputable section
set_option maxHeartbeats 2200000

def payment (a K g q v Y : ℝ) :=
  (K^2-g^2)*(Y^2-g^2)*(Y^2-g^2+2*(a*q+v))-g^2*((K^2-g^2)*q^2+v^2)

variable {a K g L : ℝ}

theorem Pair.payment_sign (p : Pair a K g) (ha : 0 < a) {Y : ℝ} (hy : g < Y) :
    (0 < payment a K g p.q p.v Y ↔ p.cost < Y) ∧
    (0 = payment a K g p.q p.v Y ↔ p.cost = Y) ∧
    (0 ≤ payment a K g p.q p.v Y ↔ p.cost ≤ Y) := by
  have hp := p.gpos.trans hy
  have hc : 0 < p.cost := add_pos p.αpos p.βpos
  have hh := sub_pos.mpr (pow_lt_pow_left₀ hy p.gpos.le (by decide : (2 : ℕ) ≠ 0))
  let d := (K^2-g^2)*(Y+p.cost)*(Y^2-g^2+p.gain+2*(a*p.q+p.v))
  have hd : 0 < d := by
    have hv := add_pos_of_pos_of_nonneg (mul_pos ha p.qpos) p.vnonneg
    exact mul_pos (mul_pos p.cpos (add_pos hp hc))
      (add_pos (add_pos hh (p.positive ha)) (by positivity))
  have he : payment a K g p.q p.v Y = (Y-p.cost)*d := by
    have e := p.quadratic
    unfold payment d
    unfold Pair.gain at e ⊢
    linear_combination e
  rw [he, mul_pos_iff_of_pos_right hd,mul_nonneg_iff_of_pos_right hd,
    sub_pos,sub_nonneg]
  refine ⟨Iff.rfl,?_,Iff.rfl⟩
  rw [eq_comm (a := (0 : ℝ)),mul_eq_zero,or_iff_left hd.ne',sub_eq_zero,eq_comm (a := Y)]

def offer (s : Frame L) (w : ℝ) := w-s.a-s.marked.cost-s.right.cost

theorem Window.offer_room {s : Frame L} (h : Window s) :
    s.g+13/1000 < offer s benchmark := by
  have e := h.merged.left.2
  rw [show L-s.left.cost+s.g = s.a+s.g+s.marked.cost+s.right.cost by linarith only [s.score]] at e
  unfold Frame.squares Pair.cost at e
  unfold offer Pair.cost
  let t : ℝ := 1897/6000
  have a := sq_nonneg (s.a-t)
  have b := sq_nonneg (s.g-t)
  have c := sq_nonneg (s.marked.α-t)
  have d := sq_nonneg (s.marked.β-t)
  have f := sq_nonneg (s.right.α-t)
  have i := sq_nonneg (s.right.β-t)
  have j := sq_nonneg (s.a+s.g+s.marked.α+s.marked.β+s.right.α+s.right.β-6*t)
  unfold t at a b c d f i j
  linarith only [benchmark_lower,e,a,b,c,d,f,i,j]

def Frame.invoice (s : Frame L) (w : ℝ) :=
  payment s.a s.K s.g s.left.q s.left.v (offer s w)

theorem Window.comparison {s : Frame L} (h : Window s) {w : ℝ} (hw : benchmark ≤ w) :
    (0 < s.invoice w ↔ L < w) ∧ (0 = s.invoice w ↔ L = w) ∧
      (0 ≤ s.invoice w ↔ L ≤ w) := by
  have ht := h.offer_room
  have hy : s.g < offer s w := by unfold offer at *; linarith only [ht,hw]
  obtain ⟨hi,hj,hk⟩ := s.left.payment_sign s.apos hy
  unfold Frame.invoice
  rw [hi,hj,hk]
  unfold offer
  exact ⟨by constructor <;> intro h' <;> linarith only [h',s.score],
    by constructor <;> intro h' <;> linarith only [h',s.score],
    by constructor <;> intro h' <;> linarith only [h',s.score]⟩

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
