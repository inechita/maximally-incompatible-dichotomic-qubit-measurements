import QubitMeasurements.Seven.TenHexCut

/-! Eliminate the balanced price in the signed 748 frame. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement
set_option maxHeartbeats 2600000
variable {L : ℝ}

theorem squeeze {g z h K d V : ℝ}
    (hg : 0 < g) (hz : 0 < z) (hh : 0 < h) (hk : 0 < K)
    (hu : K ≤ 1) (hp : K*(g^2+z^2+h^2-K^2)+2*g*z*h = 0)
    (hd : 0 < d) (hv : 7*V ≤ 5*d*z^2) (hs : g*z*d < h*K*V) :
    g < 5/19 := by
  have hn : 7*g < 5*z*h := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hz hd).le
    linarith only [hs,mul_le_mul_of_nonneg_left hv (mul_pos hh hk).le,
      mul_le_mul_of_nonneg_right hu (mul_pos (mul_pos hh hd) (sq_pos_of_pos hz)).le]
  have he : g^2+z^2+h^2+2*g*z*h ≤ 1 := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hp,mul_le_mul_of_nonneg_right hu (mul_pos (mul_pos hg hz) hh).le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le hu 2) hk.le]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ g+1 by positivity)
  linarith only [he,sq_nonneg (z-h),mul_lt_mul_of_pos_right hn (show 0 < g+1 by positivity)]

theorem Coupled.unpayable (b : Coupled L) (hw : Window b.toFrame)
    (hb : Balanced b.toFrame) (hl : benchmark ≤ L) : False := by
  have ha := b.marked.αpos
  have hβ := b.marked.βpos
  have hf : 0 < b.marked.cost := add_pos ha hβ
  have hd := sub_pos.mpr b.above
  have hg := b.left.gpos
  have hz := b.marked.gpos
  have hh := b.right.gpos
  have hk := b.Kpos
  obtain ⟨hu,hs⟩ := chord_bound hf b.above hw.marked.2.2.2 b.right.αpos hw.right.1.2
    (hw.supports hl).1 b.bound b.chord
  have ht := second_payment ha hβ b.above hu b.low b.bound
  have hc : 7*b.marked.cost^2 ≤ 10*b.z^2 := by
    have ht' := mul_lt_mul_of_pos_left hs (mul_pos ha hβ)
    have hp := b.price
    unfold Pair.cost at hp ⊢
    linarith only [ht',hp,sq_nonneg (b.marked.α-b.marked.β)]
  have hv : 7*(b.marked.β*(b.s-b.ξ*b.marked.β)) ≤ 5*(b.ξ-b.marked.cost)*b.z^2 := by
    change 2*_ ≤ (b.ξ-b.marked.cost)*b.marked.cost^2 at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hc hd.le]
  have hu' : b.K ≤ 1 :=
    le_of_sq_le_sq (by linarith only [b.circle,sq_nonneg b.a]) zero_le_one
  apply (hw.above_cut hl b.regular).not_gt
  refine squeeze hg hz hh hk hu' b.plane hd hv ?_
  have hpay := b.toLoose.law
  have hm := mul_pos hpay.multiplier hpay.outer
  rw [hpay.equation] at hm
  have hn : 0 < b.marked.cost*b.marked.q-2*b.marked.α*b.marked.β*b.ξ*(b.a+b.marked.q) :=
    pos_of_mul_pos_right hm hd.le
  have hc' := b.right.cpos
  have h₁ := mul_pos (mul_pos (mul_pos hc' hg) hz) (mul_pos b.apos hn)
  have h₂ := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ha hβ) hk) hg)
    (add_pos (mul_pos hh hg) (mul_pos hk hz))) (mul_pos ha (sub_pos.mpr b.low))
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos ha hβ) hc').le
  linarith only [h₁,h₂,b.marked_balance hb]

theorem excluded748 : Nine.Canonical (· < R 7) 3298542355795 := by
  apply balance_compare
  intro z b hw hb
  rcases lt_or_ge z benchmark with h|h
  · exact h.trans_le benchmark_le_R
  · exact (b.unpayable hw hb h).elim

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
