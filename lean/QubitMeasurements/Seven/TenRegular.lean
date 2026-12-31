import QubitMeasurements.Seven.TenFits

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope

noncomputable section
set_option maxHeartbeats 3000000


variable {a g K x t U b : ℝ}

theorem Fits.cap (h : Fits x t U) (hk : 0 < K) (hx : a=K*x)
    (ht : g=K*t) (p : Pair a K g) (ha : 0 ≤ a) (he : p.gain ≤ rise a g * p.q) :
    p.cost ≤ K*U := by
  obtain ⟨v,hv,hu,hw,hU⟩ := h
  have hs : rise a g+a ≤ K*v := by
    apply le_of_sq_le_sq _ (mul_nonneg hk.le hv)
    have hh : a^2+g^2 ≤ (K*v)^2 := by
      rw [hx,ht]
      linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg K)]
    linarith only [hh,rise_eq a g]
  have hr := rise_pos a p.gpos
  have hh : g^2+(K*v-a)^2 ≤ (K*U)^2 := by
    rw [hx,ht]
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg K)]
  apply le_of_sq_le_sq _ (mul_nonneg hk.le hU)
  unfold Pair.gain at he
  linarith only [hh, he, pow_le_pow_left₀ hr.le (show rise a g ≤ K*v-a by linarith) 2,
    mul_le_mul_of_nonneg_left (p.height_cap ha) hr.le]

theorem adjusted_cap (p : Pair a K g) (ha : 0 ≤ a) (hk : 22/25 < K)
    (hb : 5/4 ≤ b) (ht : g=K*t) (hc : 10389/10000*g < p.cost)
    (hw : p.cost < 4/5) (he : rise a g*p.q < p.gain) :
    p.cost ≤ K*(519/1000 + b*bend t) := by
  have h : 1/2 ≤ t := by
    have hs : K/2 ≤ g := by
      apply le_of_sq_le_sq _ p.gpos.le
      linarith only [p.charged_adjusted ha hc he,mul_nonneg ha p.qpos.le]
    apply le_of_mul_le_mul_left _ (show 0 < K by linarith)
    linarith only [ht,hs]
  apply adjusted_bound hk hb h hw
  rw [← ht]
  have hz := p.adjusted ha he
  unfold Pair.gain at hz
  linarith only [hz,mul_nonneg (sq_nonneg g) (mul_nonneg ha p.qpos.le)]

theorem either_cap {n m : ℝ} (p : Pair a K g) (ha : 0 ≤ a) (hk : 22/25 < K)
    (hb : 5/4 ≤ b) (hx : a=K*x) (ht : g=K*t) (hc : 10389/10000*g < p.cost)
    (hw : p.cost < 4/5) (hbase : 519/1000 ≤ base n m x)
    (hs : Fits x t (base n m x+b*bend t)) :
    p.cost ≤ K*(base n m x+b*bend t) := by
  have hp : 0 < K := by linarith
  rcases le_or_gt p.gain (rise a g*p.q) with h|h
  · exact hs.cap hp hx ht p ha h
  exact (adjusted_cap p ha hk hb ht hc hw h).trans
    (mul_le_mul_of_nonneg_left (add_le_add hbase le_rfl) hp.le)

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Envelope
