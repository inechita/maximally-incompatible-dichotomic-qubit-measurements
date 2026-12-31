import QubitMeasurements.Seven.TenHexMonotone

/-! A closed rational angular box including both outer orders. The
lengths below are in cap units, the angle bounds in disk units. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon
set_option maxHeartbeats 1500000
variable {a K g z : ℝ}

theorem Boxed.floor {p : Pair a K g} (h : Boxed p) (ha : 0 < a) :
    207/1000 < g := by
  have ht := pow_lt_pow_left₀ h.2.2.1 (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  apply lt_of_pow_lt_pow_left₀ 2 p.gpos.le
  unfold Pair.cost at ht
  linarith only [ht,p.single,p.vnonneg,mul_pos ha p.qpos,sq_nonneg (p.α-p.β)]

theorem angle {i j t : ℝ} (h : K*(i^2+t^2+j^2-K^2)+2*i*t*j=0)
    (hk : 0 < K) (hc : K ≤ 1) (hi : 207/1000 < i)
    (hj : 207/1000 < j) (ht : 207/1000 < t) :
    1/5*K < t ∧ t < 183/200*K := by
  have hp : 0 < i := by linarith only [hi]
  have hq : 42849/1000000 < i*j := by
    linarith only [mul_lt_mul_of_pos_right hj hp,mul_lt_mul_of_pos_right hi
      (by norm_num : (0:ℝ) < 207/1000)]
  have hh : 17/200*K^2 < 2*i*j := by
    linarith only [hq,pow_le_pow_left₀ hk.le hc 2]
  refine ⟨by linarith only [ht,hc],?_⟩
  have h' : 0 < K+t := by linarith only [hk,ht]
  apply lt_of_mul_lt_mul_left _ (mul_pos hk h').le
  linarith only [h,mul_lt_mul_of_pos_right hh h',mul_nonneg hk.le (sq_nonneg (i-j))]

theorem Window.angles {s : Frame z} (w : Window s) :
    (1/5*s.K < s.g ∧ s.g < 183/200*s.K) ∧
    (1/5*s.K < s.z ∧ s.z < 183/200*s.K) ∧
    (1/5*s.K < s.h ∧ s.h < 183/200*s.K) := by
  have hk : s.K ≤ 1 := le_of_sq_le_sq (by linarith only [s.circle,sq_nonneg s.a]) zero_le_one
  have hl := w.left.floor s.apos
  have hm := w.marked.floor s.apos
  have hr := w.right.floor s.apos
  exact ⟨angle (by linarith only [s.plane]) s.Kpos hk hm hr hl,
    angle s.plane s.Kpos hk hl hr hm,
    angle (by linarith only [s.plane]) s.Kpos hk hl hm hr⟩

theorem Window.charge {s : Frame z} (w : Window s) :
    10389/10000*s.g < s.left.cost ∧ 10389/10000*s.z < s.marked.cost ∧
    10389/10000*s.h < s.right.cost :=
  ⟨w.merged.left.1,w.merged.marked.1,w.merged.right.1⟩

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
