import QubitMeasurements.Seven.OmitCorrelations

/-! The normalized Gram has nonpositive off-diagonal entries. Comparing the smallest coordinate retains the signs. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

variable {A B C U V W H : V3} {d e f : ℝ}

variable {u v w : ℝ}

theorem Block.expand (h : Block A B C U V W d e f 47)
    (ht : H = combination (axis A) (axis B) (axis C) u v w) :
    inner ℝ (axis A) H = u - rho A B*v - rho C A*w := by
  rw [ht,combination,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,axis_unit h.x,real_inner_comm (axis C) (axis A)]
  unfold rho
  ring

theorem rotate {X Y Z : V3} (ht : H = combination X Y Z u v w) :
    H = combination Y Z X v w u := by
  rw [ht]
  unfold combination
  abel

theorem least_coord {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hh : r+s < 1)
    (hp : 0 ≤ u-r*v-s*w) (hv : u ≤ v) (hw : u ≤ w) : 0 ≤ u := by
  by_contra! hn
  linarith only [mul_neg_of_neg_of_pos hn (sub_pos.mpr hh),hp,
    mul_le_mul_of_nonneg_left hv hr,mul_le_mul_of_nonneg_left hw hs]

theorem Block.least (h : Block A B C U V W d e f 47)
    (ht : H = combination (axis A) (axis B) (axis C) u v w)
    (hp : 0 ≤ inner ℝ (axis A) H) (hv : u ≤ v) (hw : u ≤ w) : 0 ≤ u := by
  rw [h.expand ht] at hp
  exact least_coord h.turn.turn.rates.1 h.turn.rates.1
    (by linarith only [h.range,h.rates.1]) hp hv hw

theorem Block.positive (h : Block A B C U V W d e f 47)
    (ht : H = combination (axis A) (axis B) (axis C) u v w)
    (hx : 0 ≤ inner ℝ (axis A) H) (hy : 0 ≤ inner ℝ (axis B) H)
    (hz : 0 ≤ inner ℝ (axis C) H) : 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w := by
  have ha := h.least ht hx
  have hb := h.turn.least (rotate ht) hy
  have hc := h.turn.turn.least (rotate (rotate ht)) hz
  rcases le_total u v with hu|hv
  · rcases le_total u w with hw|hw
    · exact ⟨ha hu hw,(ha hu hw).trans hu,(ha hu hw).trans hw⟩
    · have hh := hc hw (hw.trans hu)
      exact ⟨hh.trans hw,hh.trans (hw.trans hu),hh⟩
  · rcases le_total v w with hw|hw
    · exact ⟨(hb hw hv).trans hv,hb hw hv,(hb hw hv).trans hw⟩
    · have hh := hc (hw.trans hv) hw
      exact ⟨hh.trans (hw.trans hv),hh.trans hw,hh⟩

theorem Block.pair (h : Block A B C U V W d e f 47) :
    along B V * along C W * rho B C +
      along B V * (‖A‖*rho A B) + along C W * (‖A‖*rho C A) ≤ inner ℝ V W := by
  obtain ⟨a,b,c,ht⟩ := h.regular.span (by linarith only [h.gap]) W
  have hx := (axis_dot h.x h.third.paid.le h.third.next).1
  have hy := (axis_dot h.y h.third.paid.le h.third.last).1
  have hz := h.turn.turn.proj.1
  rw [← h.turn.turn.proj.2.2] at hz
  obtain ⟨ha,hb,hc⟩ := h.positive ht hx hy hz
  have h1 := h.turn.expand (rotate ht)
  have h2 := h.turn.turn.expand (rotate (rotate ht))
  rw [h.turn.turn.off.2] at h1
  rw [h.turn.turn.proj.2.2] at h2
  have cc : along C W ≤ c := by
    linarith only [h2,mul_nonneg h.turn.rates.1 ha,mul_nonneg h.rates.1 hb]
  have bb : ‖A‖*rho A B + rho B C*along C W ≤ b := by
    linarith only [h1,mul_le_mul_of_nonneg_left cc h.rates.1,mul_nonneg h.turn.turn.rates.1 ha]
  conv_rhs => rw [real_inner_comm W V,ht,combination,inner_add_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,h.turn.proj.2.2,h.turn.off.1]
  linarith only [mul_le_mul_of_nonneg_right bb h.turn.proj.1,
    mul_le_mul_of_nonneg_right cc (mul_nonneg (norm_nonneg A) h.turn.rates.1),
    mul_nonneg ha (axis_dot h.x h.second.paid.le h.second.last).1]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
