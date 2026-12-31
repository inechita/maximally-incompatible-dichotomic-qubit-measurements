import QubitMeasurements.Seven.RectanglePatch

/-! The example lies on the high-loss side of the older deletion threshold whenever the projected stationarity equations hold. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

open A4.Boxes

variable {s : State}

theorem Weak.gap_strict (hw : Weak s) : s.w 0 < s.b*(s.a-s.b) := by
  have h := hw.order.1.trans_le hw.order.2.1
  apply lt_of_mul_lt_mul_left _ h.le
  linarith only [hw.spreadEq,mul_pos hw.order.1 hw.strict.1]

theorem Weak.normal_lower (hw : Weak s) : s.a*s.b*s.f ≤ s.l := by
  have hh : 0 ≤ s.H := by
    unfold State.H slope
    have hq := hw.lengths.2.2.1
    have he := hw.lengths.2.2.2.1
    have hp := hw.pos 5
    have ht := hw.pos 7
    positivity
  have hl := hw.order.1.trans_le hw.order.2.1
  have ha := hw.lengths.1.trans hw.lengths.2.1
  linarith only [hw.normal,mul_nonneg hl.le hh,mul_pos ha hw.strict.1]

theorem patch_first (hw : Weak s) (hr : RankData s) (hc : Covers patch59 s) :
    3/10 < s.a := by
  have hb := hc.b
  norm_num [patch59,In,val,scale] at hb
  have hk := (patch_shift hw hr hc).1
  by_contra! hn
  have he := mul_le_mul_of_nonneg_left (sub_le_sub hn hb.1) hw.lengths.1.le
  linarith only [he,hk,hb.2,hw.gap_strict]

theorem patch_high (hw : Weak s) (hr : RankData s) (hc : Covers patch59 s) :
    12987/12500 * Real.sqrt s.G < s.f := by
  have ha := patch_first hw hr hc
  have hb := hc.b
  norm_num [patch59,In,val,scale] at hb
  have hp : 0 < s.a := hw.lengths.1.trans hw.lengths.2.1
  have hf : 0 < s.f := add_pos hp hw.lengths.1
  have he : 3/40*s.f ≤ 2*s.a^2*s.b := by
    unfold State.f
    linarith only [mul_le_mul_of_nonneg_left hb.1 (sq_nonneg s.a),
      sq_nonneg (s.a-3/10),ha,hb.2]
  have hh : s.G ≤ 37/40*s.f^2 := by
    linarith only [hw.gapEq,mul_le_mul_of_nonneg_left hw.normal_lower hp.le,
      mul_le_mul_of_nonneg_right he hf.le]
  have hG := hw.lengths.2.2.2.2.2.2.2
  have hsq : (12987/12500 * Real.sqrt s.G)^2 < s.f^2 := by
    rw [mul_pow,Real.sq_sqrt hG]
    linarith only [hh,pow_pos hf 2]
  exact lt_of_not_ge fun hn => hsq.not_ge (pow_le_pow_left₀ hf.le hn 2)

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
