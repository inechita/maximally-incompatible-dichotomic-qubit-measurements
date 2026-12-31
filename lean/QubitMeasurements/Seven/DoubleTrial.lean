import QubitMeasurements.Seven.DoubleScale

/-! A three-variable necessary condition on a closed rational box. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def high (a d : ℝ) := max (edge a d) (edge (co d) d)

structure Trial (a d n : ℝ) : Prop where
  A : 1/5 ≤ a ∧ a ≤ 4/3
  D : 1/5 ≤ d ∧ d ≤ 1
  N : 1/5 ≤ n ∧ n ≤ 1
  mark : 29/100 * hyp 1 a < edge (co d) a
  small : 77/1000 * hyp 1 a < pivotLen d n
  large : pivotLen d n < 47/100 * hyp 1 a
  side : 29/100 * hyp 1 a < edge a n
  last : 29/100 * hyp 1 a < high a d
  triple : 54/100 * hyp 1 a < pivotLen d n + edge a n
  other : 54/100 * hyp 1 a < edge (co d) a + pivotLen d n
  plain : cut * hyp 1 a ≤ edge (co d) a + pivotLen d n + edge a n + high a d
  price : ∀ r : ℝ, 0 ≤ r → 2 * edge a n * r ≤ gap a n →
    2 * edge a d * gap a d * r ≤ gap a d ^ 2 - gap (co d) d ^ 2 →
    cut * hyp 1 a + r * (a + gap a n + gap a d + 7/24*pivotLen d n - 25/24*hyp 1 a) ≤
      edge (co d) a + pivotLen d n + edge a n + edge a d

theorem scale_high {b c d : ℝ} (hb : 0 < b) (hc : co (d/b) = c/b) (a : ℝ) :
    high (a/b) (d/b) = max (edge a d) (edge c d) / b := by
  unfold high
  rw [hc,norm_edge hb,norm_edge hb]
  exact max_div_div_right hb.le _ _

theorem Chart.trial {a c d n v m f g h : ℝ} (x : Chart a c d n v m f g h) :
    Trial (a / hyp c d) (d / hyp c d) (n / hyp c d) := by
  let b := hyp c d
  obtain ⟨ha,ha',hd,hn,hb0,hb1,hd',hn'⟩ := x.bounds
  have hb : 0 < b := by unfold b; linarith
  obtain ⟨hc,hm,hM⟩ := x.normal (b := b) rfl hb
  obtain ⟨hF,hG,hH⟩ := x.plain
  change Trial (a / b) (d / b) (n / b)
  constructor
  · constructor <;> field_simp <;> unfold b <;> linarith
  · constructor <;> field_simp <;> unfold b <;> linarith
  · constructor <;> field_simp <;> unfold b <;> linarith
  · rw [hM,hc,norm_edge hb]
    field_simp
    linarith only [x.lens.fpos,hF]
  · rw [hM,hm]
    field_simp
    linarith only [x.lens.mpos]
  · rw [hM,hm]
    field_simp
    linarith only [x.lens.small]
  · rw [hM,norm_edge hb]
    field_simp
    linarith only [x.lens.gpos,hG]
  · rw [hM,scale_high hb hc]
    field_simp
    linarith only [x.lens.hpos,hH]
  · rw [hM,hm,norm_edge hb]
    field_simp
    linarith only [x.lens.triple,hG]
  · rw [hM,hc,hm,norm_edge hb]
    field_simp
    linarith only [x.lens.other,hF]
  · rw [hM,scale_high hb hc,hc,hm,norm_edge hb,norm_edge hb]
    field_simp
    linarith only [x.lens.compete,hF,hG,hH]
  · intro r hr hg hh
    rw [norm_edge hb,norm_gap hb] at hg
    rw [hc,norm_edge hb,norm_gap hb,norm_gap hb] at hh
    rw [hM,hc,hm,norm_gap hb,norm_gap hb,norm_edge hb,norm_edge hb,norm_edge hb]
    field_simp at hg hh ⊢
    linarith only [x.price r hr (by linarith only [hg]) (by linarith only [hh])]

end

end QubitSettings.Seven.Census.Thirteen.Doubled
