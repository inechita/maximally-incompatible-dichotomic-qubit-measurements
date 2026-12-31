import QubitMeasurements.Seven.DoublePrice

/-! Normalize both orthogonal triples by their common transverse radius. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def co (d : ℝ) := Real.sqrt (1-d^2)
def pivotLen (d n : ℝ) := co d * co n - d*n

theorem norm_hyp {b : ℝ} (hb : 0 < b) (a x : ℝ) :
    hyp (a/b) (x/b) = hyp a x / b := by
  have h : hyp (a/b) (x/b) ^ 2 = (hyp a x / b)^2 := by
    rw [hyp_sq, div_pow, div_pow, div_pow,hyp_sq,add_div]
  nlinarith only [h,hyp_pos (a/b) (x/b),div_nonneg (hyp_pos a x) hb.le]

theorem norm_gap {b : ℝ} (hb : 0 < b) (a x : ℝ) :
    gap (a/b) (x/b) = gap a x / b := by
  unfold gap
  rw [norm_hyp hb,sub_div]

theorem norm_edge {b : ℝ} (hb : 0 < b) (a x : ℝ) :
    edge (a/b) (x/b) = edge a x / b := by
  unfold edge
  rw [norm_gap hb,norm_hyp hb]

theorem norm_co {b c d : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (he : c^2 + d^2 = b^2) :
    co (d/b) = c/b := by
  have h : 1 - (d/b)^2 = (c/b)^2 := by
    rw [div_pow,div_pow]
    field_simp
    linarith
  unfold co
  rw [h,Real.sqrt_sq (div_nonneg hc hb.le)]

variable {a c d n v m f g h : ℝ}

theorem Chart.bounds (x : Chart a c d n v m f g h) :
    1/5 ≤ a ∧ a ≤ 4/5 ∧ 1/5 ≤ d ∧ 1/5 ≤ n ∧
    3/5 ≤ hyp c d ∧ hyp c d ≤ 1 ∧ d ≤ hyp c d ∧ n ≤ hyp c d := by
  obtain ⟨hf,hg,hh⟩ := x.plain
  have hp : 1/5 ≤ a := by
    nlinarith only [hf,x.lens.fpos,edge_upper (x:=a) x.base.le,x.axis]
  have hu := x.short.trans x.lens.upper.le
  have hd : 1/5 ≤ d := by
    rcases le_max_iff.mp hh with hh|hh
    · nlinarith only [hh,x.lens.hpos,edge_upper (x:=d) x.axis.le,x.flip]
    · nlinarith only [hh,x.lens.hpos,edge_upper (x:=d) x.base.le,x.flip]
  have hn : 1/5 ≤ n := by
    nlinarith only [hg,x.lens.gpos,edge_upper (x:=n) x.axis.le,x.mid]
  refine ⟨hp,hu,hd,hn,?_,?_,?_,?_⟩
  · nlinarith only [hp,hu,x.sphere,hyp_sq c d,hyp_pos c d]
  · nlinarith only [x.sphere,hyp_sq c d,sq_nonneg a]
  · nlinarith only [hyp_sq c d,hyp_pos c d,sq_nonneg c]
  · nlinarith only [hyp_sq c d,hyp_pos c d,x.circle,sq_nonneg v]

theorem Chart.normal (x : Chart a c d n v m f g h) {b : ℝ} (he : b = hyp c d)
    (hb : 0 < b) : co (d/b) = c/b ∧ pivotLen (d/b) (n/b) = m/b ∧ hyp 1 (a/b) = 1/b := by
  have hb2 : c^2 + d^2 = b^2 := by rw [he,hyp_sq]
  have hc := norm_co hb x.base.le hb2
  have hv := norm_co hb x.other (by linarith only [hb2,x.circle] : v^2+n^2=b^2)
  refine ⟨hc,?_,?_⟩
  · unfold pivotLen
    rw [hc,hv]
    field_simp
    rw [he]
    linarith only [x.pivot]
  · have ht : hyp b a = 1 := by nlinarith only [hyp_sq b a,hyp_pos b a,hb2,x.sphere]
    have hh := norm_hyp hb b a
    rwa [div_self hb.ne',ht] at hh

end

end QubitSettings.Seven.Census.Thirteen.Doubled
