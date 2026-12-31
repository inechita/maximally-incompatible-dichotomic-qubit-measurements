import QubitMeasurements.Seven.A4Subdivision

/-!
# Eliminate the square root from the checker

Put h = (f − g)/f and q = a − b. The positive smaller root satisfies
h = D/(2 − h), where D = (1 − (q/f)²)ζ. The equation alone would also
admit a larger root. The domain gives 0 ≤ h ≤ 1/5 before iteration.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4.Boxes

noncomputable def gap (s : Parameters) := s.a - s.b
noncomputable def frac (s : Parameters) := s.delta / s.f
noncomputable def discr (s : Parameters) := (1 - (gap s / s.f) ^ 2) * s.zeta

structure Shape (s : Parameters) : Prop where
  hd : s.Domain
  f : 293 / 1000 < s.f
  a : 77 / 1000 < s.a
  b : 77 / 1000 < s.b
  d : 77 / 1000 < s.d
  du : s.d < 47 / 100
  p : 0 < s.p
  pu : s.p < 47 / 100
  pf : s.p < s.f
  r : 3 / 4 < s.r
  q : 0 ≤ gap s
  qp : gap s ≤ s.p
  z : 0 < s.zeta
  zu : s.zeta < 1 / 3

variable {s : Parameters}

theorem gap_eq (h : s.Domain) : gap s * s.G = s.p * (s.d * s.f + s.p) := by
  have e := h.first
  unfold Parameters.r at e
  unfold gap Parameters.G Parameters.f
  linarith only [e]

theorem shape (h : s.Domain) : Shape s := by
  obtain ⟨ha,hu⟩ := h.lengths s.a (by simp)
  have hb := (h.lengths s.b (by simp)).1
  obtain ⟨hd,hd'⟩ := h.lengths s.d (by simp)
  obtain ⟨hf,hf'⟩ := h.pair
  obtain ⟨hp,hp'⟩ := h.slope
  have hpf : s.p < s.f := by unfold Parameters.f; linarith
  have hr : 3 / 4 < s.r := by
    unfold Parameters.r
    nlinarith
  have ht : 0 < s.G := by unfold Parameters.G; nlinarith
  refine ⟨h,hf,ha,hb,hd,hd',hp,hp'.trans_lt hu,hpf,hr,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ ht
    rw [zero_mul, gap_eq h]
    have : 0 < s.f := by linarith
    have : 0 < s.d := by linarith
    positivity
  · apply le_of_mul_le_mul_right _ ht
    rw [gap_eq h]
    apply mul_le_mul_of_nonneg_left _ hp.le
    unfold Parameters.G
    nlinarith [mul_nonneg (sub_nonneg.mpr hpf.le) (show 0 ≤ 1 - s.d by linarith)]
  · exact div_pos (mul_pos (by linarith) ht) (by linarith)
  · have hh : s.G < 103 / 100 := by
      unfold Parameters.G
      nlinarith [mul_nonneg (sub_nonneg.mpr hd'.le) (sub_nonneg.mpr (hp'.trans hu.le))]
    unfold Parameters.zeta
    rw [div_lt_iff₀ (by linarith : 0 < 2 * s.r)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hh.le)]

theorem Shape.gap_formula (h : Shape s) :
    gap s = s.p * (1 - (1 - s.d) * (1 - s.p / s.f) / (1 + s.d * (s.p / s.f))) := by
  have hf : 0 < s.f := by linarith [h.f]
  have hd : 0 < s.d := by linarith [h.d]
  have hp := h.p
  have hg : 0 < s.G := by unfold Parameters.G; positivity
  rw [(eq_div_iff hg.ne').mpr (gap_eq h.hd)]
  unfold Parameters.G
  field_simp
  ring

theorem Shape.zeta_formula (h : Shape s) :
    s.zeta = (s.f ^ 2 + 2 * (s.f * (s.d * s.p)) + s.p ^ 2) / (4 * s.r) := by
  have he := gap_eq h.hd
  have hr := h.hd.radius
  unfold Parameters.zeta
  field_simp
  unfold gap Parameters.G Parameters.f at *
  linarith only [he]

theorem Shape.g_bounds (h : Shape s) : 4 / 5 * s.f ≤ s.g ∧ s.g ≤ s.f ∧ s.b ≤ s.g := by
  have hj : s.J ≤ s.f ^ 2 / 3 := by
    have ha : 0 < s.a := by linarith [h.a]
    have hb : 0 < s.b := by linarith [h.b]
    unfold Parameters.J Parameters.f
    linarith only [mul_le_mul_of_nonneg_left h.zu.le
      (show 0 ≤ 4 * s.a * s.b by positivity), sq_nonneg (s.a - s.b)]
  have hl : 0 ≤ s.J := by
    have ha : 0 < s.a := by linarith [h.a]
    have hb : 0 < s.b := by linarith [h.b]
    have := h.z
    unfold Parameters.J
    positivity
  have hf := h.f
  have hg := h.hd.contrast
  have he := h.hd.second
  have he' : 4 / 5 * s.f ≤ s.g := by nlinarith [sq_nonneg s.f]
  have hq := h.q
  change 0 ≤ s.a - s.b at hq
  refine ⟨he', by nlinarith, ?_⟩
  unfold Parameters.f at he'
  linarith [h.b]

theorem Shape.frac_bounds (h : Shape s) : 0 ≤ frac s ∧ frac s ≤ 1 / 5 := by
  have hf : 0 < s.f := by linarith [h.f]
  unfold frac Parameters.delta
  exact ⟨div_nonneg (sub_nonneg.mpr h.g_bounds.2.1) hf.le,
    (div_le_iff₀ hf).mpr (by linarith [h.g_bounds.1])⟩

theorem Shape.frac_eq (h : Shape s) : frac s = discr s / (2 - frac s) := by
  have hf : 0 < s.f := by linarith [h.f]
  have hq : 0 < 2 - frac s := by linarith [h.frac_bounds.2]
  have he := h.hd.second
  rw [eq_div_iff hq.ne']
  unfold frac Parameters.delta discr
  field_simp
  unfold Parameters.f Parameters.J at he
  unfold Parameters.f gap
  linarith only [he]

end QubitSettings.Seven.Census.Thirteen.A4.Boxes
