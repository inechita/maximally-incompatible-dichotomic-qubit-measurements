import QubitMeasurements.Seven.A4Dispersion

/-!
# Three real variables suffice for the remaining test at (13,6)

The chart records the mean in the spare e slot. It is an auxiliary
scalar tuple and makes no claim of equal physical lengths. Neither
endpoint of the new test depends on that slot.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

def chart (f d p : ℝ) : Parameters :=
  let b := (f ^ 2 - p ^ 2) / (2 * (f + d * p))
  let a := f - b
  let g := √(f ^ 2 - 4 * a * b * (a * (f + d * p) / (2 * (1 - d ^ 2))))
  ⟨a, b, d, (benchmark - f - d) / 4, g, p, b * d * p⟩

def ChartOK (f d p : ℝ) : Prop :=
  let s := chart f d p
  s.Domain ∧ Pass s.bound6 s.bound7 s.T

theorem Parameters.recover {s : Parameters} (h : s.Domain) :
    chart s.f s.d s.p = {s with e := s.mean} := by
  have hp : 0 < s.f + s.d * s.p := by
    have hd := (h.lengths s.d (by simp)).1
    have hf := h.pair.1
    exact add_pos (by linarith) (mul_pos (by linarith) h.slope.1)
  have hb : (s.f ^ 2 - s.p ^ 2) / (2 * (s.f + s.d * s.p)) = s.b := by
    rw [div_eq_iff (by positivity)]
    have he := h.first
    unfold Parameters.r at he
    unfold Parameters.f
    linarith only [he]
  have ha : s.f - s.b = s.a := add_sub_cancel_right _ _
  have hg : √(s.f ^ 2 - 4 * s.a * s.b * (s.a * (s.f + s.d * s.p) /
      (2 * (1 - s.d ^ 2)))) = s.g := by
    change √(s.f ^ 2 - s.J) = s.g
    rw [← h.second, Real.sqrt_sq h.contrast.le]
  simp only [chart, hb, ha, hg, ← h.price]
  rfl

theorem Parameters.chart_ok {s : Parameters} (h : s.Domain) (hp : s.Passes) :
    ChartOK s.f s.d s.p := by
  let y : Parameters := {s with e := s.mean}
  unfold ChartOK
  rw [Parameters.recover h]
  change y.Domain ∧ Pass s.bound6 s.bound7 s.T
  refine ⟨⟨?_, h.pair, h.contrast, h.radius, h.slope, h.positive, h.missing, h.price,
    h.weak, h.first, h.second⟩, s.relaxed_test h hp⟩
  intro l hl
  simp only [y, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact h.lengths _ (by simp)
  · exact h.lengths _ (by simp)
  · exact h.lengths _ (by simp)
  · exact s.mean_box h

/-- An optimizer on any signed copy of this address would pass the
real three-parameter test. No finite cover is assumed. -/
theorem optimizer_chart (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (ho : normSum x = R 7)
    (he : Transport.Exact x (Transport.mask σ d (unpack 15036883175))) :
    ∃ f D p : ℝ, f ∈ Set.Ioo (293 / 1000 : ℝ) (4 / 5) ∧
      D ∈ Set.Ioo (77 / 1000 : ℝ) (47 / 100) ∧
      p ∈ Set.Ioo (0 : ℝ) (47 / 100) ∧ ChartOK f D p := by
  obtain ⟨s, h, hp⟩ := necessary_parameters σ d hc ho he
  exact ⟨s.f, s.d, s.p, h.pair, h.lengths _ (by simp),
    ⟨h.slope.1, h.slope.2.trans_lt (h.lengths s.a (by simp)).2⟩,
    Parameters.chart_ok h hp⟩

end

end QubitSettings.Seven.Census.Thirteen.A4
