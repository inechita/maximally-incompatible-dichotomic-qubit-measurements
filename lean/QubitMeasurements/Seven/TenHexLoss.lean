import QubitMeasurements.Seven.TenHexPrice

/-! Eliminate the marked price after transporting the signed word list.
In the regular branch a single price for the two outer heights can be
used on every closed face, including equality in the tangent estimates. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon
noncomputable section
set_option maxHeartbeats 2200000

variable {a K g : ℝ} {L : ℝ}

theorem Pair.positive (p : Pair a K g) (ha : 0 < a) : 0 < p.gain := by
  have h₁ : 0 ≤ p.gain^2+2*(a*p.q+p.v)*p.gain - g^2*p.q^2 := by
    apply nonneg_of_mul_nonneg_left _ p.cpos
    rw [p.quadratic]
    positivity
  have h₂ : 0 < p.gain+2*(a*p.q+p.v) := by
    linarith only [p.gain_eq,mul_pos p.αpos p.βpos,p.vnonneg,mul_pos ha p.qpos]
  apply pos_of_mul_pos_left _ h₂.le
  linarith only [h₁,mul_pos (sq_pos_of_pos p.gpos) (sq_pos_of_pos p.qpos)]

theorem Pair.height_identity (p : Pair a K g) :
    (K^2-g^2)*g^2*(p.gain-p.q^2) =
      (K^2-g^2)*p.gain*(p.β-p.α)^2 + g^2*p.v^2 := by
  have h : p.gain + 2*(a*p.q+p.v) + (p.β-p.α)^2 = g^2 := by
    unfold Pair.gain Pair.cost
    linarith only [p.single]
  linear_combination p.quadratic - (K^2-g^2)*p.gain*h

theorem Pair.height_strict (p : Pair a K g) (ha : 0 < a) (hv : 0 < p.v) :
    p.q^2 < p.gain := by
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (mul_pos p.cpos (sq_pos_of_pos p.gpos)).le
  rw [p.height_identity]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_pos p.cpos (p.positive ha)).le (sq_nonneg _))
    (mul_pos (sq_pos_of_pos p.gpos) (sq_pos_of_pos hv))

/-- This factor is nonzero even at the lower endpoint ξ = 2β. -/
theorem Flow.gain_strict (s : Flow L) :
    4*s.marked.α^2*s.marked.β^2 < s.marked.gain := by
  have h : 2*s.marked.α < s.ξ := by linarith only [s.order,s.lower]
  have h₁ := mul_lt_mul_of_pos_left h
    (mul_pos s.marked.αpos (sq_pos_of_pos s.marked.βpos))
  unfold Pair.gain
  linarith only [h₁,s.price]

theorem Flow.chord (s : Flow L) :
    s.marked.gain * (s.marked.gain-4*s.marked.α^2*s.marked.β^2) *
      (s.left.q+s.right.q) =
    2*(s.marked.gain - 2*s.marked.α*s.marked.β^2*s.marked.cost) *
      (s.marked.β*s.marked.q*s.marked.cost - s.marked.gain*(s.a+s.marked.q)) := by
  unfold Pair.gain
  rw [← s.price]
  linear_combination 4*s.marked.α*s.marked.β^3*s.axial

theorem Flow.joint (s : Flow L) :
    s.marked.gain*(2*s.a+2*s.marked.q+(s.left.q+s.right.q)) <
    2*s.marked.β*s.marked.cost*s.marked.q := by
  have h : 0 < s.ξ-s.marked.cost := by
    unfold Pair.cost
    linarith only [s.order,s.lower]
  have e : 0 < s.marked.cost - 2*s.marked.α := by
    unfold Pair.cost
    linarith only [s.order]
  have p := s.marked.positive s.apos
  apply lt_of_mul_lt_mul_left _ h.le
  have h₁ := mul_pos (mul_pos p e) (add_pos s.left.qpos s.right.qpos)
  unfold Pair.gain at h₁ ⊢
  rw [← s.price] at h₁ ⊢
  linarith only [h₁,congrArg (fun r : ℝ => 2*s.marked.β*r) s.axial]

theorem Flow.tangent (s : Flow L) (l : ℝ)
    (hl : 2*l*priceCap s.a s.g ≤ rise s.a s.g)
    (hr : 2*l*priceCap s.a s.h ≤ rise s.a s.h)
    (h : s.left.gain ≤ rise s.a s.g*s.left.q) :
    L ≤ s.a + s.marked.cost + priceCap s.a s.g + priceCap s.a s.h -
      l*(rise s.a s.g+rise s.a s.h-(s.left.q+s.right.q)) := by
  have h₁ := s.left.tangent s.apos.le h l hl
  have h₂ := s.right.tangent s.apos.le (s.right.regular s.apos.le s.regular).le l hr
  linarith only [s.score,h₁,h₂]

theorem Flow.one_adjusted (s : Flow L)
    (h : rise s.a s.g*s.left.q < s.left.gain) :
    s.left.gain*(4*s.K^2-3*s.g^2) < s.g^2*(s.g^2-2*s.a*s.left.q) ∧
      s.right.cost ≤ priceCap s.a s.h :=
  ⟨s.left.adjusted s.apos.le h, by
    simpa using s.right.tangent s.apos.le (s.right.regular s.apos.le s.regular).le 0
      (by simpa using (rise_pos s.a s.right.gpos).le)⟩

theorem Loose.outer (s : Loose L) :
    s.left.gain = rise s.a s.g*s.left.q ∧
    (s.right.gain ≤ rise s.a s.h*s.right.q ∨
    s.right.gain*(4*s.K^2-3*s.h^2) < s.h^2*(s.h^2-2*s.a*s.right.q)) := by
  refine ⟨s.left.regular s.apos.le s.regular,?_⟩
  exact (le_or_gt _ _).imp_right (s.right.adjusted s.apos.le)

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
