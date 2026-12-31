import QubitMeasurements.Seven.TenJStrip

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
noncomputable section
set_option maxHeartbeats 5000000
variable {a K z k r v w d l h L : ℝ}

theorem Strip.strict (e : Flow L) (hw : Window e.toFrame)
    (hr : e.marked.α = r*k) (hv : e.marked.β = v*k)
    (hs : e.marked.β*e.ξ = 2*v*k^2) (hc : Cube e.a e.K e.z k r v w)
    (ht : Strip l h k r v w d) (hl : l ≤ e.a) (hu : e.a ≤ h) :
    L < benchmark := by
  by_contra! hb
  have hz : 0 < 1-e.a^2-e.z^2 := by linarith only [e.circle,e.marked.cpos]
  have hk : 0 < k := by linarith only [hc.low]
  have hZ : 0 < radial k r v := by
    apply pos_of_mul_pos_right _ (sq_nonneg k)
    rw [← hc.length]
    exact sq_pos_of_pos e.marked.gpos
  have hd : 0 ≤ disc k r v w := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hk)
    rw [← hc.discr]
    exact hc.domain.disc.le
  have hj : 0 < coeff r v (2*v*k^2) := by
    unfold coeff
    linarith only [hc.order,mul_lt_mul_of_pos_left hc.domain.sign hc.left]
  let T := 4*d*radial k r v
  let p := disc k r v w / T
  have hT : 0 < T := mul_pos (mul_pos (by norm_num) ht.1) hZ
  have hQ : T*p = disc k r v w := mul_div_cancel₀ _ hT.ne'
  have hq := tangent hz.le e.marked.gpos hc.length hd (div_nonneg hd hT.le) ht.1.le
    (show disc k r v w ≤ 4*p*d*radial k r v by unfold T at hQ; linarith only [hQ])
  have he := height e hr hv hs hc
  have hp : 0 < 1-e.z^2 := by linarith only [hz,sq_nonneg e.a]
  have hn : (1-e.z^2)*(e.left.q+e.right.q) ≤ quadratic e.a e.z k r v w p d := by
    apply le_of_mul_le_mul_left _ e.marked.gpos
    dsimp only [quadratic]
    have hw' : 0 < 2-w := by linarith only [hc.weak]
    linarith only [he,mul_le_mul_of_nonneg_left hq (mul_pos hw' hj).le]
  have hn' := (mul_pos hp (add_pos e.left.qpos e.right.qpos)).le.trans hn
  have hm := Outer.square_bound e hw hb
  refine sufficient (p := 6/5) e hw hb (by norm_num) hp hn (replace_radius hc hm) ?_
  rw [show e.marked.cost = (r+v)*k by unfold Pair.cost; rw [hr,hv]; ring]
  have hF := add_pos hc.left (hc.left.trans hc.order)
  have hH : 0 < denom (r+v) (radial k r v) := by unfold denom; positivity
  have hZ' : radial k r v ≤ (r+v)^2 := by
    unfold radial
    exact sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      hc.left.le) (sq_nonneg _)) (sq_nonneg _))
  have hU := support_le e.marked.gpos.le hF hZ hZ' hc.length
  have hB : 0 ≤ 2-1307/1000*e.a^2 := by
    linarith only [e.circle,sq_nonneg e.K]
  have step := ht.positive hl hu
  rw [paid_identity hc.length p hQ] at step
  dsimp only at step
  refine surplus_from_paid hH hp hn' ?_ (pos_of_mul_pos_right step hT.le)
  unfold upper
  linarith only [mul_le_mul_of_nonneg_left hU hB]

/-- The three closed axial bands. Each can use a different rational tangent. -/
def Triple (k r v w : ℝ) : Prop :=
  (∃ d, Strip (77/1000) (3/10) k r v w d) ∧
  (∃ d, Strip (3/10) (7/20) k r v w d) ∧
  ∃ d, Strip (7/20) (2/5) k r v w d

theorem Triple.strict (e : Flow L) (hw : Window e.toFrame)
    (hr : e.marked.α = r*k) (hv : e.marked.β = v*k)
    (hs : e.marked.β*e.ξ = 2*v*k^2) (hc : Cube e.a e.K e.z k r v w)
    (ht : Triple k r v w) : L < benchmark := by
  obtain ⟨⟨d₁,h₁⟩,⟨d₂,h₂⟩,d₃,h₃⟩ := ht
  rcases le_total e.a (3/10) with u|g
  · exact Strip.strict e hw hr hv hs hc h₁ hc.domain.axis.le u
  rcases le_total e.a (7/20) with u|g'
  · exact Strip.strict e hw hr hv hs hc h₂ g u
  have hi : e.a ≤ 2/5 := by
    have hh := pow_le_pow_left₀ e.apos.le hc.domain.high.le 2
    nlinarith only [hh,e.circle,e.apos]
  exact Strip.strict e hw hr hv hs hc h₃ g' hi

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
