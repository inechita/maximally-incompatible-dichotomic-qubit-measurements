import QubitMeasurements.Seven.TenHexWindow

/-! There is only one physical height for a marked pair once the price,
the two lengths and the axial length are fixed. Both chord laws select
the upper root. No strict inequality between the two lengths is needed
for the loose replacement. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

noncomputable section
set_option maxHeartbeats 2600000
variable {a K g s z : ℝ}

def Pair.cross (p : Pair a K g) := 2*p.α*p.β

structure Selected (p : Pair a K g) (s : ℝ) : Prop where
  price : p.gain = p.cross*s
  major : p.α^2+p.β^2 < s
  height : p.cross*(a+p.q) < p.q

theorem Flow.select (b : Flow z) : Selected b.marked (b.marked.β*b.ξ) := by
  have h : b.marked.cost < b.ξ := by
    unfold Pair.cost
    linarith only [b.order,b.lower]
  have hi : 0 < b.ξ-2*b.marked.α := by linarith only [b.lower,b.order]
  have hξ : 0 < b.ξ := (add_pos b.marked.αpos b.marked.βpos).trans h
  refine ⟨?_,?_,?_⟩
  · unfold Pair.gain Pair.cross
    linarith only [b.price]
  · unfold Pair.cost at h
    linarith only [mul_pos (sub_pos.mpr b.order) b.marked.αpos,
      mul_lt_mul_of_pos_left h b.marked.βpos]
  · have hp := mul_pos (mul_pos (mul_pos (mul_pos b.marked.αpos b.marked.βpos) hξ)
        hi) (add_pos b.left.qpos b.right.qpos)
    rw [b.axial] at hp
    have hn := pos_of_mul_pos_right hp (sub_pos.mpr h).le
    apply lt_of_mul_lt_mul_left _ hξ.le
    unfold Pair.cross
    linarith only [hn,mul_lt_mul_of_pos_right h b.marked.qpos]

theorem Loose.select (b : Loose z) : Selected b.marked b.s := by
  have hξ : 0 < b.ξ := (add_pos b.marked.αpos b.marked.βpos).trans b.above
  have ht : b.ξ*b.marked.cost < 2*b.s := by
    unfold Pair.cost
    linarith only [b.low,b.high]
  have hm := mul_lt_mul_of_pos_left b.above hξ
  have he : 0 < b.ξ^2-2*b.ξ*b.marked.cost+2*b.s := by linarith only [ht,hm]
  refine ⟨b.price.symm,?_,?_⟩
  · have h₁ := mul_lt_mul_of_pos_right b.above b.marked.αpos
    have h₂ := mul_lt_mul_of_pos_right b.above b.marked.βpos
    unfold Pair.cost at h₁ h₂
    rcases le_total b.marked.α b.marked.β with h|h
    · linarith only [h₂,b.high,mul_le_mul_of_nonneg_left h b.marked.αpos.le]
    · linarith only [h₁,b.low,mul_le_mul_of_nonneg_left h b.marked.βpos.le]
  · have hp := mul_pos (mul_pos (mul_pos b.marked.αpos b.marked.βpos) he) b.right.qpos
    rw [b.axial] at hp
    have hn := pos_of_mul_pos_right hp (sub_pos.mpr b.above).le
    apply lt_of_mul_lt_mul_left _ hξ.le
    unfold Pair.cross
    linarith only [hn,mul_lt_mul_of_pos_right b.above b.marked.qpos]

variable {p : Pair a K g}

theorem Selected.dot (b : Selected p s) : a*p.q+p.v = p.cross*(1-s) := by
  have h := b.price
  unfold Pair.cross at h ⊢
  linarith only [p.gain_eq,h]

theorem Selected.orientation (b : Selected p s) (ha : 0 < a) (hc : K^2+a^2 = 1) :
    0 < (K^2-g^2)*p.q-a*p.v := by
  have hv := add_pos_of_pos_of_nonneg (mul_pos ha p.qpos) p.vnonneg
  rw [b.dot] at hv
  have hu : 0 < 1-s :=
    pos_of_mul_pos_right hv (by
      unfold Pair.cross
      exact (mul_pos (mul_pos (by norm_num) p.αpos) p.βpos).le)
  have h := mul_pos p.qpos (sub_pos.mpr b.major)
  have h' := mul_pos hu (sub_pos.mpr b.height)
  linarith only [h,h',congrArg (fun r : ℝ => r*p.q) hc,
    congrArg (fun r : ℝ => r*p.q) p.single,congrArg (fun r : ℝ => (a+p.q)*r) b.dot]

theorem Selected.root_sq (b : Selected p s) (hc : K^2+a^2 = 1) :
    (g*((K^2-g^2)*p.q-a*p.v))^2 =
      p.cross^2 * ((K^2-g^2)*(2*s-s^2-g^2)) := by
  let E := K^2-g^2
  have hp : p.cross^2*E = (a*p.q+p.v)^2*E + g^2*(p.q^2*E+p.v^2) := by
    unfold Pair.cross E
    linarith only [p.projection]
  have he : a^2+E=1-g^2 := by unfold E; linarith only [hc]
  calc
    _ = E*(p.cross^2*(a^2+E)-(a^2+E+g^2)*(a*p.q+p.v)^2) := by
        change (g*(E*p.q-a*p.v))^2 = _
        linear_combination -(a^2+E)*hp
    _ = _ := by rw [he,b.dot]; unfold E; ring

/-- The strict sign precedes taking the square root. In particular a
zero discriminant cannot represent either marked-site geometry. -/
theorem Selected.root (b : Selected p s) (ha : 0 < a) (hc : K^2+a^2 = 1) :
    0 < 2*s-s^2-g^2 ∧
      g*(1-g^2)*p.q =
        p.cross*(a*g*(1-s) + √((K^2-g^2)*(2*s-s^2-g^2))) := by
  have hh := mul_pos p.gpos (b.orientation ha hc)
  have ht := sq_pos_of_pos hh
  rw [b.root_sq hc] at ht
  have hx : 0 < p.cross := mul_pos (mul_pos (by norm_num) p.αpos) p.βpos
  refine ⟨pos_of_mul_pos_right (pos_of_mul_pos_right ht (sq_nonneg _)) p.cpos.le,?_⟩
  have e := congrArg Real.sqrt (b.root_sq hc)
  rw [Real.sqrt_sq hh.le,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hx.le] at e
  linarith only [e,congrArg (fun r : ℝ => g*p.q*r) hc,
    congrArg (fun r : ℝ => a*g*r) b.dot]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
