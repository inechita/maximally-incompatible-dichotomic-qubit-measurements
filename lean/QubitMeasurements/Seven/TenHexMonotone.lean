import QubitMeasurements.Seven.TenHexRoot

/-! Eliminate the marked tilt and height from the chord equation. The
remaining payment is strictly decreasing in the axis length at fixed
marked data. This applies to both types of replacement and gives a
closed endpoint test for an entire axial interval. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon
noncomputable section
set_option maxHeartbeats 2400000

variable {a K g s ξ z X B : ℝ} {p : Pair a K g}

def Pair.debit (p : Pair a K g) (s ξ : ℝ) : ℝ :=
  (ξ-p.cost)*(1-s)+ξ*(s-(p.α^2+p.β^2))

def Pair.allowance (p : Pair a K g) (s ξ u : ℝ) : ℝ :=
  (p.cost-p.cross*ξ)*√((1-u^2-g^2)*(2*s-s^2-g^2))-u*g*p.debit s ξ

theorem Selected.debit_eq (h : Selected p s) (ξ : ℝ) :
    p.debit s ξ = ξ*(1-g^2)-(p.cost-p.cross*ξ)*(1-s) := by
  unfold Pair.debit
  linear_combination -ξ*p.single + ξ*h.dot

theorem Selected.debit_pos (h : Selected p s) (ha : 0 < a) (hx : p.cost < ξ) :
    0 < p.debit s ξ := by
  have hv := add_pos_of_pos_of_nonneg (mul_pos ha p.qpos) p.vnonneg
  rw [h.dot] at hv
  have hp : 0 < p.cross := mul_pos (mul_pos (by norm_num) p.αpos) p.βpos
  have he := pos_of_mul_pos_right hv hp.le
  exact add_pos (mul_pos (sub_pos.mpr hx) he)
    (mul_pos ((add_pos p.αpos p.βpos).trans hx) (sub_pos.mpr h.major))

/-- A single equation for the sum of both outer heights in a flow,
or for the right height alone when the second replacement is loose. -/
structure Chord (p : Pair a K g) (s ξ X B : ℝ) : Prop where
  marked : Selected p s
  apos : 0 < a
  circle : K^2+a^2 = 1
  price : p.cost < ξ
  multiplier : 0 < X
  outer : 0 < B
  equation : X*B = (ξ-p.cost)*(p.cost*p.q - p.cross*ξ*(a+p.q))

theorem Flow.law (b : Flow z) :
    Chord b.marked (b.marked.β*b.ξ) b.ξ
      (b.marked.α*b.marked.β*b.ξ*(b.ξ-2*b.marked.α)) (b.left.q+b.right.q) := by
  have h : b.marked.cost < b.ξ := by
    unfold Pair.cost
    linarith only [b.order,b.lower]
  have ht := (add_pos b.marked.αpos b.marked.βpos).trans h
  refine ⟨b.select,b.apos,b.circle,h,?_,add_pos b.left.qpos b.right.qpos,b.axial⟩
  exact mul_pos (mul_pos (mul_pos b.marked.αpos b.marked.βpos) ht)
    (by linarith only [b.lower,b.order])

theorem Loose.law (b : Loose z) :
    Chord b.marked b.s b.ξ
      (b.marked.α*b.marked.β*(b.ξ^2-2*b.ξ*b.marked.cost+2*b.s)) b.right.q := by
  have ht := (add_pos b.marked.αpos b.marked.βpos).trans b.above
  refine ⟨b.select,b.apos,b.circle,b.above,?_,b.right.qpos,b.axial⟩
  apply mul_pos (mul_pos b.marked.αpos b.marked.βpos)
  have he := mul_lt_mul_of_pos_left b.above ht
  unfold Pair.cost at he ⊢
  linarith only [b.low,b.high,he]

theorem Chord.factor (c : Chord p s ξ X B) :
    0 < p.cost - p.cross*ξ := by
  have he := mul_pos c.multiplier c.outer
  rw [c.equation] at he
  have hh := pos_of_mul_pos_right he (sub_pos.mpr c.price).le
  have hp : 0 < p.cross := mul_pos (mul_pos (by norm_num) p.αpos) p.βpos
  have ht := (add_pos p.αpos p.βpos).trans c.price
  apply pos_of_mul_pos_left _ p.qpos.le
  linarith only [hh,mul_pos (mul_pos hp ht) c.apos]

theorem Chord.identity (c : Chord p s ξ X B) :
    g*(1-g^2)*X*B = (ξ-p.cost)*p.cross*p.allowance s ξ a := by
  have e := (c.marked.root c.apos c.circle).2
  have hK : 1-a^2 = K^2 := by linarith only [c.circle]
  unfold Pair.allowance
  rw [hK,c.marked.debit_eq]
  linear_combination (g*(1-g^2))*c.equation + (ξ-p.cost)*(p.cost-p.cross*ξ)*e

theorem Chord.antitone (c : Chord p s ξ X B) :
    StrictAntiOn (p.allowance s ξ) (Set.Ici 0) := by
  intro r hr t _ hrt
  have hg := (c.marked.root c.apos c.circle).1
  have hrt' := pow_le_pow_left₀ (show 0 ≤ r from hr) hrt.le 2
  have hr' := Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (sub_le_sub (sub_le_sub_left hrt' 1) (le_refl (g^2))) hg.le)
  unfold Pair.allowance
  have hi := mul_le_mul_of_nonneg_left hr' c.factor.le
  have hj := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hrt p.gpos)
    (c.marked.debit_pos c.apos c.price)
  linarith only [hi,hj]

theorem Chord.endpoint (c : Chord p s ξ X B) {u t : ℝ}
    (hu : 0 ≤ u) (ha : u ≤ a)
    (h : (ξ-p.cost)*p.cross*p.allowance s ξ u ≤ g*(1-g^2)*X*t) : B ≤ t := by
  have hp : 0 < p.cross := mul_pos (mul_pos (by norm_num) p.αpos) p.βpos
  have he : 0 < 1-g^2 := by linarith only [c.circle,p.cpos,sq_nonneg a]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos p.gpos he) c.multiplier)
  rw [c.identity]
  exact (mul_le_mul_of_nonneg_left (c.antitone.antitoneOn hu c.apos.le ha)
    (mul_pos (sub_pos.mpr c.price) hp).le).trans h

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
