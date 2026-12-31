import QubitMeasurements.Seven.TenHexagon

/-!
# Paying for the two outer pairs

The squared gain satisfies a quadratic identity. If the regular line is
exceeded, the transverse product has a strict lower bound proportional to
the gain. Substitution in the single equation gives the other branch with
its height debit still present. This argument needs no change of scale.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

set_option maxHeartbeats 1800000
noncomputable section
variable {a K g : ℝ}

def rise (a g : ℝ) : ℝ := Real.sqrt (a^2+g^2)-a
def priceCap (a g : ℝ) : ℝ := Real.sqrt (g^2 + rise a g ^ 2)
def Pair.gain (p : Pair a K g) : ℝ := p.cost^2-g^2

theorem rise_pos (a : ℝ) (hg : 0 < g) : 0 < rise a g := by
  unfold rise
  apply sub_pos.mpr
  apply Real.lt_sqrt_of_sq_lt
  linarith only [sq_pos_of_pos hg]

theorem rise_eq (a g : ℝ) : rise a g ^ 2 + 2*a*rise a g = g^2 := by
  unfold rise
  linarith only [Real.sq_sqrt (by positivity : 0 ≤ a^2+g^2)]

theorem cap_pos (a : ℝ) (hg : 0 < g) : 0 < priceCap a g := by
  unfold priceCap
  positivity

theorem cap_sq (a g : ℝ) : priceCap a g ^ 2 = g^2 + rise a g ^ 2 :=
  Real.sq_sqrt (by positivity)

namespace Pair
variable (p : Pair a K g)

theorem disk :
    (g^2 - 2*(a*p.q+p.v) - p.q^2)*(K^2-g^2) ≥ p.v^2 := by
  have hd := mul_nonneg (sq_nonneg (p.α^2-p.β^2)) p.cpos.le
  have hs := congrArg (fun r : ℝ => r^2*(K^2-g^2))
    (show p.α^2+p.β^2 = g^2-(a*p.q+p.v) by linarith only [p.single])
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos p.gpos)
  linarith only [hd,hs,p.projection]

theorem height_cap (ha : 0 ≤ a) : p.q ≤ rise a g := by
  have hx := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans p.disk) p.cpos
  have hd := rise_pos a p.gpos
  have hp := p.qpos
  apply le_of_mul_le_mul_left _ (by positivity : 0 < p.q+rise a g+2*a)
  linarith only [hx,p.vnonneg,rise_eq a g]

theorem gain_cap : p.gain + 2*(a*p.q+p.v) ≤ g^2 := by
  unfold gain cost
  linarith only [p.single,sq_nonneg (p.α-p.β)]

theorem gain_eq : p.gain + a*p.q+p.v = 2*p.α*p.β := by
  unfold gain cost
  linarith only [p.single]

theorem quadratic :
    (p.gain^2 + 2*(a*p.q+p.v)*p.gain - g^2*p.q^2)*(K^2-g^2) = g^2*p.v^2 := by
  have hs := congrArg (fun r : ℝ => r^2*(K^2-g^2)) p.gain_eq
  linarith only [hs,p.projection]

theorem regular (ha : 0 ≤ a) (hv : p.v = 0) : p.gain = rise a g * p.q := by
  have hr := mul_pos (rise_pos a p.gpos) p.qpos
  have ht : 0 < p.gain + 2*a*p.q := by
    linarith only [p.gain_eq,hv,mul_pos p.αpos p.βpos,mul_nonneg ha p.qpos.le]
  apply mul_right_cancel₀ (ne_of_gt (add_pos ht hr))
  apply mul_right_cancel₀ p.cpos.ne'
  have h := p.quadratic
  rw [hv] at h
  linear_combination h - p.q^2 * (K^2-g^2) * rise_eq a g

theorem transverse (ha : 0 ≤ a) (h : rise a g * p.q < p.gain) :
    2*p.gain*(K^2-g^2) < g^2*p.v := by
  have hp := mul_pos (rise_pos a p.gpos) p.qpos
  have hv : 0 < p.v := lt_of_le_of_ne p.vnonneg
    (fun h' => h.ne (p.regular ha h'.symm).symm)
  have hs := mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg (add_pos (hp.trans h) hp)
      (show 0 ≤ 2*a*p.q by have := p.qpos; positivity))
  have hh : 0 < p.gain^2 + 2*a*p.q*p.gain - g^2*p.q^2 := by
    linarith only [hs,congrArg (fun r : ℝ => r*p.q^2) (rise_eq a g)]
  apply lt_of_mul_lt_mul_left _ hv.le
  linarith only [mul_pos hh p.cpos,p.quadratic]

theorem adjusted (ha : 0 ≤ a) (h : rise a g * p.q < p.gain) :
    p.gain * (4*K^2-3*g^2) < g^2*(g^2-2*a*p.q) := by
  linarith only [p.transverse ha h, mul_le_mul_of_nonneg_left p.gain_cap (sq_nonneg g)]

theorem branches (ha : 0 ≤ a) :
    p.cost^2 ≤ g^2+rise a g*p.q ∨
      p.cost^2 < g^2 + g^2*(g^2-2*a*p.q)/(4*K^2-3*g^2) := by
  rcases le_or_gt p.gain (rise a g * p.q) with h|h
  · exact .inl (by unfold gain at h; linarith only [h])
  right
  have hd : 0 < 4*K^2-3*g^2 := by linarith only [p.cpos,sq_nonneg g]
  have hi := (lt_div_iff₀ hd).mpr (p.adjusted ha h)
  unfold gain at hi
  linarith only [hi]

theorem tangent (ha : 0 ≤ a) (h : p.gain ≤ rise a g*p.q) (l : ℝ)
    (hl : 2*l*priceCap a g ≤ rise a g) :
    p.cost ≤ priceCap a g - l*(rise a g - p.q) := by
  have hh := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (p.height_cap ha))
  apply le_of_mul_le_mul_left _ (cap_pos a p.gpos)
  unfold gain at h
  linarith only [hh,h,cap_sq a g,sq_nonneg (p.cost-priceCap a g)]

end Pair
end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
