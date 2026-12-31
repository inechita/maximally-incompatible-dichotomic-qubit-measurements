import QubitMeasurements.Seven.TenJDomain

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint

noncomputable section
open Compression
set_option maxHeartbeats 3400000

def factor (Z P s : ℝ) := (1-Z)*s*(s-P)
def debit (Z f b P s : ℝ) := 2*(s-f*b)*(s*(1-Z)-(f*b-P*s)*(1-s))

/-- Linear upper bound in the axial height sum. -/
theorem young {Z s z a H A Y B l : ℝ} (hz : z^2 = Z)
    (hc : 0 ≤ 1-a^2-Z) (hd : 0 ≤ 2*s-s^2-Z) (hh : 0 < H)
    (he : z*(A*B+a*Y) = H*√((1-a^2-Z)*(2*s-s^2-Z))) :
    2*A*l*Z*B ≤ H*(l^2*Z*(1-a^2-Z)+(2*s-s^2-Z))-2*l*Z*a*Y := by
  subst Z
  have h : 2*l*z*√((1-a^2-z^2)*(2*s-s^2-z^2)) ≤
      l^2*z^2*(1-a^2-z^2)+(2*s-s^2-z^2) := by
    rw [Real.sqrt_mul hc]
    have hu := sq_nonneg (l*z*√(1-a^2-z^2)-√(2*s-s^2-z^2))
    rw [sub_sq,mul_pow,Real.sq_sqrt hc,Real.sq_sqrt hd] at hu
    linarith only [hu]
  linarith only [mul_le_mul_of_nonneg_left h hh.le,congrArg (fun r => 2*l*z*r) he]

variable {L l p V M N : ℝ}

def scale (Z P s l : ℝ) := 2*factor Z P s*l*Z
def limit (a Z f b P s l : ℝ) :=
  headroom f b P s*(l^2*Z*(1-a^2-Z)+(2*s-s^2-Z))-2*l*Z*a*debit Z f b P s

theorem height_bound (e : Flow L) (hl : 0 < l) :
    let b := e.marked.β
    let P := e.marked.cross
    let s := b*e.ξ
    let M := scale (e.z^2) P s l
    0 < M ∧ M*(e.left.q+e.right.q) ≤ limit e.a (e.z^2) e.marked.cost b P s l := by
  have hz : 0 < 1-e.a^2-e.z^2 := by linarith only [e.circle,e.marked.cpos]
  have h1 : 0 < 1-e.z^2 := by linarith only [hz,sq_nonneg e.a]
  have h2 := mul_pos e.marked.βpos ((add_pos e.marked.αpos e.marked.βpos).trans e.law.price)
  have h3 : 0 < e.marked.β*e.ξ-e.marked.cross := by
    unfold Pair.cross
    linarith only [mul_pos e.marked.βpos (sub_pos.mpr
      (show 2*e.marked.α < e.ξ by linarith only [e.order,e.lower]))]
  refine ⟨mul_pos (mul_pos (mul_pos (by norm_num) (mul_pos (mul_pos h1 h2) h3)) hl)
    (sq_pos_of_pos e.marked.gpos),?_⟩
  apply young (z := e.z) rfl hz.le (e.select.root e.apos e.circle).1.le
  · apply mul_pos
    · apply mul_pos (by norm_num)
      linarith only [mul_lt_mul_of_pos_left e.law.price e.marked.βpos]
    · linarith only [mul_pos e.marked.βpos e.law.factor]
  · have he := e.j_identity 1
    dsimp only [liftPay] at he
    dsimp only [factor,debit]
    linarith only [he]

def surplus (a f V p M N : ℝ) :=
  2*p*M*((47767/25000-f-a)^2-V+4*a^2) - (V+p^2-4*a*p)*N

theorem sufficient (e : Flow L) (w : Window e.toFrame) (hl : benchmark ≤ L)
    (hp : 0 < p) (hm : 0 < M) (hn : M*(e.left.q+e.right.q) ≤ N)
    (hv : (Compression.mass e.a e.g+Compression.mass e.a e.h)^2 ≤ V)
    (hs : 0 ≤ surplus e.a e.marked.cost V p M N) : False := by
  let X := Compression.mass e.a e.g + Compression.mass e.a e.h
  have hr := (Envelope.forced w hl).left
  have hh : 0 ≤ X-2*e.a := by
    unfold X Compression.mass
    linarith only [rise_pos e.a e.left.gpos,rise_pos e.a e.right.gpos]
  have hu : 2*p*(X-2*e.a) ≤ V+p^2-4*e.a*p := by
    change X^2 ≤ V at hv
    linarith only [hv,sq_nonneg (X-p)]
  have ht := Thirteen.A4.benchmark_lower.trans_le hl
  have hg : (47767/25000-e.marked.cost-e.a)^2 < (e.left.cost+e.right.cost)^2 := by
    apply pow_lt_pow_left₀ _ _ (by decide : (2 : ℕ) ≠ 0)
    · linarith only [ht,e.score]
    · linarith only [w.axis.2,w.marked.2.2.2]
  have hc := joint_rises e hr
  change (e.left.cost+e.right.cost)^2 ≤ X^2-4*e.a^2+(X-2*e.a)*(e.left.q+e.right.q) at hc
  change X^2 ≤ V at hv
  have htc : (47767/25000-e.marked.cost-e.a)^2-V+4*e.a^2 < (X-2*e.a)*(e.left.q+e.right.q) := by
    linarith only [hg,hc,hv]
  have hpm := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hp) hm
  have ho := mul_nonneg (mul_pos (by norm_num : (0:ℝ)<2) hp).le hh
  unfold surplus at hs
  linarith only [hs,mul_lt_mul_of_pos_left htc hpm,
    mul_le_mul hu hn (mul_pos hm (add_pos e.left.qpos e.right.qpos)).le (ho.trans hu)]

end
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint
