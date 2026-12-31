import QubitMeasurements.Seven.TenJBox

/-! A split keeps its midpoint in both closed children. The boolean verifies
the geometric traversal only. Every retained leaf also requires a separate
polynomial proof for each of its three closed axial bands. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube

inductive Axis where
  | k | r | w

def Box.halve (c : Box) : Axis → Box × Box
  | .k => ({c with K := (c.k+c.K)/2}, {c with k := (c.k+c.K)/2})
  | .r => ({c with R := (c.r+c.R)/2}, {c with r := (c.r+c.R)/2})
  | .w => ({c with W := (c.w+c.W)/2}, {c with w := (c.w+c.W)/2})

variable {a K z k r b w : ℝ} {c : Box}

theorem Box.cover (j : Axis) (g : c.InBox k r w) :
    (c.halve j).1.InBox k r w ∨ (c.halve j).2.InBox k r w := by
  obtain ⟨u,v,x,y,p,q⟩ := g
  cases j with
  | k =>
    rcases le_total k (↑((c.k+c.K)/2) : ℝ) with h|h
    · exact .inl ⟨u,h,x,y,p,q⟩
    · exact .inr ⟨h,v,x,y,p,q⟩
  | r =>
    rcases le_total r (↑((c.r+c.R)/2) : ℝ) with h|h
    · exact .inl ⟨u,v,x,h,p,q⟩
    · exact .inr ⟨u,v,h,y,p,q⟩
  | w =>
    rcases le_total w (↑((c.w+c.W)/2) : ℝ) with h|h
    · exact .inl ⟨u,v,x,y,p,h⟩
    · exact .inr ⟨u,v,x,y,h,q⟩

inductive Plan where
  | cut
  | pay (p q t : ℕ)
  | join (j : Axis) (lo hi : Plan)

namespace Plan

def ok (c : Box) : Plan → Bool
  | .cut => decide c.Guard
  | .pay p q t => decide (0 < p ∧ 0 < q ∧ 0 < t)
  | .join j lo hi => lo.ok (c.halve j).1 && hi.ok (c.halve j).2

def tally : Plan → ℕ × ℕ
  | .cut => (1,0)
  | .pay _ _ _ => (0,1)
  | .join _ lo hi => (lo.tally.1+hi.tally.1,lo.tally.2+hi.tally.2)

def Prices (p q t : ℕ) (k r w : ℝ) : Prop :=
  let b := r+w*(1-r)
  Strip (77/1000) (3/10) k r b w (p/1000) ∧
  Strip (3/10) (7/20) k r b w (q/1000) ∧
  Strip (7/20) (2/5) k r b w (t/1000)

def SignsOn (c : Box) : Plan → Prop
  | .cut => True
  | .pay p q t => ∀ k r w : ℝ, c.InBox k r w → Prices p q t k r w
  | .join j lo hi => lo.SignsOn (c.halve j).1 ∧ hi.SignsOn (c.halve j).2

theorem sound {plan : Plan} (hc : Cube a K z k r b w)
    (g : c.InBox k r w) (ho : plan.ok c = true) (h : plan.SignsOn c) :
    Triple k r b w := by
  induction plan generalizing c with
  | cut =>
    simp only [ok,decide_eq_true_eq] at ho
    exact (ho.reject hc g).elim
  | pay p q t =>
    rw [SignsOn] at h
    obtain ⟨h₁,h₂,h₃⟩ := h k r w g
    rw [hc.link]
    exact ⟨⟨_,h₁⟩,⟨_,h₂⟩,⟨_,h₃⟩⟩
  | join j lo hi left right =>
    rw [ok,Bool.and_eq_true] at ho
    rw [SignsOn] at h
    rcases Box.cover j g with hl|hr
    · exact left hl ho.1 h.1
    · exact right hr ho.2 h.2

def start : Box := ⟨27/100,8/5,0,1,0,1⟩

theorem initial (hc : Cube a K z k r b w) : start.InBox k r w := by
  unfold Box.InBox start
  push_cast
  exact ⟨hc.low.le,hc.high.le,hc.left.le,(hc.order.trans_le hc.top).le,hc.share.le,hc.weak⟩

theorem false_prune : ok start .cut = false := by decide +kernel

theorem zero_price : ok start (.pay 100 0 400) = false := by decide +kernel

end Plan
end QubitSettings.Seven.Census.Deletion.Ten.Hexagon.Joint.FlowCube
