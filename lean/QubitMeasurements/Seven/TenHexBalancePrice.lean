import QubitMeasurements.Seven.TenHexBalance
import QubitMeasurements.Seven.TenHexCoupledWindow

/-! Remove both outer payments from the balance law for mask 748.
Only the marked pair, merged lengths, axial data and ξ enter the result. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3200000

theorem eliminate_outer {C W P T d r B a k m q v U V' : ℝ}
    (ht : 0 < T) (hr : 0 < r)
    (hb : C*m = T*(W*(2*r^2+a*q)+P*v))
    (hl : d*m = 2*r^2*T*V')
    (hv : d*v = 2*r^2*U)
    (hq : B*d*q = r^2*k) :
    2*B*C*V' = W*(2*B*d+a*k) + 2*B*P*U := by
  apply mul_left_cancel₀ (mul_pos ht (sq_pos_of_pos hr)).ne'
  linear_combination (B*d)*hb - (B*C)*hl + (B*T*P)*hv + (T*W*a)*hq

theorem Coupled.marked_balance {z : ℝ} (b : Coupled z) (hb : Balanced b.toFrame) :
    2*(b.marked.α*b.marked.β)*((b.K^2-b.h^2)*b.h*b.K) *
      (b.marked.β*(b.s-b.ξ*b.marked.β)) =
    (b.K^2-b.h^2)*b.g*b.z *
      (2*(b.marked.α*b.marked.β)*(b.ξ-b.marked.cost) +
        b.a*(b.marked.cost*b.marked.q-2*b.marked.α*b.marked.β*b.ξ*(b.a+b.marked.q))) +
    2*(b.marked.α*b.marked.β)*(b.K*b.g*(b.h*b.g+b.K*b.z)) *
      (b.marked.α*(b.s-b.ξ*b.marked.α)) := by
  have ht : 0 < b.g^2+b.left.α^2-b.left.β^2 := by
    linarith only [b.left.single,b.left.vnonneg,sq_pos_of_pos b.left.αpos,
      mul_pos b.apos b.left.qpos]
  refine eliminate_outer (m := b.g^2*b.left.q*b.right.q)
    (q := b.right.q) (v := b.right.v) ht b.right.αpos ?_ ?_ ?_ ?_
  · unfold Balanced at hb
    linarith only [hb]
  · linarith only [b.left_eq]
  · linarith only [b.right_eq]
  · linarith only [b.toSeam.payment]

theorem balanced_window {x : Fin 7 → V} (h : Model site748 x) (hb : benchmark ≤ normSum x) :
    ∃ s : Coupled (normSum x), Window s.toFrame ∧ Balanced s.toFrame := by
  have w : Live x S748 := ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨u,s,ξ,μ,hr⟩ := h.2.2.2
  obtain ⟨L,M,hm⟩ := w.extract loose_inputs
  obtain ⟨e,he⟩ := hm.fixedCoupled w hr
  exact ⟨e,he.symm ▸ same_frame (by simp [sites]) h hb hm,he.symm ▸ hm.balance w⟩

theorem balance_compare (h : ∀ {z : ℝ} (s : Coupled z),
    Window s.toFrame → Balanced s.toFrame → z < R 7) :
    Nine.Canonical (· < R 7) 3298542355795 := by
  apply (exclusion_iff site748).mpr
  intro y hy
  rcases lt_or_ge (normSum y) benchmark with h'|h'
  · exact h'.trans_le benchmark_le_R
  obtain ⟨e,he,hb⟩ := balanced_window hy h'
  exact h e he hb

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
