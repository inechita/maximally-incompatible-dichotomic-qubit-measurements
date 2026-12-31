import QubitMeasurements.Seven.TenHexSeamGram

/-! The projected-height relation and the positive tilt both use
the actual second vertex. No axis, tilt or length is dropped. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement
open Thirteen.A4 (row)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3200000

structure Coupled (L : ℝ) extends Seam L where
  right_eq : (ξ-marked.cost)*right.v =
    2*right.α^2*marked.α*(s-ξ*marked.α)
  left_eq : (ξ-marked.cost)*g^2*left.q*right.q =
    2*right.α^2*(g^2+left.α^2-left.β^2)*marked.β*(s-ξ*marked.β)

variable {x u : Fin 7 → V} {L M : V} {s ξ μ : ℝ}

theorem Ready.fixedCoupled (h : Ready x 7 false L M)
    (w : Live x S748)
    (hr : Reduced x u S748 3 4 7 5 s ξ μ) :
    ∃ e : Coupled (normSum x), e.toFrame = h.frame := by
  have hc := w.cap
  have ht := w.spare (by decide : (21 : Fin 64) ∉ S748)
  have hμ : ξ-(‖x 3‖+‖x 4‖) = 2*μ*‖x 5‖^2 := by
    have e := hr.prices.chord
    rw [chord_sq748] at e
    linarith only [e]
  obtain ⟨ha,hb⟩ := hr.free native748.2.1 native748.2.2
  let z : Loose (normSum x) :=
    ⟨h.frame,h.left_status,h.right_status,h.budget hc h.loose,ξ,s,
      hr.prices.strict,ha,hb,hr.sq.symm.trans_le hr.prices.norm,
      hr.length.symm,h.chord hr h.loose⟩
  refine ⟨⟨⟨z,h.strict_joint ht,?_,?_⟩,?_,?_⟩,rfl⟩
  · have hs := (hr.root (h.pos 3)).2.1
    unfold chordSq at hs
    rw [chord_sq748] at hs
    change ‖x 5‖ < 1
    apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
    linarith only [hs]
  · have hp := hr.prices.elimination
    have hh := hr.prices.chord
    rw [hr.sq] at hp
    rw [chord_sq748] at hh
    change (ξ-(‖x 3‖+‖x 4‖))^2 = ‖x 5‖^2 * (ξ^2 - 2*ξ*(‖x 3‖+‖x 4‖) + 2*s)
    linear_combination ‖x 5‖^2 * hp - (ξ-(‖x 3‖+‖x 4‖))/2 * hh
  · change (ξ-(‖x 3‖+‖x 4‖))*h.frame.right.v = 2*‖x 5‖^2*‖x 3‖*(s-ξ*‖x 3‖)
    rw [hμ,h.right_edge w]
    linear_combination (2*‖x 5‖^2) * (forced748 w hr).1
  · change (ξ-(‖x 3‖+‖x 4‖))*‖x 1+x 2‖^2*height (x 0) (x 1-x 2)*height (x 0) (x 5-x 6) =
      2*‖x 5‖^2*(‖x 1+x 2‖^2+‖x 1‖^2-‖x 2‖^2)*‖x 4‖*(s-ξ*‖x 4‖)
    rw [hμ]
    linear_combination (2*μ*‖x 5‖^2) * (h.left_edge w) +
      (2*‖x 5‖^2*(‖x 1+x 2‖^2+‖x 1‖^2-‖x 2‖^2)) * (forced748 w hr).2

theorem coupled_frame (h : Model site748 x) : Nonempty (Coupled (normSum x)) := by
  obtain ⟨hc,he,hp,u,s,ξ,μ,hr⟩ := h
  have w : Live x S748 := ⟨hc,he,hp⟩
  obtain ⟨L,M,hm⟩ := w.extract loose_inputs
  obtain ⟨e,_⟩ := hm.fixedCoupled w hr
  exact ⟨e⟩

theorem coupled_compare (h : ∀ {z : ℝ}, Coupled z → z < R 7) :
    Nine.Canonical (· < R 7) 3298542355795 := by
  apply (exclusion_iff site748).mpr
  intro y hy
  obtain ⟨f⟩ := coupled_frame hy
  exact h f

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
