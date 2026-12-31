import QubitMeasurements.Seven.TenHexBridge

/-! At 748 the two priced vertices differ by exactly twice column 5.
The chord pins the price even though neither replacement at the second
vertex is tight. The absent triple gives a strict joint height bound. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Sparse (normal)
open Displacement
open Thirteen.A4 (row)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2500000

structure Seam (L : ℝ) extends Loose L where
  joint : a + marked.q + (left.q+right.q) < 1
  side : right.α < 1
  chord : (ξ-marked.cost)^2 = right.α^2*(ξ^2-2*ξ*marked.cost+2*s)

theorem Seam.radical {z : ℝ} (s : Seam z) :
    (1-s.right.α^2)*(s.ξ-s.marked.cost)^2 =
      s.right.α^2*(2*s.s-s.marked.cost^2) := by
  linarith only [s.chord]

theorem Seam.payment {z : ℝ} (s : Seam z) :
    s.marked.α*s.marked.β*s.ξ*(2*s.right.α^2*(s.a+s.marked.q)+s.right.q) =
      s.marked.cost*(s.right.α^2*s.marked.q+s.marked.α*s.marked.β*s.right.q) := by
  apply mul_left_cancel₀ (sub_pos.mpr s.above).ne'
  linear_combination s.right.α^2*s.axial + s.marked.α*s.marked.β*s.right.q*s.chord

variable {x u : Fin 7 → V} {L M : V} {s ξ μ : ℝ}

theorem chord748 (x : Fin 7 → V) :
    normal x 3 5 - normal x 3 7 = (2 : ℝ) • x 5 := by
  rw [oriented5,oriented7]
  module

theorem chord_sq748 (x : Fin 7 → V) :
    ‖normal x 3 5 - normal x 3 7‖^2 = 4*‖x 5‖^2 := by
  rw [chord748,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

theorem Ready.strict_joint (h : Ready x 7 false L M) (ht : ‖row x 21‖^2 < 1) :
    h.frame.a + h.frame.marked.q + (h.frame.left.q+h.frame.right.q) < 1 := by
  have hn : ‖normal x 3 21‖ < 1 := by
    rw [normal,norm_units_zsmul]
    apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
    simpa using ht
  have he : inner ℝ (normal x 3 21) (x 0) = ‖x 0‖*(h.frame.a+h.frame.marked.q+
      (h.frame.left.q+h.frame.right.q)) := by
    change inner ℝ (normal x 3 21) (x 0) = ‖x 0‖*(‖x 0‖+height (x 0) (x 3-x 4)+
      (height (x 0) (x 1-x 2)+height (x 0) (x 5-x 6)))
    rw [oriented21,inner_add_left,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
      height_eq _ (h.pos 0),height_eq _ (h.pos 0),height_eq _ (h.pos 0)]
    ring
  apply lt_of_mul_lt_mul_left _ (h.pos 0).le
  rw [← he,mul_one]
  exact lt_of_le_of_lt ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    (by simpa using mul_lt_mul_of_pos_right hn (h.pos 0))

theorem Ready.fixedSeam (h : Ready x 7 false L M)
    (hc : maxSignedSum x ≤ 1) (ht : ‖row x 21‖^2 < 1)
    (hr : Reduced x u S748 3 4 7 5 s ξ μ) :
    ∃ e : Seam (normSum x), e.toFrame = h.frame := by
  obtain ⟨ha,hb⟩ := hr.free native748.2.1 native748.2.2
  let z : Loose (normSum x) :=
    ⟨h.frame,h.left_status,h.right_status,h.budget hc h.loose,ξ,s,
      hr.prices.strict,ha,hb,hr.sq.symm.trans_le hr.prices.norm,
      hr.length.symm,h.chord hr h.loose⟩
  refine ⟨⟨z,h.strict_joint ht,?_,?_⟩,rfl⟩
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

theorem Ready.formSeam (h : Ready x 7 false L M)
    (hc : maxSignedSum x ≤ 1) (ht : ‖row x 21‖^2 < 1)
    (hr : Reduced x u S748 3 4 7 5 s ξ μ) :
    Nonempty (Seam (normSum x)) := by
  obtain ⟨e,_⟩ := h.fixedSeam hc ht hr
  exact ⟨e⟩

theorem seam_frame (h : Model site748 x) : Nonempty (Seam (normSum x)) := by
  obtain ⟨hc,he,hp,u,s,ξ,μ,hr⟩ := h
  have w : Live x S748 := ⟨hc,he,hp⟩
  obtain ⟨L,M,hm⟩ := w.extract loose_inputs
  exact hm.formSeam hc (w.spare (by decide : (21 : Fin 64) ∉ S748)) hr

theorem seam_compare (h : ∀ {z : ℝ}, Seam z → z < R 7) :
    Nine.Canonical (· < R 7) 3298542355795 := by
  apply (exclusion_iff site748).mpr
  intro y hy
  obtain ⟨f⟩ := seam_frame hy
  exact h f

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
