import QubitMeasurements.Seven.TenHexProfile

/-! Transfer each exposed single to scalar data with exact lengths.
The orientation of each midpoint is chosen from its actual contact. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Sparse (normal)
open Displacement (Reduced)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2600000

variable {x u : Fin 7 → V} {p q : Fin 64} {flow : Bool} {L M : V}
  {S : Finset (Fin 64)} {B s ξ μ : ℝ}

noncomputable def Ready.frame (h : Ready x p flow L M) : Frame (normSum x) := by
  have ht := h.plane
  have hL : 0 < ‖L‖^2 := by
    linarith only [h.triL.rad,ht.left.rad,ht.midpoints.1]
  have hM : 0 < ‖M‖^2 := by
    linarith only [h.triM.rad,ht.marked.rad,ht.midpoints.2.1]
  have hR : 0 < ‖-((x 1+x 2)-(x 3+x 4))‖^2 := by
    rw [norm_neg]
    exact ht.midpoints.2.2
  refine ⟨‖x 0‖,radial (x 0),‖x 1+x 2‖,‖x 3+x 4‖,‖x 5+x 6‖,
    h.pos 0,ht.radius.1,ht.radius.2,ht.relation,
    makePair h.left h.triL (h.pos 0) ht.radius.2 (h.pos 1) (h.pos 2) hL,
    makePair h.marked h.triM (h.pos 0) ht.radius.2 (h.pos 3) (h.pos 4) hM,
    makePair h.right (reversed ht.right) (h.pos 0) ht.radius.2 (h.pos 5) (h.pos 6) hR,?_,?_⟩
  · exact (h.marked.geometry h.triM (h.pos 0)).2.2.1
  · change normSum x = ‖x 0‖ + (‖x 1‖+‖x 2‖) + (‖x 3‖+‖x 4‖) + (‖x 5‖+‖x 6‖)
    rw [normSum,Fin.sum_univ_seven]
    ring

theorem Ready.left_status (h : Ready x p flow L M) :
    if !flow then h.frame.left.v = 0 else 0 < h.frame.left.v :=
  (h.left.geometry h.triL (h.pos 0)).2.2.1

theorem Ready.right_status (h : Ready x p flow L M) :
    if flow then h.frame.right.v = 0 else 0 < h.frame.right.v :=
  (h.right.geometry (reversed h.plane.right) (h.pos 0)).2.2.1

def Second (x : Fin 7 → V) (q : Fin 64) (B : ℝ) : Prop :=
  inner ℝ (normal x 3 q) (x 0) = ‖x 0‖*(‖x 0‖+height (x 0) (x 3-x 4)+B)

theorem Ready.triple (h : Ready x p true L M) :
    Second x 21 (h.frame.left.q+h.frame.right.q) := by
  change Second x 21 (height (x 0) (x 1-x 2)+height (x 0) (x 5-x 6))
  unfold Second
  rw [oriented21,inner_add_left,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
    height_eq _ (h.pos 0),height_eq _ (h.pos 0),height_eq _ (h.pos 0)]
  ring

theorem Ready.loose (h : Ready x p false L M) :
    Second x 5 h.frame.right.q := by
  change Second x 5 (height (x 0) (x 5-x 6))
  unfold Second
  rw [oriented5,inner_add_left,inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,
    h.plane.left.yd,height_eq _ (h.pos 0),height_eq _ (h.pos 0)]
  ring

theorem Ready.budget (h : Ready x p flow L M)
    (hc : maxSignedSum x ≤ 1) (hb : Second x q B) :
    h.frame.a + h.frame.marked.q + B ≤ 1 := by
  have hn : ‖normal x 3 q‖ ≤ 1 := by
    rw [normal,norm_units_zsmul]
    exact maxSignedSum_le_iff.mp hc (Slack.word q)
  change ‖x 0‖ + height (x 0) (x 3-x 4) + B ≤ 1
  apply le_of_mul_le_mul_left _ (h.pos 0)
  unfold Second at hb
  rw [← hb,mul_one]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg (x 0))))

theorem Ready.chord (h : Ready x p flow L M)
    (hr : Reduced x u S 3 4 p q s ξ μ) (hb : Second x q B) :
    h.frame.marked.α*h.frame.marked.β*(ξ^2-2*ξ*h.frame.marked.cost+2*s)*B =
      (ξ-h.frame.marked.cost)*(h.frame.marked.cost*h.frame.marked.q -
        2*h.frame.marked.α*h.frame.marked.β*ξ*(h.frame.a+h.frame.marked.q)) := by
  have hp : inner ℝ (normal x 3 p) (x 0) = ‖x 0‖*(‖x 0‖+height (x 0) (x 3-x 4)) := by
    rw [h.first,inner_add_left,inner_add_left,h.triM.cd,
      real_inner_self_eq_norm_sq,height_eq _ (h.pos 0)]
    ring
  have ha := hr.axial (x 0) h.triM.yd
  unfold Second at hb
  rw [inner_sub_left (normal x 3 q),hb,hp,height_eq (x 3-x 4) (h.pos 0)] at ha
  change ‖x 3‖*‖x 4‖*(ξ^2-2*ξ*(‖x 3‖+‖x 4‖)+2*s)*B =
    (ξ-(‖x 3‖+‖x 4‖))*((‖x 3‖+‖x 4‖)*height (x 0) (x 3-x 4) -
      2*‖x 3‖*‖x 4‖*ξ*(‖x 0‖+height (x 0) (x 3-x 4)))
  apply mul_left_cancel₀ (h.pos 0).ne'
  linarith only [ha]

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
