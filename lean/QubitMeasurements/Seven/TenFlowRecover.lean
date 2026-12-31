import QubitMeasurements.Seven.TenFlowSide

/-! The marked stationarity price determines both transverse projections
of the sum of the two exterior differences. Work in cap units throughout. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement
open Thirteen.Doubled (Tri)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3200000

theorem split_height {N A H M : V} (t : Tri N M A) (ha : 0 < ‖A‖)
    (hh : 0 < ‖H‖) (he : inner ℝ H A = 0) (X : V) :
    ‖N‖^2*‖M‖^2*height H X = ‖M‖^2*height H N*inner ℝ X N +
      ‖N‖^2*height H M*inner ℝ M X := by
  have u : Tri N A M := ⟨t.yd,t.yc,by rw [real_inner_comm,t.cd],by linarith only [t.rad]⟩
  have e := polarize_flat (X := X) u (sq_pos_of_pos ha) (show inner ℝ A H = 0 by
    rw [real_inner_comm,he])
  rw [real_inner_comm X H,real_inner_comm X N,height_eq N hh,
    height_eq M hh,height_eq X hh] at e
  apply mul_left_cancel₀ hh.ne'
  linarith only [e]

noncomputable def nPay (α β ξ μ : ℝ) := (ξ/μ)*α*(β-α)
noncomputable def mPay (α β ξ μ v c : ℝ) :=
  ((α+β)/(2*α*β*μ)-ξ/μ)*v-(ξ/μ-1)*c

variable {L M : V} {x u : Fin 7 → V} {p : Fin 64}
  {S : Finset (Fin 64)} {s ξ μ : ℝ}

theorem Ready.mark_orientation (h : Ready x p true L M) (hp : p = 7 ∨ p = 52) :
    M = (x 1+x 2)-(x 5+x 6) ∨ M = -((x 1+x 2)-(x 5+x 6)) := by
  have he := h.first
  rcases hp with rfl|rfl
  · left
    rw [oriented7] at he
    exact add_left_cancel (a := x 3-x 4) (by rw [← add_right_cancel he]; abel)
  · right
    rw [oriented52] at he
    exact add_left_cancel (a := x 3-x 4) (by rw [← add_right_cancel he]; abel)

theorem Ready.marked_pay (h : Ready x p true L M)
    (hr : Reduced x u S 3 4 p 21 s ξ μ) :
    inner ℝ M ((x 1-x 2)+(x 5-x 6)) =
      mPay ‖x 3‖ ‖x 4‖ ξ μ h.frame.marked.v (‖M‖^2) := by
  rw [h.flow_vector hr]
  simp only [inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    h.triM.cd]
  have hn : inner ℝ M (x 3+x 4) = 0 := by rw [real_inner_comm,h.triM.yc]
  rw [inner_add_right] at hn
  change _ = mPay _ _ _ _ (inner ℝ M (x 3-x 4)) _
  rw [mPay,inner_sub_right,hn]
  ring

/-- c is the squared marked midpoint length. The sign of the marked
single is independent of the sign chosen at the left single. -/
def Shadow (g z h K n m r : ℝ) : Prop :=
  let c := K^2-z^2
  let k := g*z/K
  let d := h+k
  z^2*c*r = -c*k*n + z^2*(-d)*m ∨ z^2*c*r = -c*k*n + z^2*d*m

theorem Ready.shadow (w : Ready x p true L M) (hp : p = 7 ∨ p = 52)
    (hr : Reduced x u S 3 4 p 21 s ξ μ)
    (hi : ¬ Active S 21 3) (hj : Active S 21 4) :
    Shadow w.frame.g w.frame.z w.frame.h w.frame.K (nPay ‖x 3‖ ‖x 4‖ ξ μ)
      (mPay ‖x 3‖ ‖x 4‖ ξ μ w.frame.marked.v (w.frame.K^2-w.frame.z^2))
      (height (x 5+x 6) ((x 1-x 2)+(x 5-x 6))) := by
  let J := x 1+x 2
  let N := x 3+x 4
  let H := x 5+x 6
  let A := x 0
  let X := (x 1-x 2)+(x 5-x 6)
  have k : radial A^2-‖N‖^2 = ‖M‖^2 := by
    unfold A N
    linarith only [w.triM.rad,w.plane.radius.2]
  have hh : 0 < ‖H‖ := w.frame.right.gpos
  obtain ⟨e,f⟩ := w.plane.depth hh
  have d : height H (J-H) = -(‖H‖+‖J‖*‖N‖/radial A) := by
    have r : height H H = ‖H‖ := by
      apply mul_left_cancel₀ hh.ne'
      rw [← height_eq _ hh,real_inner_self_eq_norm_sq,sq]
    rw [show height H (J-H) = height H J-height H H by simp [height,inner_sub_left,sub_div],
      r,f,e]
    unfold J N A
    ring
  have h₁ : inner ℝ X N = nPay ‖x 3‖ ‖x 4‖ ξ μ := (w.flow_n hr hi hj).1
  have h₂ := split_height w.triM w.plane.axis hh w.plane.right.yd X
  change ‖N‖^2*‖M‖^2*height H X =
    ‖M‖^2*height H N*inner ℝ X N + ‖N‖^2*height H M*inner ℝ M X at h₂
  change Shadow ‖J‖ ‖N‖ ‖H‖ (radial A) _ (mPay _ _ _ _ _ (radial A^2-‖N‖^2)) _
  rw [h₁] at h₂
  unfold X H N at h₂
  rw [w.marked_pay hr,e] at h₂
  unfold Shadow
  dsimp only
  rw [k]
  rcases w.mark_orientation hp with hm|hm
  · have hm' : height H M = -(‖H‖+‖J‖*‖N‖/radial A) := hm.symm ▸ d
    rw [hm'] at h₂
    left
    dsimp only [N,J,H,A,X] at h₂ ⊢
    linarith only [h₂]
  · have hm' : height H M = ‖H‖+‖J‖*‖N‖/radial A := by
      rw [show M = -(J-H) from hm,show height H (-(J-H)) = -height H (J-H) by simp only [height,inner_neg_left,neg_div],d,neg_neg]
    rw [hm'] at h₂
    right
    dsimp only [N,J,H,A,X] at h₂ ⊢
    linarith only [h₂]

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
