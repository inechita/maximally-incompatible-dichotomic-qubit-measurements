import QubitMeasurements.Seven.TenHexExtract
import QubitMeasurements.Seven.TenDoublePrice

/-! Keep the second moment of all five unmerged columns when using
the six-vector deletion estimate. Every two-column site uses the same
pullback by a signed permutation. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon
open Displacement.Double (price_gap merged)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2000000

variable {x : Fin 7 → V} {a K g z : ℝ}

noncomputable def moment (x : Fin 7 → V) := ∑ i, ‖x i‖^2

theorem moment_switch (x : Fin 7 → V) (σ : Equiv.Perm (Fin 7)) :
    moment (Transport.switch σ (fun _ => 1) x) = moment x := by
  simp only [moment,Transport.switch,one_smul]
  rw [Equiv.sum_comp σ (fun i => ‖x i‖^2)]

theorem deletion_zero (hc : maxSignedSum x ≤ 1) :
    3*(moment x+‖x 0+x 1‖^2-‖x 0‖^2-‖x 1‖^2) +
      2*(normSum x-(‖x 0‖+‖x 1‖)+‖x 0+x 1‖)^2 ≤ 9 := by
  have cap (s : Fin 6 → ℤˣ) : ‖∑ i, s i • merged x i‖ ≤ 1 := by
    have h := maxSignedSum_le_iff.mp hc ![s 0,s 0,s 1,s 2,s 3,s 4,s 5]
    simpa [Fin.sum_univ_succ,merged,smul_add,add_assoc] using h
  have h := SixVec.six_structural cap
  simp [Fin.sum_univ_succ,merged] at h
  rw [moment,normSum,Fin.sum_univ_seven,Fin.sum_univ_seven]
  linarith only [h]

def MergedPrice (z S : ℝ) (p : Pair a K g) : Prop :=
  10389/10000*g < p.cost ∧
    3*(S+g^2-p.α^2-p.β^2) + 2*(z-p.cost+g)^2 ≤ 9

theorem deletion (hc : maxSignedSum x ≤ 1) (hb : benchmark ≤ normSum x)
    (i j : Fin 7) (hj : j ≠ 0) (hd : j ≠ i) :
    10389/10000*‖x i+x j‖ < ‖x i‖+‖x j‖ ∧
      3*(moment x+‖x i+x j‖^2-‖x i‖^2-‖x j‖^2) +
        2*(normSum x-(‖x i‖+‖x j‖)+‖x i+x j‖)^2 ≤ 9 := by
  let σ : Equiv.Perm (Fin 7) := (Equiv.swap 1 j).trans (Equiv.swap 0 i)
  have h := Transport.switch_related σ (fun _ => 1) x
  have hx := price_gap (h.cap.trans_le hc) (hb.trans_eq h.length.symm)
  have hy := deletion_zero (h.cap.trans_le hc)
  rw [moment_switch,h.length] at hy
  have e : σ 0 = i := by
    change Equiv.swap 0 i (Equiv.swap 1 j 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj),Equiv.swap_apply_left]
  have f : σ 1 = j := by
    change Equiv.swap 0 i (Equiv.swap 1 j 1) = j
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hj hd]
  simpa only [Transport.switch,e,f,one_smul] using And.intro hx hy

noncomputable def Frame.squares (r : Frame z) :=
  r.a^2+r.left.α^2+r.left.β^2+r.marked.α^2+r.marked.β^2+r.right.α^2+r.right.β^2

structure Merged (r : Frame z) : Prop where
  left : MergedPrice z r.squares r.left
  marked : MergedPrice z r.squares r.marked
  right : MergedPrice z r.squares r.right

theorem merged_cost {p : Fin 64} {t : Bool} {u v : V}
    (s : Ready x p t u v) (hc : maxSignedSum x ≤ 1) (hb : benchmark ≤ normSum x) :
    Merged s.frame := by
  have h : s.frame.squares = moment x := by
    rw [moment,Fin.sum_univ_seven]
    change ‖x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2 + ‖x 3‖^2 + ‖x 4‖^2 +
      ‖x 5‖^2 + ‖x 6‖^2 = _
    ring
  constructor
  · rw [h]
    exact deletion hc hb 1 2 (by decide) (by decide)
  · rw [h]
    exact deletion hc hb 3 4 (by decide) (by decide)
  · rw [h]
    exact deletion hc hb 5 6 (by decide) (by decide)

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
