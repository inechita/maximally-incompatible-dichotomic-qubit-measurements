import QubitMeasurements.Seven.TenWBill
import QubitMeasurements.Seven.TenWedge

/-! The sign test on the native double-flip chart. Either an impossible
wedge, an unpaid singleton, or a nonpositive weighted balance excludes
a tie as well as a score above the benchmark. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail

local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 3000000
noncomputable section

def mass (x : Fin 7 → V) :=
  denominator ‖Y x‖ ‖C x‖ (p x) (q x) (r x) (s x)
def excess (x : Fin 7 → V) :=
  numerator ‖Y x‖ ‖C x‖ (p x) (q x) (r x) (s x)
def charge (x : Fin 7 → V) :=
  ‖C x‖^2*|⟪axis x,P x⟫| + ‖centre x‖*(‖centre x‖-‖Y x‖)*(‖x 3‖-‖x 2‖)^2
def balance (x : Fin 7 → V) :=
  debt ‖centre x‖ ‖Y x‖ ‖C x‖ (mass x) (excess x) (charge x)

variable {x : Fin 7 → V} {d : Site}

theorem tail_price (hs : Sector x) (hw : Coupled x) :
    mass x*(‖x 4‖+‖x 5‖+‖x 6‖)^2 ≤ ‖axis x‖^2*(mass x+excess x) := by
  apply (shape hs hw).weighted
  · have h := length hs (x 4)
    rw [left hs,neg_sq] at h
    exact h
  · exact length hs (x 5)
  · have h := length hs (x 6)
    rw [right hs,neg_sq] at h
    exact h

theorem needed (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hl : benchmark ≤ normSum x) : 0 < balance x := by
  have hs := sector hd h hl
  have hw := coupled hd h hs.disk
  obtain ⟨_,ha,_,_⟩ := hs.large
  have hh := (second_pair_loss hd h hs.disk).2
  have hf := head_charge (loss := charge x) (norm_nonneg _) (norm_nonneg _)
    hs.disk.rn hs.disk.rad ha.gain (second_pair_strict hd h hs.disk)
    (by unfold charge; linarith only [hh])
  apply debt_pos (norm_nonneg _) hs.disk.rn hs.disk.dn
    (shape hs hw).den_pos (angular_unit hd h) hf (tail_price hs hw)
  rw [normSum,Fin.sum_univ_seven] at hl
  linarith only [hl]

theorem cut (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hb : balance x ≤ 0) : normSum x < benchmark :=
  lt_of_not_ge fun ht => hb.not_gt (needed hd h ht)

theorem planar_cut (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hb : 500*excess x ≤ 153*mass x) : normSum x < benchmark := by
  by_contra! hl
  have hs := sector hd h hl
  have hw := coupled hd h hs.disk
  have hm : 0 < mass x := (shape hs hw).den_pos
  have hz : ‖Y x‖ ≤ ‖centre x‖ := le_of_sq_le_sq
    (by linarith only [hs.disk.rad,sq_nonneg ‖C x‖]) hs.disk.rn.le
  have hh : 0 ≤ charge x := add_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
    (mul_nonneg (mul_nonneg hs.disk.rn.le (sub_nonneg.mpr hz)) (sq_nonneg _))
  have hk : excess x*‖centre x‖^2 -
      mass x*(153/500*‖centre x‖^2+29/99*(‖Y x‖-‖C x‖)^2) ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖centre x‖),
      mul_nonneg hm.le (sq_nonneg (‖Y x‖-‖C x‖))]
  apply (needed hd h hl).not_ge
  unfold balance debt
  exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hk).trans
    (mul_nonneg hm.le hh))

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double.Tail
