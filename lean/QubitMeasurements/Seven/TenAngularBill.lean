import QubitMeasurements.Seven.TenAngularJoint

/-! A polynomial necessary condition for a competitive double flip.
The directed loss is strict. A zero of this test is already excluded. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
open Thirteen.A4 (benchmark_lower)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2300000
noncomputable section

def angularPrice (ρ a b Z t δ : ℝ) :=
  ρ*(ρ+a)*(Z^2+2*ρ*(a-b))+b^2*t+ρ*(ρ-a)*δ^2

def angularGap (ρ a b Z t δ : ℝ) :=
  8*ρ*(ρ-b)*Z^2*(ρ*(ρ+a))^2 - angularPrice ρ a b Z t δ ^ 2

theorem gap_pos {ρ a b Z t δ f g : ℝ}
    (hr : 0 < ρ) (ha : ρ/2 < a) (hb : ρ/2 < b) (hrd : ρ^2 = a^2+b^2)
    (hT : 0 < t) (hg : b ≤ g) (he : f^2 = 2*ρ*(ρ-b))
    (hl : ρ*(ρ+a)*g^2 + b^2*t + ρ*(ρ-a)*δ^2 < 2*ρ^2*b^2)
    (hZ : a+g < Z) (hz : Z ≤ f+g) : 0 < angularGap ρ a b Z t δ := by
  have hu : b ≤ ρ := le_of_sq_le_sq (by linarith only [hrd,sq_nonneg a]) hr.le
  have hv : a ≤ ρ := le_of_sq_le_sq (by linarith only [hrd,sq_nonneg b]) hr.le
  have hw : ρ < Z := by linarith only [ha,hb,hg,hZ]
  have hf' : f ≤ ρ := le_of_sq_le_sq (by
    linarith only [he,mul_lt_mul_of_pos_left hb hr]) hr.le
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr (hf'.trans hw.le)) (sub_le_iff_le_add'.mpr hz) 2
  have ha' : 0 < a := by linarith only [hr,ha]
  have hp := mul_pos hr (add_pos hr ha')
  have hpos : 0 < angularPrice ρ a b Z t δ := by
    have h : 0 < Z^2+2*ρ*(a-b) := by
      linarith only [pow_lt_pow_left₀ hw hr.le (by decide : (2 : ℕ) ≠ 0),
        mul_lt_mul_of_pos_left ha hr,mul_le_mul_of_nonneg_left hu hr.le]
    unfold angularPrice
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos hp h) (mul_nonneg (sq_nonneg _) hT.le))
      (mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hv)) (sq_nonneg _))
  have hc : angularPrice ρ a b Z t δ < 2*Z*f*(ρ*(ρ+a)) := by
    unfold angularPrice
    linarith only [hl,mul_le_mul_of_nonneg_left hs hp.le,
      congrArg (fun v : ℝ => ρ*(ρ+a)*v) he,congrArg (fun v : ℝ => 2*ρ^2*v) hrd]
  have ht := pow_lt_pow_left₀ hc hpos.le (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow,mul_pow,mul_pow,he] at ht
  unfold angularGap
  linarith only [ht]

def margin (x : Fin 7 → V) (w : ℝ) := w-(‖x 4‖+‖x 5‖+‖x 6‖)
def angularBill (x : Fin 7 → V) (w : ℝ) :=
  angularGap ‖centre x‖ ‖Y x‖ ‖C x‖ (margin x w) |⟪axis x,P x⟫| (‖x 3‖-‖x 2‖)

variable {d : Site} {x : Fin 7 → V}

theorem margin_room (hc : maxSignedSum x ≤ 1) :
    ‖Y x‖+(‖x 2‖+‖x 3‖)+13/1000 < margin x benchmark := by
  have h := six_bound hc
  have t := sq_nonneg (‖Y x‖+rest x-1897/1000)
  have u := sq_nonneg (5*‖Y x‖-rest x)
  unfold Y rest at t u
  unfold rest at h
  unfold margin Y
  linarith only [t,u,h,benchmark_lower]

theorem angular_needed (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hl : benchmark ≤ normSum x) : 0 < angularBill x benchmark := by
  have hs := sector hd h hl
  have hr := hs.disk.rn
  obtain ⟨ht,ht'⟩ := second_pair_loss hd h hs.disk
  obtain ⟨s,hθ,_,ha⟩ := hs.large
  change 5217/10000*‖centre x‖ < ‖Y x‖ at ha
  have hc : ‖C x‖ = (1-s)*‖centre x‖ := by
    unfold C
    rw [hθ.side,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hθ.upper.le)]
  apply gap_pos (f := ‖x 0‖+‖x 1‖) (g := ‖x 2‖+‖x 3‖) hr
    (by linarith only [ha,hr]) (by linarith only [hs.transverse,hr])
    hs.disk.rad ht (norm_add_le _ _) _ ht'
  · linarith only [margin_room h.1]
  · unfold margin
    rw [normSum,Fin.sum_univ_seven] at hl
    linarith only [hl]
  · rw [hc,hθ.height]
    ring

theorem angular_cut (hd : d = site1794 ∨ d = site2170) (h : Model d x)
    (hc : angularBill x benchmark ≤ 0) : normSum x < benchmark :=
  lt_of_not_ge fun hl => (angular_needed hd h hl).not_ge hc

/-- Exact sign, separately from the strict necessary test. The second
pair cost stays in the polynomial and the first cost is eliminated. -/
def angularTest (Z F G : ℝ) := (Z^2+F-G)^2 - 4*Z^2*F

def bill (x : Fin 7 → V) (w : ℝ) :=
  angularTest (margin x w) (2*‖centre x‖*(‖centre x‖-‖C x‖)) ((‖x 2‖+‖x 3‖)^2)

theorem signed_test {Z f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hu : f < Z) (hv : g < Z) :
    (0 < angularTest Z (f^2) (g^2) ↔ f+g < Z) ∧
    (0 = angularTest Z (f^2) (g^2) ↔ f+g = Z) ∧
    (0 ≤ angularTest Z (f^2) (g^2) ↔ f+g ≤ Z) := by
  let d := (Z+f+g)*(Z+f-g)*(Z-f+g)
  have hp : 0 < d := by
    unfold d
    exact mul_pos (mul_pos (by linarith only [hf,hg,hu]) (by linarith only [hf,hv]))
      (by linarith only [hu,hg])
  have e : angularTest Z (f^2) (g^2) = (Z-(f+g))*d := by unfold angularTest d; ring
  rw [e,mul_pos_iff_of_pos_right hp,mul_nonneg_iff_of_pos_right hp,sub_pos,sub_nonneg]
  refine ⟨Iff.rfl,?_,Iff.rfl⟩
  rw [eq_comm (a := (0:ℝ)),mul_eq_zero,or_iff_left hp.ne',sub_eq_zero,eq_comm (a := Z)]

theorem comparison (hc : maxSignedSum x ≤ 1) (hs : Sector x)
    {w : ℝ} (hw : benchmark ≤ w) :
    (0 < bill x w ↔ normSum x < w) ∧ (0 = bill x w ↔ normSum x = w) ∧
    (0 ≤ bill x w ↔ normSum x ≤ w) := by
  have hr := hs.disk.rn
  obtain ⟨s,hθ,_,ha⟩ := hs.large
  change 5217/10000*‖centre x‖ < ‖Y x‖ at ha
  have he : (‖x 0‖+‖x 1‖)^2 = 2*‖centre x‖*(‖centre x‖-‖C x‖) := by
    unfold C
    rw [hθ.height,hθ.side,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hθ.upper.le)]
    ring
  have hg : ‖C x‖ ≤ ‖x 2‖+‖x 3‖ := norm_add_le _ _
  have hZ : ‖Y x‖+(‖x 2‖+‖x 3‖) < margin x w := by
    have e := margin_room hc
    unfold margin at e ⊢
    linarith only [e,hw]
  have hv : ‖x 2‖+‖x 3‖ < margin x w := by linarith only [hZ,norm_nonneg (Y x)]
  have hu : ‖x 0‖+‖x 1‖ < margin x w := by
    apply lt_trans (b := ‖centre x‖)
    · apply lt_of_pow_lt_pow_left₀ 2 hr.le
      linarith only [he,mul_lt_mul_of_pos_left hs.transverse hr,sq_nonneg ‖centre x‖]
    · linarith only [ha,hr,hs.transverse,hg,hZ]
  obtain ⟨a,b,c⟩ := signed_test (by positivity) (by positivity) hu hv
  unfold bill
  rw [← he,a,b,c,normSum,Fin.sum_univ_seven]
  unfold margin
  constructor
  · constructor <;> intro h <;> linarith only [h]
  constructor <;> constructor <;> intro h <;> linarith only [h]

end
end QubitSettings.Seven.Census.Deletion.Ten.Displacement.Double
