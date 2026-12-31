import QubitMeasurements.Seven.TenHexPlane

/-! One oriented single. The opposite midpoint can be another contact
or strictly slack. The row with the reversed axis is strictly slack in
all uses of this lemma. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Thirteen.Doubled (Tri)
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2500000

noncomputable def height (A D : V) : ℝ := inner ℝ D A / ‖A‖

theorem height_eq (D : V) {A : V} (ha : 0 < ‖A‖) :
    inner ℝ D A = ‖A‖ * height A D := (mul_div_cancel₀ _ ha.ne').symm

structure Hit (A D C : V) (flat : Bool) : Prop where
  tight : ‖D+C+A‖^2 = 1
  back : ‖D+C-A‖^2 < 1
  across : if flat then ‖D-C+A‖^2 = 1 else ‖D-C+A‖^2 < 1

variable {A P Q C : V} {flat : Bool}

theorem Hit.geometry (h : Hit A (P-Q) C flat)
    (t : Tri (P+Q) C A) (ha : 0 < ‖A‖) :
    0 < height A (P-Q) ∧ 0 ≤ inner ℝ C (P-Q) ∧
    (if flat then inner ℝ C (P-Q) = 0 else 0 < inner ℝ C (P-Q)) ∧
      ‖P‖^2 + ‖Q‖^2 + ‖A‖ * height A (P-Q) + inner ℝ C (P-Q) = ‖P+Q‖^2 := by
  have hs := h.tight
  have hb := h.back
  have ho := h.across
  rw [norm_add_sq_real,inner_add_left,t.cd] at hs
  rw [norm_sub_sq_real,inner_add_left,t.cd] at hb
  have hp : 0 < inner ℝ (P-Q) A := by linarith only [hs,hb]
  have ht : ‖P-Q‖^2 + 2*inner ℝ C (P-Q) + 2*inner ℝ (P-Q) A = ‖P+Q‖^2 := by
    rw [norm_add_sq_real (P-Q) C,real_inner_comm C (P-Q)] at hs
    linarith only [hs,t.rad]
  have hz : if flat then inner ℝ C (P-Q) = 0 else 0 < inner ℝ C (P-Q) := by
    cases flat <;> simp only [Bool.false_eq_true,if_false,if_true] at ho ⊢ <;>
      rw [norm_add_sq_real,inner_sub_left,t.cd,norm_sub_sq_real (P-Q) C,
        real_inner_comm C (P-Q)] at ho <;> linarith only [ht,t.rad,ho]
  refine ⟨div_pos hp ha,?_,hz,?_⟩
  · cases flat <;> simp only [Bool.false_eq_true,if_false,if_true] at hz <;> linarith only [hz]
  · have hsum : ‖P+Q‖^2 + ‖P-Q‖^2 = 2*‖P‖^2 + 2*‖Q‖^2 := by
      rw [norm_add_sq_real,norm_sub_sq_real]
      ring
    rw [← height_eq (P-Q) ha]
    linarith only [ht,hsum]

theorem product_identity {K : ℝ} (t : Tri (P+Q) C A) (ha : 0 < ‖A‖)
    (hk : K^2+‖A‖^2 = 1)
    (hs : ‖P‖^2 + ‖Q‖^2 + ‖A‖*height A (P-Q) + inner ℝ C (P-Q) = ‖P+Q‖^2) :
    4*‖P‖^2*‖Q‖^2*(K^2-‖P+Q‖^2) =
      (‖A‖*height A (P-Q)+inner ℝ C (P-Q))^2*(K^2-‖P+Q‖^2) +
      ‖P+Q‖^2*((height A (P-Q))^2*(K^2-‖P+Q‖^2)+(inner ℝ C (P-Q))^2) := by
  have hc : K^2-‖P+Q‖^2 = ‖C‖^2 := by linarith only [hk,t.rad]
  have hprod : inner ℝ (P+Q) (P-Q) = ‖P‖^2-‖Q‖^2 := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm P Q]
    ring
  have hD : ‖P-Q‖^2 = 2*‖P‖^2 + 2*‖Q‖^2 - ‖P+Q‖^2 := by
    rw [norm_sub_sq_real,norm_add_sq_real]
    ring
  have h := t.gram (P-Q)
  rw [hprod,hD,real_inner_comm (P-Q) A,height_eq _ ha] at h
  have hT : ‖A‖*height A (P-Q)+inner ℝ C (P-Q) = ‖P+Q‖^2 - (‖P‖^2+‖Q‖^2) := by
    linarith only [hs]
  rw [hc,hT]
  apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
  linarith only [h]

noncomputable def makePair {K : ℝ} (h : Hit A (P-Q) C flat)
    (t : Tri (P+Q) C A) (ha : 0 < ‖A‖) (hk : K^2+‖A‖^2 = 1)
    (hp : 0 < ‖P‖) (hq : 0 < ‖Q‖) (hc : 0 < ‖C‖^2) :
    Pair ‖A‖ K ‖P+Q‖ := by
  have hg := h.geometry t ha
  have hq' := hg.1
  have hs := hg.2.2.2
  refine ⟨‖P‖,‖Q‖,height A (P-Q),inner ℝ C (P-Q),hp,hq,hq',hg.2.1,?_,?_,hs,
    product_identity t ha hk hs⟩
  · apply norm_pos_iff.mpr
    intro hz
    rw [hz,norm_zero] at hs
    linarith only [hs,hg.2.1,mul_pos ha hq',sq_nonneg ‖P‖,sq_nonneg ‖Q‖]
  · linarith only [hc,t.rad,hk]

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
