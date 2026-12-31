import QubitMeasurements.Seven.SixQuartic

/-! Collect the five unchanged lengths in the merged frame. At the
split D = 3/8 both bounds apply. The high branch uses the actual
length of the independent flip before relaxing to the split point. -/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

noncomputable section

theorem low_cost {T E D q : ℝ} (hq : 0 ≤ q) (hT : q ≤ T)
    (he : (T - D) ^ 2 ≤ 4 * (E - D ^ 2)) : q ^ 2 / 5 ≤ E := by
  linarith only [he, pow_le_pow_left₀ hq hT 2, sq_nonneg (T - 5 * D)]

theorem high_cost {T E D q : ℝ} (hd : 3 / 8 ≤ D) (hq : D ≤ q) (hu : q ≤ 15 / 8)
    (hT : q ≤ T) (he : (T - D) ^ 2 ≤ 4 * (E - D ^ 2)) :
    (3 / 8) ^ 2 + (q - 3 / 8) ^ 2 / 4 ≤ E := by
  have h : (q - D) ^ 2 ≤ (T - D) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hq) (sub_le_sub hT le_rfl) 2
  have hp := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu)
  linarith only [h,he,hp,sq_nonneg (D - 3/8)]

theorem scalar {f A D E T : ℝ} (hl : 1/4 ≤ f) (hu : f ≤ 4/5)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hd : D ≤ 47/100)
    (he : 4 * (1 - D ^ 2) * (f ^ 2 - A ^ 2) ≤ f ^ 4)
    (hv : (T - D) ^ 2 ≤ 4 * (E - D ^ 2))
    (hf : A ^ 2 + E + 2 / 3 * (A + T) ^ 2 ≤ 3) :
    f + T < target := by
  by_contra! h
  have h0 : 0 ≤ f := by linarith
  have hu' : f ^ 2 ≤ 16/25 := by nlinarith
  have hd' : 0 < 1 - D ^ 2 := by nlinarith
  have hT : target - f ≤ T := by linarith
  rcases le_total D (3/8) with hd0|hd0
  · have hb := low_cost (q := target - f) (by unfold target; linarith) hT hv
    exact contradiction_of_cost hA hu' hd' (by nlinarith) (by norm_num) he h hb hf (low f h0 hu)
  · have hb := high_cost (q := target - f) hd0 (by unfold target; linarith)
      (by unfold target; linarith) hT hv
    exact contradiction_of_cost hA hu' hd' (by nlinarith) (by norm_num) he h hb hf (high f h0 hu)

theorem limits {z : Fin 7 → V3} (h : Bound z) (hl : target ≤ normSum z) :
    (∀ i, 0 < ‖z i‖ ∧ ‖z i‖ < 47/100) ∧
      1/4 < ‖z 0‖ + ‖z 1‖ ∧ ‖z 0‖ + ‖z 1‖ < 4/5 := by
  have hb : 0 ≤ A4.originalBudget z := by unfold Bound at h; unfold A4.originalBudget; linarith
  unfold target at hl
  have hq := sq_nonneg (normSum z - 9553/5000)
  constructor
  · intro i
    have hh (v : ℝ) := (Finset.single_le_sum (f := fun j => (‖z j‖ - v) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (A4.scatter z v hb)
    constructor
    · linarith only [hl,hq,hh (318/1000),sq_nonneg ‖z i‖]
    · linarith only [hl,hq,hh (240/1000),sq_nonneg (‖z i‖ - 47/100)]
  · have hh (v : ℝ) : (‖z 0‖ - v) ^ 2 + (‖z 1‖ - v) ^ 2 ≤
        3 - 2 / 3 * (normSum z) ^ 2 - 2 * v * normSum z + 7 * v ^ 2 := by
      apply le_trans _ (A4.scatter z v hb)
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    constructor
    · linarith only [hl,hq,hh (332/1000),sq_nonneg (‖z 0‖ - 1/8),sq_nonneg (‖z 1‖ - 1/8)]
    · linarith only [hl,hq,hh (222/1000),sq_nonneg (‖z 0‖ - 2/5),sq_nonneg (‖z 1‖ - 2/5)]

theorem four (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4 * (a^2+b^2+c^2+d^2) := by
  linarith only [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

end

end QubitSettings.Seven.Census.Thirteen.SixContacts
