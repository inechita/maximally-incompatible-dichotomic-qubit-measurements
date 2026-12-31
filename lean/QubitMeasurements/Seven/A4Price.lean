import QubitMeasurements.Seven.A4Lengths

/-!
# Charging the missing word at (13,6)

All three flips in the unique paired normal are tight in this mask.
Thus the scalar projection is exact before applying Cauchy–Schwarz.
The marked contribution uses the actual fourth-index merged column.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation

variable {x : Fin 7 → V3} {k : ℝ} {v : Fin 6 → V3}

def Marked (i : Fin 6) : Prop := i = 0 ∨ i = 1 ∨ i = 4

theorem marked_words : ∀ i, Marked i → liftWord (turn 1 i) ∈ tight := by
  unfold Marked
  decide +kernel

theorem marked_flip (he : Transport.Exact x (retained 1 606823))
    {i : Fin 6} (hi : Marked i) :
    ‖omitted x - (2 : ℝ) • merged x i‖ ^ 2 = 1 := by
  have ha : (∑ j, (1 : Fin 6 → ℤˣ) j • merged x j) = omitted x := by
    simp [merged, omitted, rest, Fin.sum_univ_succ]
    abel
  have hb := (restricted_exact he (turn 1 i)).mpr (marked_words i hi)
  rw [turn_sum, ha, Pi.one_apply, one_smul, two_smul] at hb
  rw [two_smul]
  exact (sub_eq_zero.mp hb).symm

def charge (k l : ℝ) := l - 2 * k / l

theorem marked_dot (he : Transport.Exact x (retained 1 606823)) (hg : Geometry x k)
    {i : Fin 6} (hi : Marked i) :
    0 < ‖merged x i‖ ∧ inner ℝ (merged x i) (omitted x) = ‖merged x i‖ ^ 2 - 2 * k := by
  have hf := marked_flip he hi
  rw [norm_sub_sq_real, hg.missing_sq, real_inner_smul_right, real_inner_comm, norm_smul,
    mul_pow] at hf
  norm_num at hf
  have eq : inner ℝ (merged x i) (omitted x) = ‖merged x i‖ ^ 2 - 2 * k := by linarith
  refine ⟨norm_pos_iff.mpr fun hz => ?_, eq⟩
  simp only [hz, inner_zero_left, norm_zero] at eq
  linarith [hg.positive]

theorem marked_projection (he : Transport.Exact x (retained 1 606823)) (hg : Geometry x k)
    (hv : Directions (merged x) v) {i : Fin 6} (hi : Marked i) :
    inner ℝ (v i) (omitted x) = charge k ‖merged x i‖ := by
  obtain ⟨hp, hd⟩ := marked_dot he hg hi
  have e := congrArg (fun z => inner ℝ z (omitted x)) (hv.along i)
  change inner ℝ (merged x i) (omitted x) = inner ℝ (‖merged x i‖ • v i) (omitted x) at e
  rw [real_inner_smul_left, hd] at e
  apply mul_left_cancel₀ hp.ne'
  rw [← e, charge, mul_sub, mul_div_cancel₀ _ hp.ne', sq]

def bracket (x : Fin 7 → V3) (k : ℝ) : ℝ :=
  (‖x 0 - x 1‖ + ‖x 3‖) * (1 - 2 * k / (‖x 0 - x 1‖ * ‖x 3‖)) + charge k ‖x 4‖

theorem bracket_eq (he : Transport.Exact x (retained 1 606823)) (hg : Geometry x k)
    (hv : Directions (merged x) v) :
    inner ℝ (v 0 + v 1 + v 4) (omitted x) = bracket x k := by
  rw [inner_add_left, inner_add_left,
    marked_projection he hg hv (i := 0) (Or.inl rfl),
    marked_projection he hg hv (i := 1) (Or.inr (Or.inl rfl)),
    marked_projection he hg hv (i := 4) (Or.inr (Or.inr rfl))]
  simp [merged, bracket]
  unfold charge
  have hp := hg.g_pos
  have hd := hg.d_pos
  field_simp
  ring

theorem missing_bound {w : Fin 5 → ℝ} (he : Transport.Exact x (retained 1 606823))
    (hg : Geometry x (w 1)) (h : Decomposition x w) (hw : ∀ i, 0 ≤ w i)
    (hv : Directions (merged x) v) :
    2 * errorSq (merged x) v + 2 * w 1 * ((bracket x (w 1)) ^ 2 / (1 - 8 * w 1)) ≤
      budget (merged x) := by
  refine le_trans ?_ (marked_bound h hw hv)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (hw 1))
  rw [div_le_iff₀ hg.missing_pos, ← hg.missing_sq, ← mul_pow, ← bracket_eq he hg hv]
  exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))

end

end QubitSettings.Seven.Census.Thirteen.A4
