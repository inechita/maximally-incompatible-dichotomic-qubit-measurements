import QubitMeasurements.Seven.A4Original

/-!
# A second contribution from the same missing sign

At this key word 39 detects a single original ray. Its three flips
are 7, 47, and 35. They give the projection on the original side of
the frame comparison, with the same strictly positive coefficient.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation
variable {x u : Fin 7 → V3} {k : ℝ}

theorem missing_word (x : Fin 7 → V3) : row x 39 = omitted x := by
  have e : Slack.word 39 = ![1,-1,1,1,-1,-1,-1] := by decide +kernel
  rw [row, e]
  simp [Fin.sum_univ_succ, omitted, rest, Units.smul_def]
  abel

theorem original_flips (he : Transport.Exact x (retained 1 606823)) :
    ‖omitted x - (2 : ℝ) • (-x 1)‖ ^ 2 = 1 ∧
    ‖omitted x - (2 : ℝ) • x 3‖ ^ 2 = 1 ∧ ‖omitted x - (2 : ℝ) • (-x 4)‖ ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show omitted x - (2 : ℝ) • (-x 1) = center x + x 3 by
      unfold omitted center; rw [two_smul]; abel]
    exact (tight_flips he).1
  · simpa [merged] using marked_flip he (i := 1) (Or.inr (Or.inl rfl))
  · simpa [merged] using marked_flip he (i := 4) (Or.inr (Or.inr rfl))

theorem tight_projection (hg : Geometry x k) {z v : V3} (hz : z = ‖z‖ • v)
    (ht : ‖omitted x - (2 : ℝ) • z‖ ^ 2 = 1) :
    inner ℝ v (omitted x) = charge k ‖z‖ := by
  have hp : ‖z‖ ≠ 0 := by
    intro e
    rw [norm_eq_zero.mp e, smul_zero, sub_zero, hg.missing_sq] at ht
    linarith [hg.positive]
  have he : inner ℝ z (omitted x) = ‖z‖ * inner ℝ v (omitted x) := by
    rw [← real_inner_smul_left, ← hz]
  rw [norm_sub_sq_real, hg.missing_sq, real_inner_smul_right, real_inner_comm, he,
    norm_smul, mul_pow] at ht
  norm_num at ht
  apply mul_left_cancel₀ hp
  rw [charge, mul_sub, mul_div_cancel₀ _ hp]
  linarith

def originalBracket (x : Fin 7 → V3) (k : ℝ) :=
  charge k ‖x 1‖ + charge k ‖x 3‖ + charge k ‖x 4‖

theorem original_projection (hu : Directions x u) (he : Transport.Exact x (retained 1 606823))
    (hg : Geometry x k) :
    inner ℝ (originalSum u 2) (omitted x) = -originalBracket x k := by
  obtain ⟨h1,h3,h4⟩ := original_flips he
  have hn (i : Fin 7) : -x i = ‖-x i‖ • (-u i) := by rw [norm_neg, smul_neg, ← hu.along]
  have ha := tight_projection hg (hn 1) h1
  have hb := tight_projection hg (hu.along 3) h3
  have hd := tight_projection hg (hn 4) h4
  rw [inner_neg_left, norm_neg] at ha hd
  have ht : originalSum u 2 = u 1 - u 3 + u 4 := by
    simp [originalSum, coeff7, triples, Fin.sum_univ_succ]
    abel
  rw [ht, inner_add_left, inner_sub_left, originalBracket]
  linarith

theorem original_bound (hu : Directions x u) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained 1 606823)) (hg : Geometry x k) :
    2 * errorSq x u + 2 * k * ((originalBracket x k) ^ 2 / (1 - 8 * k)) ≤
      originalBudget x := by
  obtain ⟨c,hp,hm,ht⟩ := original_identity hu hc he
  change 1 - ‖row x 39‖ ^ 2 = _ at hm
  rw [missing_word, hg.missing_sq] at hm
  have eq : k = c 2 := by linarith
  have ha : originalBracket x k ^ 2 / (1 - 8 * k) ≤ ‖originalSum u 2‖ ^ 2 := by
    rw [div_le_iff₀ hg.missing_pos, ← hg.missing_sq, ← mul_pow,
      ← neg_sq (originalBracket x k), ← original_projection hu he hg]
    exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))
  have hb := Finset.single_le_sum (f := fun a => c a * ‖originalSum u a‖ ^ 2)
    (fun a _ => mul_nonneg (hp a).le (sq_nonneg _)) (Finset.mem_univ 2)
  rw [ht, mul_assoc (2 : ℝ) k]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left ha hg.positive.le) (by rw [eq]; exact hb)

end

end QubitSettings.Seven.Census.Thirteen.A4
