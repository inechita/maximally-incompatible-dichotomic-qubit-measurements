import QubitMeasurements.Seven.ActiveRankMerge
import QubitMeasurements.Seven.A4Frame

/-! A strict obstruction in dimension three. The diagonal is counted exactly once. Bounding it by one plus the correction also allows zero correction factors. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.ContactRank

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → E}

open Thirteen.A4

theorem welch {u : Fin 7 → E} (hu : ∀ i, ‖u i‖ = 1) :
    (49 : ℝ) / 3 ≤ ∑ i, ∑ j, ⟪u i, u j⟫ ^ 2 := by
  have hd : Directions u u := ⟨hu,fun i => by rw [hu,one_smul]⟩
  have he := error_nonneg u u
  rw [trace_free hd, ← frame_square hd] at he
  have ht : normSum u = 7 := by simp [normSum,hu]
  rw [ht] at he
  simp only [← sq] at he
  linarith only [he]

theorem envelope {u : Fin 7 → E} (hu : ∀ i, ‖u i‖ = 1) (b : Fin 7 → ℝ)
    (hb : ∀ i j, i ≠ j → |⟪u i, u j⟫| ≤ b i * b j) :
    (49 : ℝ) / 3 ≤ 7 + (∑ i, b i ^ 2) ^ 2 := by
  have hp (i j : Fin 7) : ⟪u i, u j⟫ ^ 2 ≤
      (if j = i then (1 : ℝ) else 0) + b i ^ 2 * b j ^ 2 := by
    by_cases h : j = i
    · subst j
      rw [if_pos rfl,real_inner_self_eq_norm_sq,hu,one_pow,one_pow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg h,zero_add,← mul_pow,← sq_abs ⟪u i, u j⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb i j (Ne.symm h)) 2
  refine (welch hu).trans ((Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => hp i j).trans_eq ?_)
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- The tangent at equal column lengths majorizes the squared residual factor
on the full domain a ≥ L / 20, including the left endpoint. -/
theorem tangent {a L : ℝ} (hp : 0 < L) (ha : L/20 ≤ a) :
    400 * L * ((a - L/20) / a) ^ 2 ≤ 1274 * a - 13 * L := by
  have h : 0 < a := by linarith only [hp,ha]
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos h)]
  have e : 0 ≤ (7*a-L)^2 * (26*a-L) :=
    mul_nonneg (sq_nonneg _) (by linarith only [ha,hp])
  linarith only [e]

theorem tangent_sum (hf : maxSignedSum x ≤ 1) (hl : 2 ≤ normSum x) :
    (∑ i, ((‖x i‖ - normSum x / 20) / ‖x i‖)^2) ≤ 1183/400 := by
  have hp : 0 < normSum x := by linarith only [hl]
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    tangent hp (floor_length hf hl i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hn : ∑ i, ‖x i‖ = normSum x := rfl
  rw [hn] at he
  push_cast at he
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

end QubitSettings.Seven.Census.ContactRank
