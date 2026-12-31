import QubitMeasurements.Seven.ActiveRankWelch

/-! Every feasible seven-tuple has length sum strictly below two. Only the known six-setting theorem and the three-dimensional frame bound are needed. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.ContactRank

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → E}

open Thirteen.A4

theorem short (hf : maxSignedSum x ≤ 1) : normSum x < 2 := by
  by_contra! hl
  obtain ⟨u,hu⟩ := directions_exist x
  let b := fun i => (‖x i‖ - normSum x / 20) / ‖x i‖
  have hp (i) : 0 < ‖x i‖ := by linarith only [floor_length hf hl i,hl]
  have ht (i j : Fin 7) (hij : i ≠ j) : |⟪u i, u j⟫| ≤ b i * b j := by
    have eq := congrArg₂ (inner ℝ) (hu.along i) (hu.along j)
    rw [real_inner_smul_left, real_inner_smul_right] at eq
    have e := pair_bound hf hl hij
    rw [eq, abs_mul, abs_mul, abs_of_pos (hp i), abs_of_pos (hp j)] at e
    unfold b
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos (hp i) (hp j))]
    linarith only [e]
  have hw := envelope hu.unit b ht
  have hs : (∑ i, b i ^ 2) ^ 2 ≤ (1183 / 400 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (tangent_sum hf hl) 2
  linarith only [hw,hs]

theorem radius_lt_two : R 7 < 2 := by
  obtain ⟨x,hf,he⟩ := (isGreatest_R 7).1
  exact he ▸ short hf

theorem square_lt_four (hf : maxSignedSum x ≤ 1) : normSum x ^ 2 < 4 := by
  have h := pow_lt_pow_left₀ (short hf) (show 0 ≤ normSum x from
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by decide : 2 ≠ 0)
  linarith only [h]

end QubitSettings.Seven.Census.ContactRank
