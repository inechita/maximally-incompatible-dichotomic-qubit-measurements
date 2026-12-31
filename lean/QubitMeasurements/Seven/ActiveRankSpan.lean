import QubitMeasurements.Seven.ActiveRankBound

/-! If the tuple misses one direction, displacing a single column along it and using a common inward acceleration forces too large a total length. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.ContactRank

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → E}

theorem displacement (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    {v : E} (hv : ‖v‖ = 1) (ho : ∀ i, ⟪x i, v⟫ = 0) (j : Fin 7) :
    1 ≤ (3/2 : ℝ) * normSum x * ‖x j‖ := by
  have hn := nonzero_of_optimal hf hl
  let y := fun i : Fin 7 => if i = j then v else 0
  let z := fun i : Fin 7 => (-3/2 : ℝ) • x i
  have hy (ε : Fin 7 → ℤˣ) : (∑ i, ε i • y i) = ε j • v := by
    simp [y]
  have hz (ε : Fin 7 → ℤˣ) : (∑ i, ε i • z i) = (-3/2 : ℝ) • ∑ i, ε i • x i := by
    simp only [z, Finset.smul_sum,smul_comm (_ : ℤˣ) (-3/2 : ℝ)]
  have ht := variation hf hl hn y z (by intro i; by_cases e : i = j <;> simp [y,e,ho])
    (by
      intro ε _
      rw [hy,sum_inner]
      simp [Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left,real_inner_smul_right,ho])
    (by
      intro ε he
      rw [hy,hz,norm_units_zsmul,hv,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
      norm_num)
  have pair (i : Fin 7) :
      (‖y i‖ ^ 2 + ⟪x i, z i⟫) / ‖x i‖ =
      (if i = j then 1 / ‖x j‖ else 0) - 3/2 * ‖x i‖ := by
    have hp := (norm_pos_iff.mpr (hn i)).ne'
    simp only [z,real_inner_smul_right,real_inner_self_eq_norm_sq]
    by_cases e : i = j
    · subst i
      simp [y,hv]
      field_simp
      ring
    · simp only [y,if_neg e,norm_zero]
      field_simp
      ring
  simp only [pair,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Finset.mul_sum] at ht
  exact (div_le_iff₀ (norm_pos_iff.mpr (hn j))).mp (sub_nonpos.mp ht)

theorem full_span (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) :
    Submodule.span ℝ (Set.range x) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  by_contra h
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]
  have ho (j : Fin 7) : ⟪x j, w⟫ = 0 := by
    have hj : x j ∈ Submodule.span ℝ (Set.range x) :=
      Submodule.subset_span (Set.mem_range_self j)
    rw [real_inner_comm]
    unfold w
    rw [real_inner_smul_left, Submodule.inner_left_of_mem_orthogonal hj hv, mul_zero]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => displacement hf hl hw ho j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    show ∑ i, ‖x i‖ = normSum x from rfl] at hs
  push_cast at hs
  linarith only [hs,square_lt_four hf]

end QubitSettings.Seven.Census.ContactRank
