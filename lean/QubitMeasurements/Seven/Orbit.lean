import QubitMeasurements.Seven.Witness

/-!
# Signed Gram matrices and proper rotations

The symmetries use the conventions of the upstream six-vector classification.
We prove the last linear algebra implication in Maley §8 without assuming
full rank. The columns retain their lengths.
-/

namespace QubitSettings.Seven

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {x y : Fin n → E}

/-- A signed permutation and a common orthogonal map. -/
def Related (x y : Fin n → E) : Prop :=
  ∃ (O : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm (Fin n)) (d : Fin n → ℤˣ),
    ∀ i, O (x i) = d i • y (σ i)

/-- A common proper rotation, with the same discrete symmetries. -/
def Rotated (x y : Fin n → E) : Prop :=
  ∃ (O : E ≃ₗᵢ[ℝ] E) (σ : Equiv.Perm (Fin n)) (d : Fin n → ℤˣ),
    0 < LinearMap.det O.toLinearEquiv.toLinearMap ∧ ∀ i, O (x i) = d i • y (σ i)

/-- Equality of the whole Gram matrix after switching signs and labels. -/
def SignedGram (x y : Fin n → E) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℤˣ), ∀ i j,
    inner ℝ (x i) (x j) = inner ℝ (d i • y (σ i)) (d j • y (σ j))

theorem related_iff_rotated : Related x y ↔ Rotated x y := by
  constructor
  · rintro ⟨O, σ, d, h⟩
    rcases lt_or_gt_of_ne (O.toLinearEquiv.isUnit_det'.ne_zero) with hn | hp
    · let P := O.trans (LinearIsometryEquiv.neg ℝ)
      refine ⟨P, σ, fun i => -d i, ?_, ?_⟩
      · have he : P.toLinearEquiv.toLinearMap = (-1 : ℝ) • O.toLinearEquiv.toLinearMap := by
          ext v
          simp [P]
        rw [he, LinearMap.det_smul]
        simpa [show (-1 : ℝ) ^ 3 = -1 by norm_num] using hn
      · intro i
        change -O (x i) = _
        rw [h]
        simp [Units.smul_def]
    · exact ⟨O, σ, d, hp, h⟩
  · rintro ⟨O, σ, d, _, h⟩
    exact ⟨O, σ, d, h⟩

lemma Related.symm (h : Related x y) : Related y x := by
  obtain ⟨O,σ,d,hd⟩ := h
  refine ⟨O.symm, σ.symm, fun j => (d (σ.symm j))⁻¹, fun j => ?_⟩
  apply O.injective
  rw [O.apply_symm_apply, Units.smul_def, map_zsmul, hd, σ.apply_symm_apply]
  exact (inv_smul_smul (d (σ.symm j)) (y j)).symm

lemma Related.length (h : Related x y) : normSum x = normSum y := by
  obtain ⟨O,σ,d,hd⟩ := h
  have hn (i) : ‖x i‖ = ‖y (σ i)‖ := by
    rw [← O.norm_map (x i), hd, norm_units_zsmul]
  unfold normSum
  simp_rw [hn]
  exact Equiv.sum_comp σ (fun j => ‖y j‖)

private lemma Related.cap_le (h : Related x y) : maxSignedSum x ≤ maxSignedSum y := by
  obtain ⟨O,σ,d,hd⟩ := h
  refine maxSignedSum_le_iff.mpr fun ε => ?_
  let η := fun j => ε (σ.symm j) * d (σ.symm j)
  have he : O (∑ i, ε i • x i) = ∑ j, η j • y j := by
    rw [map_sum, ← Equiv.sum_comp σ (fun j => η j • y j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [η, σ.symm_apply_apply, mul_smul, Units.smul_def, map_zsmul, hd]
  rw [← O.norm_map, he]
  exact maxSignedSum_le_iff.mp (le_refl _) η

lemma Related.cap (h : Related x y) : maxSignedSum x = maxSignedSum y :=
  le_antisymm h.cap_le h.symm.cap_le

/-- Factor equal Gram matrices by extending the induced isometry on the column span. -/
theorem isometry_of_gram (hg : ∀ i j, inner ℝ (x i) (x j) = inner ℝ (y i) (y j)) :
    ∃ O : E ≃ₗᵢ[ℝ] E, ∀ i, O (x i) = y i := by
  let X := Fintype.linearCombination ℝ x
  let Y := Fintype.linearCombination ℝ y
  have hn (r : Fin n → ℝ) : ‖Y r‖ = ‖X r‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖∑ i, r i • y i‖ ^ 2 = ‖∑ i, r i • x i‖ ^ 2
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, hg]
  obtain ⟨B,hB⟩ := X.rangeRestrict.exists_rightInverse_of_surjective
    X.range_rangeRestrict
  have hb : Function.RightInverse B X.rangeRestrict := LinearMap.ext_iff.mp hB
  have hBX (v : LinearMap.range X) : X (B v) = (v : E) :=
    congrArg Subtype.val (hb v)
  let L : LinearMap.range X →ₗᵢ[ℝ] E :=
    { toLinearMap := Y.comp B
      norm_map' := fun v => (hn (B v)).trans (by rw [hBX]; rfl) }
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  have he (r : Fin n → ℝ) : L.extend (X r) = Y r := by
    change L.extend (X.rangeRestrict r : E) = _
    rw [LinearIsometry.extend_apply]
    change Y (B (X.rangeRestrict r)) = Y r
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, hn, map_sub, hBX]
    simp
  simpa [X, Y] using he (Pi.single i 1)

theorem related_iff_gram : Related x y ↔ SignedGram x y := by
  constructor
  · rintro ⟨O, σ, d, h⟩
    refine ⟨σ, d, fun i j => ?_⟩
    rw [← O.inner_map_map (x i) (x j), h, h]
  · rintro ⟨σ, d, hg⟩
    obtain ⟨O, h⟩ := isometry_of_gram (y := fun i => d i • y (σ i)) hg
    exact ⟨O, σ, d, h⟩

/-- All members of the reference orbit attain the same feasible benchmark.
This does not require the global upper bound. -/
theorem cube_orbit {z : Fin 7 → E} (h : Related z witness) :
    maxSignedSum z = 1 ∧ normSum z = 4 / 3 + 1 / √3 :=
  ⟨h.cap.trans witness_cap, h.length.trans (witness_length.trans benchmark_eq)⟩

end QubitSettings.Seven
