import QubitMeasurements.MainResults
import QubitMeasurements.SixOrbit.Axes
import QubitMeasurements.SixOrbit.Cut
import QubitMeasurements.SixOrbit.Scale

/-!
# All optimizers for six vectors

Nechita and Laurent's value `R_six` and the example `SixVec.xtetra` are
used unchanged. The equality argument follows Amos J. Maley,
*Extremal Binary Qubit Measurements: Rigidity, Thresholds, and Cut
Certificates*, §6.1, https://doi.org/10.5281/zenodo.25574378.

`R_six_optimizers` is the vector classification underlying Theorem 6.1.
It treats every maximizing tuple, retaining its column lengths. The
correspondence with quantum measurements is outside this statement.
-/

open scoped RealInnerProductSpace

namespace QubitSettings

namespace SixOrbit

local notation "E" => EuclideanSpace ℝ (Fin 3)

private lemma tetra_lists : ListsLines SixVec.tetra := by
  unfold ListsLines
  decide +kernel

/-- Every maximizing tuple has six unit directions at scale √10.
Each direction is orthogonal to exactly one other direction. -/
theorem optimizer_frame {x : Fin 6 → E} (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 6) :
    let u := fun i => √10 • x i
    (∀ i, ‖u i‖ = 1) ∧
    (∀ i j, i ≠ j → ⟪u i, u j⟫ = 0 ∨ ⟪u i, u j⟫ = 1/2 ∨ ⟪u i, u j⟫ = -(1/2)) ∧
    ∀ i, ∃! j, i ≠ j ∧ ⟪u i, u j⟫ = 0 := by
  intro u
  obtain ⟨hs, hcap⟩ := rescale hf (hl.trans R_six)
  have hu : ∀ i, ‖u i‖ = 1 := lengths hs (SixVec.six_structural hcap)
  have hcut : Supports u := support_of_cut hcap
  have hfr := fun l => SixVec.frame_bound l u hu
  have hlo : 12 ≤ ∑ i, ∑ j, ⟪u i, u j⟫ ^ 2 := by
    have h := hfr (fun _ => 1)
    norm_num at h
    linarith
  obtain ⟨he, hm⟩ := saturation hu hcut hlo
  have hc := inner_values hu hcut hm
  exact ⟨hu, hc, unique_partner hu hc he hfr⟩

theorem related_of_optimal {x : Fin 6 → E}
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 6) : Related x SixVec.xtetra := by
  obtain ⟨hu, hc, hp⟩ := optimizer_frame hf hl
  obtain ⟨O, σ, d, h⟩ := signed_labels tetra_lists hu hc hp
  exact related_of_labels SixVec.tetra O σ d h

/-- The reference tuple is optimal by attainment and invariance. -/
lemma reference_optimal : maxSignedSum SixVec.xtetra ≤ 1 ∧ normSum SixVec.xtetra = R 6 := by
  obtain ⟨x, hf, hl⟩ := (isGreatest_R 6).1
  have h := related_of_optimal hf hl
  exact ⟨h.cap.symm.trans_le hf, h.length.symm.trans hl⟩

end SixOrbit

/-- A tuple maximizes the upstream six-vector problem exactly when a
common orthogonal map sends it to a signed permutation of the six
tetrahedral edge vectors, with the original scale 1/√20. -/
theorem R_six_optimizers (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) :
    maxSignedSum x ≤ 1 ∧ normSum x = R 6 ↔
      ∃ (O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
        (σ : Equiv.Perm (Fin 6)) (d : Fin 6 → ℤˣ),
        ∀ i, O (x i) = d i • SixVec.xtetra (σ i) := by
  constructor
  · exact fun h => SixOrbit.related_of_optimal h.1 h.2
  · intro h
    change SixOrbit.Related x SixVec.xtetra at h
    exact ⟨h.cap.trans_le SixOrbit.reference_optimal.1,
      h.length.trans SixOrbit.reference_optimal.2⟩

/-- The signed, permuted Gram matrix of the reference tuple is also
a complete test for optimality. No spanning hypothesis is required. -/
theorem R_six_optimizer_gram (x : Fin 6 → EuclideanSpace ℝ (Fin 3)) :
    maxSignedSum x ≤ 1 ∧ normSum x = R 6 ↔
      ∃ (σ : Equiv.Perm (Fin 6)) (d : Fin 6 → ℤˣ), ∀ i j,
        ⟪x i, x j⟫ = ((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ) *
          ⟪SixVec.xtetra (σ i), SixVec.xtetra (σ j)⟫ := by
  constructor
  · exact fun h => (SixOrbit.related_of_optimal h.1 h.2).gram
  rintro ⟨σ, d, hd⟩
  let y := fun i => d i • SixVec.xtetra (σ i)
  have hy : SixOrbit.Related y SixVec.xtetra :=
    ⟨LinearIsometryEquiv.refl ℝ _, σ, d, fun _ => rfl⟩
  obtain ⟨hc, hl⟩ := SixOrbit.cap_length_of_gram (x := x) (y := y) fun i j =>
    (hd i j).trans (SixOrbit.signed_inner _ _ _ _).symm
  rw [hc, hl]
  exact (R_six_optimizers y).mpr hy

end QubitSettings
