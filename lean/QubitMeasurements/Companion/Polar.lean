import QubitMeasurements.Companion.Defs
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Polarity of the moment image

In the vector formulation of Maley, §2, the image of the unit ℓ¹ ball under
the moment map has polar given by the signed-sum constraint. We prove the
converse by separating a point from this compact convex image and testing
the separator on families concentrated at one outcome word.
-/

noncomputable section
open scoped RealInnerProductSpace

namespace QubitSettings.Companion

variable {g : ℕ}

private def ball₁ (g : ℕ) : Set (Sign g → V) := {v | ∑ s, ‖v s‖ ≤ (1 : ℝ)}

private lemma closed_image (g : ℕ) : IsClosed (moments '' ball₁ g) := by
  have hb : IsCompact (ball₁ g) := by
    refine (isCompact_closedBall (0 : Sign g → V) 1).of_isClosed_subset ?_ ?_
    · unfold ball₁
      exact isClosed_le (by fun_prop) continuous_const
    · intro v hv
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro s
      exact (Finset.single_le_sum (f := fun t => ‖v t‖)
        (fun t _ => norm_nonneg _) (Finset.mem_univ s)).trans hv
  exact (hb.image (by unfold moments; fun_prop)).isClosed

private lemma convex_image (g : ℕ) : Convex ℝ (moments '' ball₁ g) := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb hab
  refine ⟨a • v + b • w, ?_, ?_⟩
  · change ∑ s, ‖(a • v + b • w) s‖ ≤ (1 : ℝ)
    calc
      _ ≤ ∑ s, (a * ‖v s‖ + b * ‖w s‖) := Finset.sum_le_sum fun s _ => by
        simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
          norm_add_le (a • v s) (b • w s)
      _ = a * (∑ s, ‖v s‖) + b * (∑ s, ‖w s‖) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)
      _ = 1 := by simpa using hab
  · funext i
    simp only [moments, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul, mul_comm]

private lemma pairing_moments (v : Sign g → V) (x : Fin g → V) :
    pairing (moments v) x = ∑ s, ⟪v s, ∑ i, s i • x i⟫ := by
  simp only [pairing, moments, sum_inner, inner_sum, real_inner_smul_left,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, bit]
  exact Finset.sum_comm

/-- Represent a functional on the product by expanding each component in
the Euclidean orthonormal basis. -/
private lemma represent (f : (Fin g → V) →L[ℝ] ℝ) :
    ∃ x : Fin g → V, ∀ u, pairing u x = f u := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let T (i : Fin g) := f.comp (ContinuousLinearMap.single ℝ (fun _ : Fin g => V) i)
  let x (i : Fin g) := ∑ j, T i (e j) • e j
  have h (i : Fin g) (v : V) : ⟪v, x i⟫ = T i v := by
    have he := congrArg (T i) (e.sum_repr' v)
    simp only [map_sum, map_smul, smul_eq_mul] at he
    simp only [x, inner_sum, real_inner_smul_right]
    rw [← he]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (e j) v, mul_comm]
  refine ⟨x, fun u => ?_⟩
  simp only [pairing, h]
  exact ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin g => V) f u

private lemma signed_test {x : Fin g → V}
    (h : ∀ v ∈ ball₁ g, pairing (moments v) x ≤ 1) : maxSignedSum x ≤ 1 := by
  refine maxSignedSum_le_iff.2 fun s => ?_
  let w := ∑ i, s i • x i
  change ‖w‖ ≤ 1
  by_cases hw : w = 0
  · simp [hw]
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  let z := ‖w‖⁻¹ • w
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hn]
  have hzw : ⟪z, w⟫ = ‖w‖ := by
    unfold z
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn]
  let v : Sign g → V := fun t => if t = s then z else 0
  have hv : v ∈ ball₁ g := by simp [ball₁, v, apply_ite norm, hz]
  have hp := h v hv
  rw [pairing_moments, Finset.sum_eq_single s] at hp
  · change ⟪v s, w⟫ ≤ 1 at hp
    simpa [v, hzw] using hp
  · intro t _ hts
    simp [v, hts]
  · simp

/-- The moment image of the unit ℓ¹ ball is the polar of the feasible
signed-sum ball, for every number of settings. -/
theorem polar_iff (u : Fin g → V) :
    (∃ v : Sign g → V, (∑ s, ‖v s‖) ≤ 1 ∧ moments v = u) ↔
      ∀ x : Fin g → V, maxSignedSum x ≤ 1 → pairing u x ≤ 1 := by
  constructor
  · rintro ⟨v, hv, rfl⟩ x hx
    rw [pairing_moments]
    refine le_trans (Finset.sum_le_sum fun s _ => ?_) hv
    exact (real_inner_le_norm _ _).trans (by
      simpa using mul_le_mul_of_nonneg_left (maxSignedSum_le_iff.mp hx s) (norm_nonneg (v s)))
  · intro h
    change u ∈ moments '' ball₁ g
    by_contra hu
    obtain ⟨f, c, hb, hs⟩ :=
      geometric_hahn_banach_closed_point (convex_image g) (closed_image g) hu
    have hc : 0 < c := by
      have h0 : (0 : Fin g → V) ∈ moments '' ball₁ g :=
        ⟨0, by simp [ball₁], by funext i; simp [moments]⟩
      simpa using hb 0 h0
    obtain ⟨x, hx⟩ := represent (c⁻¹ • f)
    have he (y : Fin g → V) : pairing y x = f y / c := by
      rw [hx, smul_apply, smul_eq_mul, div_eq_inv_mul]
    have htest : maxSignedSum x ≤ 1 := by
      refine signed_test fun v hv => ?_
      rw [he, div_le_iff₀ hc, one_mul]
      exact (hb (moments v) ⟨v, hv, rfl⟩).le
    have hf := h x htest
    rw [he, div_le_iff₀ hc, one_mul] at hf
    exact hs.not_ge hf

end QubitSettings.Companion
