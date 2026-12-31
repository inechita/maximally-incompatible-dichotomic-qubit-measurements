import QubitMeasurements.Companion.Matrix

/-!
# Unit Bloch directions give sharp two-outcome measurements

The two effects are positive, idempotent and trace one. This also
distinguishes the sharp lines from constant deterministic observables.
-/

noncomputable section
open scoped ComplexOrder
namespace QubitSettings.Companion

private lemma idempotent {P : M2} (ht : P.trace = 1) (hd : P.det = 0) : P * P = P := by
  have ha : P.adjugate = 1 - P := by
    rw [Matrix.adjugate_fin_two]
    rw [Matrix.trace_fin_two] at ht
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linear_combination ht
  have he := Matrix.mul_adjugate P
  rw [ha, hd, zero_smul, mul_sub, mul_one] at he
  exact (sub_eq_zero.mp he).symm

theorem projectors {v : V} (hv : ‖v‖ = 1) (s : ℤˣ) :
    let P := matrixEffect (pauli (0, v)) s
    P.PosSemidef ∧ P.trace = 1 ∧ P * P = P := by
  let b := effect (0, v) s
  have hf : b.1 = (2 : ℝ)⁻¹ := by simp [b, effect, ident]
  have hn : ‖b.2‖ = (2 : ℝ)⁻¹ := by
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      norm_num [b, effect, ident, norm_smul, hv]
  rw [← pauli_effect]
  change (pauli b).PosSemidef ∧ (pauli b).trace = 1 ∧ pauli b * pauli b = pauli b
  have ht : (pauli b).trace = 1 := by rw [pauli_trace, hf]; norm_num
  have hd : (pauli b).det = 0 := by rw [pauli_det, hf, hn, sub_self]; simp
  exact ⟨(pauli_posSemidef _).mpr (show ‖b.2‖ ≤ b.1 by rw [hf, hn]), ht, idempotent ht hd⟩

end QubitSettings.Companion
