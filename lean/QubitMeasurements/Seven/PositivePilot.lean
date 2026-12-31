import QubitMeasurements.Seven.Binding
import QubitMeasurements.Seven.FormTransport
import QubitMeasurements.Seven.InterpolationData

/-!
# An exact positive strict-slack record

The supplement's key 946775 uses chamber 0 and deletes the positions
given by 540927. Rows are the unlisted words in increasing order and
columns are the deleted positions in increasing order. The integer check
establishes linear feasibility only. No realization by vectors is asserted.
-/

namespace QubitSettings.Seven.Census.Interpolation.Pilot

def literal : Finset (Fin 64) := (retain 540927 (template 0)).toFinset

def val : Fin 22 → ℤ :=
  ![1, 1, 1, 1, 1, 3, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]

def col : Fin 10 → Fin 22 := ![0, 1, 2, 3, 4, 5, 6, 7, 14, 19]

def weight : Fin 10 → ℤ := ![1, 1, 1, 1, 1, 3, 2, 1, 1, 1]

def row : Fin 52 → Fin 64 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
    36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 50, 52, 53, 54, 55, 58, 61]

def matrix (i : Fin 52) (j : Fin 10) : ℤ := table 0 (row i) (col j)

theorem column_spec : (∀ k : Fin 22, (540927 : ℕ).testBit k.val = true ↔ ∃ j, col j = k) ∧
    (∀ j, val (col j) = weight j) ∧
    (∀ k : Fin 22, (540927 : ℕ).testBit k.val = false → val k = 0) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem row_spec (t : Fin 64) : t ∉ literal ↔ ∃ i, row i = t := by
  unfold literal
  rw [List.mem_toFinset]
  revert t
  decide +kernel

set_option maxHeartbeats 12000000 in
theorem positive : Slack.Positive matrix weight := by decide +kernel

theorem feasible : Slack.Feasible matrix := positive.feasible

theorem tamper : ¬ Slack.Positive matrix ![0, 1, 1, 1, 1, 3, 2, 1, 1, 1] := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem integer_test : ∀ t, (if t ∈ retain 540927 (template 0) then
    (∑ k, table 0 t k * val k) = 0 else 0 < ∑ k, table 0 t k * val k) := by
  decide +kernel

theorem strict : Strict (fun t => ((∑ k, table 0 t k * val k : ℤ) : ℝ)) literal := by
  intro t
  have h := integer_test t
  simp only [literal, List.mem_toFinset]
  split at h
  · rename_i hmem
    simp [hmem, h]
  · rename_i hmem
    have hp : 0 < ((∑ k, table 0 t k * val k : ℤ) : ℝ) := by exact_mod_cast h
    exact ⟨hp.le, iff_of_false hp.ne' hmem⟩

def labels : Equiv.Perm (Fin 7) where
  toFun := ![1, 0, 2, 5, 6, 4, 3]
  invFun := ![1, 0, 2, 6, 5, 3, 4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

set_option maxHeartbeats 3000000 in
theorem binding : ∃ σ d, Transport.mask σ d literal = unpack 946775 := by
  refine ⟨labels, Slack.word 59, ?_⟩
  have h : pack ((retain 540927 (template 0)).map (Transport.perm labels (Slack.word 59))) =
      946775 := by decide +kernel
  rw [← h, unpack_pack]
  ext t
  simp only [literal, Transport.mask, Finset.mem_map, List.mem_toFinset, List.mem_map,
    Equiv.coe_toEmbedding]

end QubitSettings.Seven.Census.Interpolation.Pilot
