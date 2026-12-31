import QubitMeasurements.Seven.Slack

/-!
# Two literal strict-slack tests from Proposition 4.1

The row order is ascending unlisted word and the column order is ascending
omitted index in the template. The integer matrix
tests concern these displayed matrices. The last obstruction is checked
directly on the literal signs, independently of interpolation or orbit lookup.
-/

namespace QubitSettings.Seven.Slack

/-- Key 615305063778353427, template 6, deletion mask 665857.
Active words [1, 3, 7, 15, 31, 32, 33, 37, 39, 48, 52, 53, 55, 60, 62, 63].
Omitted column indices [0, 8, 11, 13, 17, 19]. -/
def benchmark : Fin 48 → Fin 6 → ℤ :=
  ![![1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1],
    ![1, 1, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 1],
    ![1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1, 1],
    ![1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1, 0],
    ![1, 1, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0, 1],
    ![1, 0, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 0],
    ![0, 0, 1, 1, 0, 0],
    ![1, 0, 1, 0, 0, 1],
    ![0, 0, 1, 1, 0, 0],
    ![1, 1, 1, 0, 0, 0],
    ![0, 1, 1, 0, 0, 0],
    ![1, 0, 1, 0, 0, 1],
    ![0, 0, 1, 0, 0, 0],
    ![1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, 1],
    ![1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, 0],
    ![1, 1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 1],
    ![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0, 1],
    ![0, 0, 1, 0, 1, 0],
    ![0, 0, 1, 0, 1, 1],
    ![0, 1, 1, 0, 1, 0],
    ![0, 1, 1, 0, 1, 0],
    ![0, 0, 1, 1, 0, 0],
    ![0, 0, 1, 0, 0, 1],
    ![0, 0, 1, 1, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0, 1],
    ![0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, 1],
    ![0, 1, 0, 0, 1, 0],
    ![0, 1, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1]]

def benchmarkWitness : Fin 6 → ℤ :=
  ![1, 1, 1, 1, 1, 1]

/-- Key 391682001673, template 7, deletion mask 663953.
Active words [1, 3, 7, 31, 32, 37, 39, 47, 48, 52, 53, 54, 56, 62, 63].
Omitted column indices [0, 4, 7, 8, 13, 17, 19]. -/
def blocked : Fin 49 → Fin 7 → ℤ :=
  ![![1, 0, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, -1, 0],
    ![1, 0, -1, 1, 1, 0, 0],
    ![0, 0, -1, 1, 0, 0, 0],
    ![1, 0, 0, 0, 1, -1, 0],
    ![1, 1, 0, 0, 0, 1, 0],
    ![0, 1, 0, 0, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0, -1],
    ![0, 1, 0, 0, 0, 0, -1],
    ![1, 1, -1, 1, 1, 1, 1],
    ![0, 1, -1, 1, 0, 0, 1],
    ![1, 1, 0, 0, 1, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0],
    ![1, -1, 0, 0, 0, 0, 0],
    ![0, -1, -1, 0, 1, 0, 0],
    ![1, -1, 0, 0, 0, 0, 0],
    ![0, -1, -1, 0, 1, 1, 0],
    ![1, -1, 0, 1, 0, 0, 0],
    ![0, -1, -1, 1, 0, 0, 0],
    ![1, -1, 1, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 1, 0],
    ![1, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 1, -1, 0],
    ![1, 0, 0, 0, 0, 0, -1],
    ![0, 0, -1, 0, 1, 0, -1],
    ![1, 0, 0, 1, 0, 0, 1],
    ![0, 0, -1, 1, 0, -1, 1],
    ![1, 0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, -1, 1, 0, -1, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, -1, 0, 1, 0, 0],
    ![0, 0, -1, 0, 1, -1, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, -1, 1, 0, 0, -1],
    ![0, 0, 0, 1, 0, 0, -1],
    ![0, 0, -1, 0, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 0, -1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, -1, 1, 0, 0, 0],
    ![0, 0, -1, 1, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1, -1, 0],
    ![0, 0, -1, 1, 0, 0, -1],
    ![0, 0, -1, 1, 1, 0, -1],
    ![0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, -1, 1]]

def blockedWitness : Fin 49 → ℤ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1]

set_option maxHeartbeats 2000000 in
theorem benchmark_positive : Positive benchmark benchmarkWitness := by
  decide +kernel

theorem benchmark_linear : Feasible benchmark :=
  benchmark_positive.feasible

/-- Changing just the first coefficient from one to zero violates strictness. -/
theorem benchmark_tamper : ¬ Positive benchmark ![0, 1, 1, 1, 1, 1] := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem blocked_obstruction : Obstruction blocked blockedWitness := by
  decide +kernel

theorem blocked_linear : ¬ Feasible blocked :=
  blocked_obstruction.infeasible

def leftWords : Fin 6 → Fin 64 := ![11, 23, 61, 39, 48, 62]
def rightWords : Fin 6 → Fin 64 := ![3, 31, 47, 53, 54, 56]

set_option maxHeartbeats 2000000 in
theorem blocked_balance : Balanced leftWords rightWords := by
  decide +kernel

/-- The actual G2 list with key 391682001673 is impossible under the cap.
Its tight words would also force word 11, which is absent from this list. -/
theorem blocked_exact_list (x : Fin 7 → EuclideanSpace ℝ (Fin 3))
    (hc : maxSignedSum x ≤ 1) :
    ¬ (∀ t : Fin 64, deficit x t = 0 ↔ t ∈ [1, 3, 7, 31, 32, 37, 39, 47, 48, 52, 53, 54, 56, 62, 63]) := by
  intro hex
  have ht (r : Fin 6) : deficit x (rightWords r) = 0 := by
    have hr : ∀ i, rightWords i ∈ [1, 3, 7, 31, 32, 37, 39, 47, 48, 52, 53, 54, 56, 62, 63] := by decide +kernel
    exact (hex _).mpr (hr r)
  have h11 : deficit x 11 = 0 := blocked_balance.force hc ht 0
  have hm := (hex 11).mp h11
  revert hm
  decide +kernel

end QubitSettings.Seven.Slack
