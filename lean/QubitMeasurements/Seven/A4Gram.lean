import QubitMeasurements.Seven.A4Pilot

/-!
# Gram data for the six merged columns

The mixed second difference on a square of the sign cube gives eight
times one off-diagonal entry. Once those entries are known a single
word determines the trace. Neither step divides by a column length or
requires the rays to have strictly positive weights.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

local notation "Signs" => Fin 6 → ℤˣ

def turn (s : Signs) (i : Fin 6) : Signs := Function.update s i (-s i)

def vec (a : Fin 5) (i : Fin 6) : ℝ := (normals a i : ℝ)

theorem turn_sum (z : Fin 6 → V3) (s : Signs) (i : Fin 6) :
    (∑ j, turn s i j • z j) = (∑ j, s j • z j) - 2 • (s i • z i) := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp [turn, Units.smul_def, two_smul, sub_eq_add_neg]
  · intro j _ hj
    simp [turn, Function.update_of_ne hj]
  · simp

theorem square_difference (z : Fin 6 → V3) {i j : Fin 6} (hij : i ≠ j) :
    ‖∑ l, (1 : Signs) l • z l‖ ^ 2 - ‖∑ l, turn 1 i l • z l‖ ^ 2 -
      ‖∑ l, turn 1 j l • z l‖ ^ 2 + ‖∑ l, turn (turn 1 i) j l • z l‖ ^ 2 =
      8 * inner ℝ (z i) (z j) := by
  have e : turn 1 i j = 1 := Function.update_of_ne hij.symm _ _
  rw [turn_sum z (turn 1 i), turn_sum z 1 i, turn_sum z 1 j, e]
  simp only [Pi.one_apply, one_smul, two_smul, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_comm (z i) (z j)]
  ring

set_option maxHeartbeats 4000000 in
theorem square_quad : ∀ i j : Fin 6, i ≠ j → ∀ a,
    quad 1 a - quad (turn 1 i) a - quad (turn 1 j) a + quad (turn (turn 1 i) j) a =
      8 * normals a i * normals a j := by decide +kernel

theorem gram_off {x : Fin 7 → V3} {w : Fin 5 → ℝ} (h : Decomposition x w)
    (i j : Fin 6) (hij : i ≠ j) :
    inner ℝ (merged x i) (merged x j) = -∑ a, w a * (vec a i * vec a j) := by
  have e : (∑ a, w a * (quad 1 a : ℝ)) - (∑ a, w a * (quad (turn 1 i) a : ℝ)) -
      (∑ a, w a * (quad (turn 1 j) a : ℝ)) +
      (∑ a, w a * (quad (turn (turn 1 i) j) a : ℝ)) =
      8 * ∑ a, w a * (vec a i * vec a j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc := congrArg (Int.cast (R := ℝ)) (square_quad i j hij a)
    push_cast at hc
    unfold vec
    linear_combination w a * hc
  rw [← h, ← h, ← h, ← h] at e
  linarith only [e, square_difference (merged x) hij]

/-- Contract the corrected Gram matrix with any matrix having diagonal one. -/
theorem contract {x : Fin 7 → V3} {w : Fin 5 → ℝ} (h : Decomposition x w)
    (H : Fin 6 → Fin 6 → ℝ) (hd : ∀ i, H i i = 1) :
    (∑ i, ∑ j, inner ℝ (merged x i) (merged x j) * H i j) +
      (∑ a, w a * ∑ i, ∑ j, vec a i * vec a j * H i j) =
      (∑ i, ‖merged x i‖ ^ 2) + 3 * ∑ a, w a := by
  have hu (i : Fin 6) :
      (∑ j, inner ℝ (merged x i) (merged x j) * H i j) +
        (∑ a, w a * ∑ j, vec a i * vec a j * H i j) =
        ‖merged x i‖ ^ 2 + ∑ a, w a * vec a i ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := Fin 5)), ← Finset.sum_add_distrib,
      Finset.sum_eq_single i]
    · simp [hd, sq]
    · intro j _ hij
      rw [gram_off h i j hij.symm, neg_mul, Finset.sum_mul]
      simp only [mul_assoc, neg_add_cancel]
    · simp
  have ht (a : Fin 5) : ∑ i, vec a i ^ 2 = 3 := by
    unfold vec
    exact_mod_cast short_normals a
  simp only [Finset.mul_sum] at hu ⊢
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 5)), ← Finset.sum_add_distrib]
  simp_rw [hu]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ (α := Fin 6))]
  simp only [← Finset.mul_sum, ht]
  rw [Finset.mul_sum]
  simp only [mul_comm _ (3 : ℝ)]

theorem gram_trace {x : Fin 7 → V3} {w : Fin 5 → ℝ} (h : Decomposition x w) :
    1 = (∑ i, ‖merged x i‖ ^ 2) + 2 * ∑ a, w a := by
  have hc := contract h (fun _ _ => 1) (fun _ => rfl)
  have hs := h 1
  have ha (a : Fin 5) : (quad 1 a : ℝ) = (∑ i, ∑ j, vec a i * vec a j) - 1 := by
    simp [quad, vec, sq, Finset.sum_mul_sum]
  have hn : ‖∑ i, merged x i‖ ^ 2 = ∑ i, ∑ j, inner ℝ (merged x i) (merged x j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  simp only [Pi.one_apply, one_smul, hn, ha, mul_sub, mul_one, Finset.sum_sub_distrib] at hs
  simp only [mul_one] at hc
  linarith

end

end QubitSettings.Seven.Census.Thirteen.A4
