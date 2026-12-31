import QubitMeasurements.Seven.A4Gram

/-!
# The frame-error identity

The error is the sum of squares of the entries of the trace-free
frame. Unit directions are free at zero columns. Their effect on the
ray sum cancels, as the identity holds for every such choice.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

structure Directions (z u : Fin n → V3) : Prop where
  unit : ∀ i, ‖u i‖ = 1
  along : ∀ i, z i = ‖z i‖ • u i

theorem directions_exist (z : Fin n → V3) : ∃ u, Directions z u := by
  have aux (i : Fin n) : ∃ v : V3, ‖v‖ = 1 ∧ z i = ‖z i‖ • v := by
    by_cases h : z i = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    exact ⟨‖z i‖⁻¹ • z i, by simp [norm_smul, h], by simp [smul_smul, h]⟩
  choose u hu he using aux
  exact ⟨u, hu, he⟩

def frame (z u : Fin n → V3) (a b : Fin 3) : ℝ :=
  ∑ i, ‖z i‖ * (u i a * u i b)

def errorSq (z u : Fin n → V3) : ℝ :=
  ∑ a, ∑ b, (frame z u a b - if a = b then normSum z / 3 else 0) ^ 2

theorem error_nonneg (z u : Fin n → V3) : 0 ≤ errorSq z u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frame_trace {z u : Fin n → V3} (hu : Directions z u) :
    ∑ a, frame z u a a = normSum z := by
  unfold frame normSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hu.unit i
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [← Finset.mul_sum]
  simp only [← sq, h, mul_one]

theorem trace_free {z u : Fin n → V3} (hu : Directions z u) :
    errorSq z u = (∑ a, ∑ b, frame z u a b ^ 2) - (normSum z) ^ 2 / 3 := by
  rw [← frame_trace hu]
  unfold errorSq
  rw [← frame_trace hu]
  simp [Fin.sum_univ_three]
  ring

theorem frame_square {z u : Fin n → V3} (hu : Directions z u) :
    (∑ i, ∑ j, inner ℝ (z i) (z j) * inner ℝ (u i) (u j)) =
      ∑ a, ∑ b, frame z u a b ^ 2 := by
  calc
    _ = ∑ i, ∑ j, ‖z i‖ * ‖z j‖ * inner ℝ (u i) (u j) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h := congrArg₂ (inner ℝ) (hu.along i) (hu.along j)
      rw [h, real_inner_smul_left, real_inner_smul_right]
      ring
    _ = _ := by
      simp only [frame, PiLp.inner_apply, Fin.sum_univ_three, sq, Finset.sum_mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp
      ring

def imageVec (u : Fin 6 → V3) (a : Fin 5) : V3 :=
  ∑ i, vec a i • u i

theorem image_square (u : Fin 6 → V3) (a : Fin 5) :
    ‖imageVec u a‖ ^ 2 = ∑ i, ∑ j, vec a i * vec a j * inner ℝ (u i) (u j) := by
  rw [← real_inner_self_eq_norm_sq, imageVec, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc, mul_left_comm]

def budget (z : Fin 6 → V3) : ℝ :=
  3 - (∑ i, ‖z i‖ ^ 2) - 2 / 3 * (normSum z) ^ 2

theorem frame_identity {x : Fin 7 → V3} {w : Fin 5 → ℝ} {u : Fin 6 → V3}
    (h : Decomposition x w) (hu : Directions (merged x) u) :
    budget (merged x) = 2 * errorSq (merged x) u +
      2 * ∑ a, w a * ‖imageVec u a‖ ^ 2 := by
  have hc := contract h (fun i j => inner ℝ (u i) (u j))
    (fun i => by rw [real_inner_self_eq_norm_sq, hu.unit, one_pow])
  rw [frame_square hu] at hc
  simp_rw [← image_square] at hc
  rw [budget, trace_free hu]
  linarith only [gram_trace h, hc]

theorem marked_bound {x : Fin 7 → V3} {w : Fin 5 → ℝ} {u : Fin 6 → V3}
    (h : Decomposition x w) (hw : ∀ i, 0 ≤ w i) (hu : Directions (merged x) u) :
    2 * errorSq (merged x) u + 2 * w 1 * ‖u 0 + u 1 + u 4‖ ^ 2 ≤ budget (merged x) := by
  have hm : imageVec u 1 = u 0 + u 1 + u 4 := by
    simp [imageVec, vec, normals, Fin.sum_univ_succ, add_assoc]
  rw [frame_identity h hu, ← hm, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun a => w a * ‖imageVec u a‖ ^ 2)
      (fun a _ => mul_nonneg (hw a) (sq_nonneg _)) (Finset.mem_univ 1)) (by norm_num))

end

end QubitSettings.Seven.Census.Thirteen.A4
