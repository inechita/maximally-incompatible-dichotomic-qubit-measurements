import QubitMeasurements.Seven.A4SecondPrice

/-!
# Cancelling the four common columns in the frame difference

Each column contributes the same rank-one matrix after switching
its sign. The proof also covers length zero, so the two families of
unit directions can be chosen independently.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4

noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)

def centered {n : ℕ} (z u : Fin n → V3) (a b : Fin 3) : ℝ :=
  frame z u a b - if a = b then normSum z / 3 else 0

def discrepancy (x u : Fin 7 → V3) (v : Fin 6 → V3) : ℝ :=
  2 * ∑ a, ∑ b, (centered x u a b - centered (merged x) v a b) ^ 2

def pairLength (x : Fin 7 → V3) := ‖x 0‖ + ‖x 1‖

def loss (x : Fin 7 → V3) := pairLength x - ‖x 0 - x 1‖

theorem length_loss (x : Fin 7 → V3) : normSum x - normSum (merged x) = loss x := by
  simp [normSum, merged, loss, pairLength, Fin.sum_univ_succ]
  ring

theorem common_entry {z w u v : V3} (hz : z = ‖z‖ • u) (hw : w = ‖w‖ • v)
    (he : z = w ∨ z = -w) (a b : Fin 3) : ‖z‖ * (u a * u b) = ‖w‖ * (v a * v b) := by
  have hn : ‖z‖ = ‖w‖ := by rcases he with e | e <;> simp [e]
  rw [hn] at hz ⊢
  by_cases h : ‖w‖ = 0
  · rw [h, zero_mul, zero_mul]
  have eq : z a * z b = w a * w b := by rcases he with e | e <;> simp [e]
  rw [hz] at eq
  conv_rhs at eq => rw [show w a = ‖w‖ * v a by exact congrArg (fun z : V3 => z a) hw,
    show w b = ‖w‖ * v b by exact congrArg (fun z : V3 => z b) hw]
  simp only [PiLp.smul_apply, smul_eq_mul] at eq
  apply mul_left_cancel₀ h
  linarith only [eq]

def replacementFrame (p : Fin 3 → ℝ) (w : Fin 3 → V3) (a b : Fin 3) :=
  ∑ i, p i * (w i a * w i b)

def signedLengths (x : Fin 7 → V3) : Fin 3 → ℝ := ![‖x 0‖, ‖x 1‖, -‖x 0 - x 1‖]

def three (u : Fin 7 → V3) (v : Fin 6 → V3) : Fin 3 → V3 := ![u 0, u 1, v 0]

theorem cancel_entries {x u : Fin 7 → V3} {v : Fin 6 → V3}
    (hu : Directions x u) (hv : Directions (merged x) v) (a b : Fin 3) :
    frame x u a b - frame (merged x) v a b = replacementFrame (signedLengths x) (three u v) a b := by
  have h (i : Fin 7) (j : Fin 6) (he : x i = merged x j ∨ x i = -merged x j) :=
    common_entry (hu.along i) (hv.along j) he a b
  have h2 := h 2 5 (Or.inl rfl)
  have h3 := h 3 1 (Or.inl rfl)
  have h4 := h 4 4 (Or.inr (by simp [merged]))
  have h5 := h 5 3 (Or.inr (by simp [merged]))
  have h6 := h 6 2 (Or.inr (by simp [merged]))
  simp only [show merged x 5 = x 2 from rfl, show merged x 1 = x 3 from rfl,
    show merged x 4 = -x 4 from rfl, show merged x 3 = -x 5 from rfl,
    show merged x 2 = -x 6 from rfl, norm_neg] at h2 h3 h4 h5 h6
  simp [frame, replacementFrame, signedLengths, three, merged, Fin.sum_univ_succ]
  linarith only [h2,h3,h4,h5,h6]

theorem replacement_trace (p : Fin 3 → ℝ) (w : Fin 3 → V3) (hw : ∀ i, ‖w i‖ = 1) :
    ∑ a, replacementFrame p w a a = ∑ i, p i := by
  unfold replacementFrame
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := hw i
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [← Finset.mul_sum]
  simp only [← sq, h, mul_one]

theorem replacement_square (p : Fin 3 → ℝ) (w : Fin 3 → V3) :
    (∑ a, ∑ b, replacementFrame p w a b ^ 2) =
      ∑ i, ∑ j, p i * p j * inner ℝ (w i) (w j) ^ 2 := by
  simp only [replacementFrame, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

theorem difference_square {x u : Fin 7 → V3} {v : Fin 6 → V3}
    (hu : Directions x u) (hv : Directions (merged x) v) :
    discrepancy x u v = 2 * ((∑ i, ∑ j, signedLengths x i * signedLengths x j *
      inner ℝ (three u v i) (three u v j) ^ 2) - loss x ^ 2 / 3) := by
  let F := replacementFrame (signedLengths x) (three u v)
  have hw : ∀ i, ‖three u v i‖ = 1 := by
    intro i
    fin_cases i <;> simp [three, hu.unit, hv.unit]
  have ht : ∑ i, F i i = loss x := by
    rw [replacement_trace _ _ hw]
    simp [loss, pairLength, signedLengths, Fin.sum_univ_three, sub_eq_add_neg]
  have he (a b : Fin 3) : centered x u a b - centered (merged x) v a b =
      F a b - if a = b then loss x / 3 else 0 := by
    unfold centered F
    rw [← cancel_entries hu hv, ← length_loss]
    split <;> ring
  rw [discrepancy, ← replacement_square, ← ht]
  simp_rw [he, ← ht]
  change _ = 2 * ((∑ a, ∑ b, F a b ^ 2) - _)
  simp [Fin.sum_univ_three]
  ring

end

end QubitSettings.Seven.Census.Thirteen.A4
