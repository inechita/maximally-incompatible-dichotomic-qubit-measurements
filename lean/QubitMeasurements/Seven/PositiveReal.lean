import QubitMeasurements.Seven.Omitted
import QubitMeasurements.Seven.PositiveExtension

/-!
# From integer rows to strict linear feasibility

The interpolation weights restrict to a witness in any ordering of the
deleted columns. Separately, a tuple realizing a positive multiple of the
22 samples satisfies the cap and has exactly the prescribed contacts.
The existence of such a tuple is a geometric question.
-/

namespace QubitSettings.Seven.Census.Positive

open Interpolation

local notation "V3" => EuclideanSpace ℝ (Fin 3)

variable {a : Fin 11} {m : ℕ} {v : Fin 22 → ℤ}

/-- The original integer weights suffice. The rows may be any selection
of unlisted words and the columns enumerate the deleted positions once. -/
theorem positive_of_strict
    (h : Strict (fun t => ((∑ k, table a t k * v k : ℤ) : ℝ)) (retained a m))
    (hz : ∀ k : Fin 22, m.testBit k.val = false → v k = 0)
    {r n : ℕ} (row : Fin r → Fin 64) (col : Fin n → Fin 22)
    (hr : ∀ i, row i ∉ retained a m) (hc : Function.Injective col)
    (hd : ∀ k : Fin 22, m.testBit k.val = true ↔ ∃ j, col j = k) :
    Slack.Positive (restriction a row col) (fun j => v (col j)) := by
  intro i
  have hp : 0 < ((∑ k, table a (row i) k * v k : ℤ) : ℝ) :=
    lt_of_le_of_ne (h (row i)).1 (fun e => hr i ((h (row i)).2.mp e.symm))
  have hs : ∑ k ∈ Finset.univ.image col, table a (row i) k * v k =
      ∑ k, table a (row i) k * v k := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro k _ hk
    have hb : m.testBit k.val = false := by
      cases he : m.testBit k.val with
      | false => rfl
      | true =>
        obtain ⟨j, rfl⟩ := (hd k).mp he
        exact (hk (Finset.mem_image_of_mem col (Finset.mem_univ j))).elim
    rw [hz k hb, mul_zero]
  rw [Finset.sum_image hc.injOn] at hs
  unfold restriction
  rw [hs]
  exact_mod_cast hp

theorem feasible_of_strict
    (h : Strict (fun t => ((∑ k, table a t k * v k : ℤ) : ℝ)) (retained a m))
    (hz : ∀ k : Fin 22, m.testBit k.val = false → v k = 0)
    {r n : ℕ} (row : Fin r → Fin 64) (col : Fin n → Fin 22)
    (hr : ∀ i, row i ∉ retained a m) (hc : Function.Injective col)
    (hd : ∀ k : Fin 22, m.testBit k.val = true ↔ ∃ j, col j = k) :
    Slack.Feasible (restriction a row col) :=
  (positive_of_strict h hz row col hr hc hd).feasible

/-- Checking a candidate on the 22 samples is equivalent to checking all
64 deficits. The scale factor is arbitrary here. -/
theorem samples_iff (a : Fin 11) (x : Fin 7 → V3) (v : Fin 22 → ℤ) (c : ℝ) :
    (∀ k, Slack.deficit x (tope a k) = c * (v k : ℝ)) ↔
    ∀ t, Slack.deficit x t = c * ((∑ k, table a t k * v k : ℤ) : ℝ) := by
  constructor
  · intro h t
    rw [interpolate_deficit a x t]
    simp only [h, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_left_comm c]
  · intro h k
    rw [h]
    simp only [Int.cast_sum, Int.cast_mul]
    exact congrArg (c * ·) (recover a (fun j => (v j : ℝ)) k)

/-- Restore all signed sums from the normalized representatives. -/
theorem cap_exact_iff {x : Fin 7 → V3} {A : Finset (Fin 64)} :
    maxSignedSum x ≤ 1 ∧ Transport.Exact x A ↔ Strict (Slack.deficit x) A := by
  refine ⟨fun h => strict_of_cap h.1 h.2, fun h => ⟨?_, fun t => (h t).2⟩⟩
  refine maxSignedSum_le_iff.mpr fun s => le_of_sq_le_sq ?_ zero_le_one
  have ht := (h (Transport.encode s)).1
  have he : (∑ i, Slack.word (Transport.encode s) i • x i) =
      (s 0)⁻¹ • ∑ i, s i • x i := by
    simp only [Transport.word_encode, mul_smul, Finset.smul_sum]
  rw [Slack.deficit, he, norm_units_zsmul, sub_nonneg] at ht
  rw [one_pow]
  exact ht

/-- Realization of the sample ray implies the cap and the precise tight
set, including every tie. This implication does not require rank three. -/
theorem cap_exact_of_samples
    (h : Strict (fun t => ((∑ k, table a t k * v k : ℤ) : ℝ)) (retained a m))
    {x : Fin 7 → V3} {c : ℝ} (hc : 0 < c)
    (hx : ∀ k, Slack.deficit x (tope a k) = c * (v k : ℝ)) :
    maxSignedSum x ≤ 1 ∧ Transport.Exact x (retained a m) := by
  apply cap_exact_iff.mpr
  intro t
  rw [(samples_iff a x v c).mp hx t]
  refine ⟨mul_nonneg hc.le (h t).1, ?_⟩
  rw [mul_eq_zero, or_iff_right hc.ne']
  exact (h t).2

/-- The same conditional conclusion in the orbit-key orientation. -/
theorem cap_key_of_samples
    (h : Strict (fun t => ((∑ k, table a t k * v k : ℤ) : ℝ)) (retained a m))
    {σ : Equiv.Perm (Fin 7)} {d : Fin 7 → ℤˣ} {key : ℕ}
    (hb : Transport.mask σ d (retained a m) = unpack key)
    {y : Fin 7 → V3} {c : ℝ} (hc : 0 < c)
    (hy : ∀ k, Slack.deficit (Transport.switch σ d y) (tope a k) = c * (v k : ℝ)) :
    maxSignedSum y ≤ 1 ∧ Transport.Exact y (unpack key) := by
  have hs := cap_exact_of_samples h hc hy
  rw [(Transport.switch_related σ d y).cap, Transport.exact_switch_iff, hb] at hs
  exact hs

end QubitSettings.Seven.Census.Positive
