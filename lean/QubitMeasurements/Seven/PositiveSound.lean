import QubitMeasurements.Seven.PositiveTest
import QubitMeasurements.Seven.PositiveDigits
import QubitMeasurements.Seven.PositiveReal

/-!
# Soundness of the positive certificate test

For the signed row sum q we pack 2047 + q off the chamber and 2048 + q
on the chamber. The latter rows are checked directly against the samples.
All 22 weights are at most 31. Thus −1364 ≤ q ≤ 682, which rules out
carries and keeps the subtraction in the common offset exact.
-/

namespace QubitSettings.Seven.Census.Positive

open Interpolation

local notation "W" => Fin 64

def digit (a : Fin 11) (w : ℕ) (t : W) : ℕ :=
  offset w + pad a t + ∑ k, shifted a t k * weight w k

private theorem distribute (s : W → Fin 22 → ℕ) (v : Fin 22 → ℕ) (p : W → ℕ) :
    (∑ k, ∑ t, s t k * p t * v k) = ∑ t, ∑ k, s t k * v k * p t := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun k _ => mul_right_comm _ _ _

theorem combination_eq (a : Fin 11) (w : ℕ) :
    combination a w = encode (digit a w) := by
  simp only [combination, units_eq, padding_eq, column_eq, encode, digit,
    Finset.mul_sum, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  exact congrArg (fun n : ℕ => (∑ t : W, offset w * 4096 ^ t.val) +
    (∑ t, pad a t * 4096 ^ t.val) + n)
    (distribute (shifted a) (weight w) (fun t => 4096 ^ t.val))

theorem total_le (w : ℕ) : ∑ k, weight w k ≤ 682 := by
  calc
    _ ≤ ∑ _k : Fin 22, (31 : ℕ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      unfold weight
      omega
    _ = 682 := by norm_num

theorem digit_lt (a : Fin 11) (w : ℕ) (t : W) : digit a w t < 4096 := by
  have h : ∑ k, shifted a t k * weight w k ≤ 3 * ∑ k, weight w k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ ?_
    unfold shifted
    omega
  have hp : pad a t ≤ 1 := by unfold pad; split <;> decide
  have htotal := total_le w
  unfold digit offset
  omega

theorem digit_eq (a : Fin 11) (w : ℕ) (t : W) :
    (digit a w t : ℤ) = 2047 + (pad a t : ℤ) + ∑ k, table a t k * value w k := by
  have h : 2 * ∑ k, weight w k ≤ 2047 := by have := total_le w; omega
  have hs (k : Fin 22) : table a t k = (shifted a t k : ℤ) - 2 := rfl
  simp only [digit, offset, Nat.cast_add, Nat.cast_sub h, Nat.cast_mul, Nat.cast_sum,
    hs, value, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem off_chamber {a : Fin 11} {w : ℕ}
    (hp : (combination a w &&& (2048 * units)) = 2048 * units)
    (t : W) (ht : t ∉ template a) : 0 < ∑ k, table a t k * value w k := by
  have hm : 2048 * units = marks := by rw [marks, encode, units_eq, Finset.mul_sum]
  rw [combination_eq, hm] at hp
  have h := marks_test (digit_lt a w) hp t
  have hd := digit_eq a w t
  rw [pad, if_neg ht] at hd
  omega

theorem sampled (a : Fin 11) (w : ℕ) (k : Fin 22) :
    ((∑ j, table a (tope a k) j * value w j : ℤ) : ℝ) = (value w k : ℝ) := by
  simp only [Int.cast_sum, Int.cast_mul]
  exact recover a (fun j => (value w j : ℝ)) k

private theorem in_template {a : Fin 11} {t : W} (ht : t ∈ template a) :
    ∃ k, tope a k = t := by
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp ht
  refine ⟨⟨j, by simpa only [template_size] using hj⟩, ?_⟩
  rw [tope_eq]
  exact hjt

/-- The test proves strict positivity at every unlisted word, including
the deleted sample positions, and exact zeros at all retained ones. -/
theorem test_sound {a : Fin 11} {m w : ℕ} (h : test a m w = true) :
    Strict (fun t => ((∑ k, table a t k * value w k : ℤ) : ℝ)) (retained a m) ∧
    ∀ k : Fin 22, m.testBit k.val = false → value w k = 0 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hz (k : Fin 22) (hk : m.testBit k.val = false) : value w k = 0 := by
    rw [h.1 k, decide_eq_false_iff_not] at hk
    unfold value
    omega
  refine ⟨fun t => ?_, hz⟩
  by_cases ht : t ∈ retained a m
  · obtain ⟨k, hk, rfl⟩ := mem_retained.mp ht
    simp only [sampled, hz k hk, Int.cast_zero, le_refl, ht, and_self]
  have hp : 0 < ((∑ k, table a t k * value w k : ℤ) : ℝ) := by
    by_cases ht' : t ∈ template a
    · obtain ⟨k, rfl⟩ := in_template ht'
      have hk : m.testBit k.val = true := by
        cases e : m.testBit k.val with
        | false => exact (ht (mem_retained.mpr ⟨k, e, rfl⟩)).elim
        | true => rfl
      rw [h.1 k, decide_eq_true_eq] at hk
      rw [sampled, value]
      exact_mod_cast hk
    exact_mod_cast off_chamber h.2 t ht'
  exact ⟨hp.le, iff_of_false hp.ne' ht⟩

theorem Record.sound {e : Record} (he : e.check = true) :
    Strict (fun t => ((∑ k, table e.chamber t k * value e.samples k : ℤ) : ℝ))
      (retained e.chamber e.deleted) ∧
    (∀ k : Fin 22, e.deleted.testBit k.val = false → value e.samples k = 0) ∧
    ∃ σ d, Transport.mask σ d (retained e.chamber e.deleted) = unpack e.key := by
  rw [Record.check, Bool.and_eq_true] at he
  obtain ⟨ht, hb⟩ := he
  exact ⟨(test_sound ht).1, (test_sound ht).2, bind_sound hb⟩

theorem Record.quadratic {e : Record} (he : e.check = true) :
    ∃ G, Strict (form 0 G) (unpack e.key) := by
  obtain ⟨hs, _, σ, d, hb⟩ := Record.sound he
  obtain ⟨G, hg, _⟩ := strict_extension hs
  rw [← hb]
  exact strict_transport hg σ d

end QubitSettings.Seven.Census.Positive
