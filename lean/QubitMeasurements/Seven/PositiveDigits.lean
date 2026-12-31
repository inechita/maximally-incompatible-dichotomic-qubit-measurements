import Mathlib.Algebra.BigOperators.Fin

/-!
# Checking 64 inequalities with one mask

Each digit occupies 12 bits. Its top bit records whether the digit is at
least 2048. The strict upper bound on every digit prevents a carry from
changing any other digit's test.
-/

namespace QubitSettings.Seven.Census.Positive

def encode (f : Fin 64 → ℕ) : ℕ := ∑ t, f t * 4096 ^ t.val

def marks : ℕ := encode (fun _ => 2048)

private theorem top_bit {n : ℕ} (f : Fin n → ℕ) (h : ∀ t, f t < 4096) (t : Fin n) :
    (∑ u, f u * 4096 ^ u.val).testBit (12 * t.val + 11) = (f t).testBit 11 := by
  induction n with
  | zero => exact Fin.elim0 t
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
      ← mul_assoc, ← Finset.sum_mul]
    rw [Nat.add_comm, Nat.mul_comm _ 4096]
    have h0 : f 0 < 2 ^ 12 := h 0
    rw [show (4096 : ℕ) = 2 ^ 12 from rfl, Nat.testBit_two_pow_mul_add _ h0]
    refine Fin.cases ?_ (fun u => ?_) t
    · rfl
    · rw [Fin.val_succ, if_neg (by omega),
        show 12 * (u.val + 1) + 11 - 12 = 12 * u.val + 11 by omega]
      exact ih (fun v => f v.succ) (fun v => h v.succ) u

/-- Every marked bit of the packed sum certifies the corresponding digit bound. -/
theorem marks_test {f : Fin 64 → ℕ} (h : ∀ t, f t < 4096)
    (hp : (encode f &&& marks) = marks) (t : Fin 64) : 2048 ≤ f t := by
  have hm : marks.testBit (12 * t.val + 11) = true := by
    unfold marks encode
    rw [top_bit (fun _ => 2048) (fun _ => by decide)]
    rfl
  have hb := congrArg (fun x : ℕ => x.testBit (12 * t.val + 11)) hp
  simp only [Nat.testBit_and, hm, Bool.and_true, encode, top_bit f h] at hb
  exact Nat.ge_two_pow_of_testBit hb

end QubitSettings.Seven.Census.Positive
