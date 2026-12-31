import QubitMeasurements.Seven.ThirteenPacked

/-!
# Reusable support certificates for primitive directions

A bit is set precisely where the corresponding slack is positive.
Thus a single checked integer per ray replaces the quadratic table of
separating words and detects forbidden positive samples on a chamber.
-/

namespace QubitSettings.Seven.Census.Thirteen

open Cone Interpolation

def mask (b : ℕ) := b % 2 ^ 64

def Supports (p b : ℕ) : Prop :=
  ∀ t : Word, b.testBit t.val = decide (0 < digit p t)

instance (p b : ℕ) : Decidable (Supports p b) := by
  unfold Supports
  infer_instance

structure Seed where
  slack : ℕ
  code : ℕ
  bits : ℕ
  fits : Fits slack code
  exactBits : Supports slack bits

def Seed.support (s : Seed) := mask s.bits

theorem Seed.test (s : Seed) (t : Word) :
    s.support.testBit t.val = decide (0 < digit s.slack t) := by
  simp only [support, mask, Nat.testBit_mod_two_pow, t.isLt, decide_true,
    Bool.true_and, s.exactBits t]

theorem Seed.high (s : Seed) {i : ℕ} (hi : ¬ i < 64) :
    s.support.testBit i = false := by
  simp only [support, mask, Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]

/-- A failed support inclusion produces a genuine separating word. -/
theorem Seed.witness {s : Seed} {b : ℕ} (h : s.support &&& b ≠ s.support) :
    ∃ t : Word, 0 < point s.slack t ∧ b.testBit t.val = false := by
  by_contra! hn
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 64
  · let t : Word := ⟨i, hi⟩
    change (s.support.testBit t.val && b.testBit t.val) = s.support.testBit t.val
    rw [s.test]
    by_cases hp : 0 < digit s.slack t
    · have hb : b.testBit t.val = true := by
        have hpos : 0 < point s.slack t := Nat.cast_pos.mpr hp
        simpa using hn t hpos
      simp [hp, hb]
    · simp [hp]
  · rw [s.high hi, Bool.false_and]

def marks (a : Fin 11) (m : ℕ) : List (Fin 22) → ℕ
  | [] => 0
  | k :: ks =>
    (if m.testBit k.val then 0 else 2 ^ (tope a k).val) ||| marks a m ks

theorem marks_bit {a : Fin 11} {m : ℕ} {k : Fin 22} (hz : m.testBit k.val = false)
    (ks : List (Fin 22)) (hk : k ∈ ks) :
    (marks a m ks).testBit (tope a k).val = true := by
  induction ks with
  | nil => simp at hk
  | cons j js ih =>
    rw [marks, Nat.testBit_or]
    rcases List.mem_cons.mp hk with rfl | h
    · simp [hz, Nat.testBit_two_pow_self]
    · simp [ih h]

theorem Seed.vanishes {s : Seed} {a : Fin 11} {m : ℕ}
    (h : s.support &&& marks a m (List.finRange 22) = 0)
    {k : Fin 22} (hz : m.testBit k.val = false) : digit s.slack (tope a k) = 0 := by
  have ht := congrArg (fun z : ℕ => z.testBit (tope a k).val) h
  simp [marks_bit hz _ (List.mem_finRange k), s.test] at ht
  exact ht

end QubitSettings.Seven.Census.Thirteen
