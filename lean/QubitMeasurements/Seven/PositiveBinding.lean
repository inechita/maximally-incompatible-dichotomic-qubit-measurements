import QubitMeasurements.Seven.Binding

/-!
# Signed transport for the positive records of Appendix I

Xor applies the sign switches to one word. After permuting coordinates
the six remaining signs are measured relative to the new first sign.
The check compares the complete transformed mask with the supplied key.
-/

namespace QubitSettings.Seven.Census.Positive

open Slack (word)
open Transport (mask perm encode)

local notation "W" => Fin 64

private def relabel (anchor : W) (back : ℕ) (t : W) : W :=
  let bits := t.val ^^^ anchor.val
  let bit (i : Fin 7) := bits.testBit (6 - (coord back i).val)
  let b (i : Fin 7) : ℕ := if bit i = bit 0 then 0 else 1
  Fin.ofNat 64 (32 * b 1 + 16 * b 2 + 8 * b 3 + 4 * b 4 + 2 * b 5 + b 6)

private theorem digit (t u : W) (i j : Fin 7) :
    (if word t i * word u i = word t j * word u j then (0 : ℕ) else 1) =
    (if (t.val ^^^ u.val).testBit (6 - i.val) = (t.val ^^^ u.val).testBit (6 - j.val)
      then 0 else 1) := by
  have h : ∀ a b c d : Bool,
      (if ((if a then -1 else 1) : ℤˣ) * (if b then -1 else 1) =
          (if c then -1 else 1) * (if d then -1 else 1) then (0 : ℕ) else 1) =
        (if (a ^^ b) = (c ^^ d) then 0 else 1) := by decide +kernel
  simp only [word, Nat.testBit_xor]
  exact h _ _ _ _

private theorem relabel_eq (anchor : W) (back : ℕ) (t : W) :
    relabel anchor back t = encode fun j => word t (coord back j) * word anchor (coord back j) := by
  simp only [relabel, encode, digit]

/-- The supplied backward and forward coordinate codes must be mutual
inverses. Deletion bits index the chamber, key bits index all sign words. -/
def bind (key : ℕ) (a : Fin 11) (m : ℕ) (anchor : W) (back forward : ℕ) : Bool :=
  decide (∀ i, coord back (coord forward i) = i) &&
  decide (∀ i, coord forward (coord back i) = i) &&
  (pack ((retain m (template a)).map (relabel anchor back)) == key)

theorem bind_sound {key : ℕ} {a : Fin 11} {m : ℕ} {anchor : W} {back forward : ℕ}
    (h : bind key a m anchor back forward = true) :
    ∃ σ d, mask σ d (retain m (template a)).toFinset = unpack key := by
  simp only [bind, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hl, hr⟩, hk⟩ := h
  let σ : Equiv.Perm (Fin 7) := ⟨coord forward, coord back, hl, hr⟩
  refine ⟨σ, word anchor, ?_⟩
  have he : relabel anchor back = perm σ (word anchor) :=
    funext (relabel_eq anchor back)
  rw [← hk, unpack_pack, he]
  ext t
  simp only [mask, Finset.mem_map, List.mem_toFinset, List.mem_map, Equiv.coe_toEmbedding]

end QubitSettings.Seven.Census.Positive
