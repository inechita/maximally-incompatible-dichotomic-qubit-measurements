import QubitMeasurements.Seven.Templates
import QubitMeasurements.Seven.Transport

/-!
# Binding a chamber computation to its orbit key

Bit j of a key represents normalized word j. The deleted bits instead
refer to positions in a chamber table. The two bitsets have different
semantics. A proof of the signed transport relates the resulting sets.
-/

namespace QubitSettings.Seven.Census

open Slack (word)
open Transport (mask perm encode)

local notation "W" => Fin 64

def unpack (k : ℕ) : Finset W := Finset.univ.filter fun t => k.testBit t.val

def pack : List W → ℕ
  | [] => 0
  | t :: l => (2 ^ t.val) ||| pack l

theorem mem_pack (l : List W) (t : W) :
    (pack l).testBit t.val = true ↔ t ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons s l ih =>
    simp only [pack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    rw [Fin.val_inj, eq_comm (a := s)]

theorem unpack_pack (l : List W) : unpack (pack l) = l.toFinset := by
  ext t
  simp [unpack, mem_pack]

/-- Keep the entries at zero bits of the deletion mask, starting at bit zero. -/
def retain (m : ℕ) (l : List W) : List W :=
  l.zipIdx.filterMap fun p => if m.testBit p.2 then none else some p.1

/-- The seven base-eight digits store a proposed map of coordinate indices.
The two maps must pass both inverse checks. -/
def coord (n : ℕ) (i : Fin 7) : Fin 7 :=
  Fin.ofNat 7 ((n >>> (3 * i.val)) % 8)

structure Entry where
  key : ℕ
  chamber : Fin 11
  deleted : ℕ
  anchor : W
  back : ℕ
  forward : ℕ
  trade : Trade

namespace Entry

def words (e : Entry) : List W := retain e.deleted (template e.chamber)

def literal (e : Entry) : Finset W := e.words.toFinset

def relabel (e : Entry) (t : W) : W :=
  encode fun j => word t (coord e.back j) * word e.anchor (coord e.back j)

def Inverse (e : Entry) : Prop :=
  (∀ i, coord e.back (coord e.forward i) = i) ∧
    (∀ i, coord e.forward (coord e.back i) = i)

instance (e : Entry) : Decidable e.Inverse := by unfold Inverse; infer_instance

def labels (e : Entry) (h : e.Inverse) : Equiv.Perm (Fin 7) where
  toFun := coord e.forward
  invFun := coord e.back
  left_inv := h.1
  right_inv := h.2

/-- The test binds the balance to the complete literal list, and that
list to the full key, by an explicit signed permutation. -/
def check (e : Entry) : Bool :=
  decide e.Inverse && e.trade.fits e.words && (pack (e.words.map e.relabel) == e.key)

theorem sound {e : Entry} (h : e.check = true) :
    Excluded e.literal ∧ ∃ σ d, mask σ d e.literal = unpack e.key := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hi, ht⟩, hk⟩ := h
  let σ := e.labels hi
  refine ⟨Trade.sound ht, σ, word e.anchor, ?_⟩
  rw [← hk, unpack_pack]
  have he : e.relabel = perm σ (word e.anchor) := rfl
  rw [he]
  ext t
  simp only [literal, mask, Finset.mem_map, List.mem_toFinset, List.mem_map,
    Equiv.coe_toEmbedding]

end Entry

end QubitSettings.Seven.Census
