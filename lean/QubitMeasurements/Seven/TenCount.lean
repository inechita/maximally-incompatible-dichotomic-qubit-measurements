import QubitMeasurements.Seven.TenIndex

/-! Count distinct positive twelve-contact keys. As in the earlier
indices we first prove a fast deletion count on all 22-bit inputs. -/

namespace QubitSettings.Seven.Census.Deletion.Ten

namespace Population

/-- One nibble for each possible six-bit word. The kernel verifies
the nibble on all 64 words, and its restriction to four bits. -/
def packed : ℕ := 45832594422234749298105850410103375650784739062395034443511311641156132086032

def nibble (m : ℕ) : ℕ := (packed >>> (4 * m)) % 16

def count (n m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if m.testBit j then 1 else 0

theorem nibble6 : ∀ i : Fin 64, count 6 i = nibble i := by decide +kernel

theorem nibble4 : ∀ i : Fin 16, count 4 i = nibble i := by decide +kernel

theorem block (n m k : ℕ) :
    (∑ j ∈ Finset.range n, if m.testBit (k + j) then 1 else 0) =
      count n ((m >>> k) % (2 ^ n)) := by
  unfold count
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Finset.mem_range.mp hi,
    decide_true, Bool.true_and]

def bits (m : ℕ) : ℕ :=
  nibble ((m >>> 0) % 64) + nibble ((m >>> 6) % 64) +
    nibble ((m >>> 12) % 64) + nibble ((m >>> 18) % 16)

theorem bits_eq (m : ℕ) : count 22 m = bits m := by
  have a (k : ℕ) := (block 6 m k).trans
    (nibble6 ⟨(m >>> k) % 64, Nat.mod_lt _ (by decide)⟩)
  have b := (block 4 m 18).trans
    (nibble4 ⟨(m >>> 18) % 16, Nat.mod_lt _ (by decide)⟩)
  have z := a 0
  simp only [zero_add] at z
  unfold count bits
  rw [show 22 = 18 + 4 by rfl, Finset.sum_range_add, b,
      show 18 = 12 + 6 by rfl, Finset.sum_range_add, a 12,
      show 12 = 6 + 6 by rfl, Finset.sum_range_add, a 6, z]

theorem omitted_eq (e : Positive.Record) : e.omitted.card = bits e.deleted := by
  rw [← bits_eq, count, ← Fin.sum_univ_eq_sum_range]
  simp [Positive.Record.omitted, Finset.sum_boole]

end Population

set_option maxRecDepth 65536 in
set_option maxHeartbeats 65000000 in
theorem ledger_length : ledger.length = 4206 := by
  simp only [ledger, List.length_map, Population.omitted_eq]
  decide +kernel

theorem key_count : keyList.toFinset.card = 4206 := by
  rw [List.toFinset_card_of_nodup distinct, keyList, List.length_map, ledger_length]

end QubitSettings.Seven.Census.Deletion.Ten
