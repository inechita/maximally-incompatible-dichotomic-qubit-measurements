import QubitMeasurements.Seven.PositiveInventory

/-!
# Supplied positive systems with at most seven omitted positions

The projection keeps the key, chamber and deletion bits. The finite
proof works directly on the previously checked list of positive records.
-/

namespace QubitSettings.Seven.Census.Cone.High

def triple (e : Positive.Record) : ℕ × Fin 11 × ℕ := (e.key, e.chamber, e.deleted)

def high : List (ℕ × Fin 11 × ℕ) :=
  [(121232169757, 1, 606309),
   (228287587879, 0, 544259),
   (249461346579, 2, 853265),
   (1395925320139, 1, 853265),
   (2259745309255, 2, 791825),
   (140950743622179, 1, 886017),
   (142948327329287, 1, 610341),
   (146237205627989, 1, 594981),
   (248846114750547, 1, 85507),
   (351861439979637, 2, 791573),
   (4786178422254883, 0, 607301),
   (38562071810257323, 0, 540905),
   (216456499332972763, 1, 607301),
   (613053263964668179, 2, 1675300),
   (615305063778353427, 6, 665857),
   (2306050834629202193, 2, 627748),
   (2314850225229006083, 1, 857601),
   (2315283562078735879, 1, 885889),
   (2342471186107990279, 2, 1611812),
   (2882338946057908759, 1, 857093),
   (4648841571209576707, 1, 2692101),
   (4899916419460047363, 2, 789769),
   (5478633404872283159, 2, 792081),
   (9999680082752307783, 2, 789765),
   (11538445592212669699, 2, 789777),
   (14627697101216171089, 1, 853137)]

theorem high_length : high.length = 26 := by decide +kernel

/-- One nibble for each possible six-bit word. The kernel verifies
the lookup on all 64 words, and its restriction to four bits. -/
private def packed : ℕ := 45832594422234749298105850410103375650784739062395034443511311641156132086032

private def lookup (m : ℕ) : ℕ := (packed >>> (4 * m)) % 16

private def count (n m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if m.testBit j then 1 else 0

private theorem lookup6 : ∀ i : Fin 64, count 6 i = lookup i := by decide +kernel

private theorem lookup4 : ∀ i : Fin 16, count 4 i = lookup i := by decide +kernel

private theorem block (n m k : ℕ) :
    (∑ j ∈ Finset.range n, if m.testBit (k + j) then 1 else 0) =
      count n ((m >>> k) % (2 ^ n)) := by
  unfold count
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Finset.mem_range.mp hi,
    decide_true, Bool.true_and]

private def bits (m : ℕ) : ℕ :=
  lookup ((m >>> 0) % 64) + lookup ((m >>> 6) % 64) +
    lookup ((m >>> 12) % 64) + lookup ((m >>> 18) % 16)

private theorem bits_eq (m : ℕ) : count 22 m = bits m := by
  have a (k : ℕ) := (block 6 m k).trans
    (lookup6 ⟨(m >>> k) % 64, Nat.mod_lt _ (by decide)⟩)
  have b := (block 4 m 18).trans
    (lookup4 ⟨(m >>> 18) % 16, Nat.mod_lt _ (by decide)⟩)
  have z := a 0
  simp only [zero_add] at z
  unfold count bits
  rw [show 22 = 18 + 4 by rfl, Finset.sum_range_add, b,
      show 18 = 12 + 6 by rfl, Finset.sum_range_add, a 12,
      show 12 = 6 + 6 by rfl, Finset.sum_range_add, a 6, z]

private theorem omitted_eq (e : Positive.Record) : e.omitted.card = bits e.deleted := by
  rw [← bits_eq, count, ← Fin.sum_univ_eq_sum_range]
  simp [Positive.Record.omitted, Finset.sum_boole]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem high_eq :
    (Positive.list5934.filter (fun e => decide (e.omitted.card ≤ 7))).map triple = high := by
  simp only [omitted_eq, Positive.list5934, Positive.list5240, Positive.list4600, Positive.list3960,
    Positive.list3320, Positive.list1000, Positive.list120, List.filter_append, List.map_append]
  decide +kernel

end QubitSettings.Seven.Census.Cone.High
