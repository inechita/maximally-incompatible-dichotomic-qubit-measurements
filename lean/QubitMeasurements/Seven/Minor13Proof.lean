import QubitMeasurements.Seven.ThirteenMilestone
import QubitMeasurements.Seven.Minor14Sign
import QubitMeasurements.Seven.Minor14Matching
import Mathlib.Data.List.Perm.Subperm

/-!
# Partial matching for strict Gram minors at thirteen contacts

Only the smaller side and one pure ray term need partners. The larger
side is scanned exactly once against a table. Distinct slots keep track
of multiplicities. The unused slots supply a nonnegative remainder,
which is constructed in the proof and never serialized.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

def primes (n : ℕ) : Labels n where
  ray i := ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53] (Fin.ofNat 16 i.val)
  diag := ![59, 61, 67, 71, 73, 79, 83]

theorem primes9 : (primes 9).Good := by decide +kernel
theorem primes10 : (primes 10).Good := by decide +kernel
theorem primes11 : (primes 11).Good := by decide +kernel
theorem primes12 : (primes 12).Good := by decide +kernel
theorem primes13 : (primes 13).Good := by decide +kernel
theorem primes14 : (primes 14).Good := by decide +kernel
theorem primes15 : (primes 15).Good := by decide +kernel
theorem primes16 : (primes 16).Good := by decide +kernel

/-- The first scan accounts for all terms. The second spends a subset
of their slots. An address is thirteen bits. A value comparison uses
the full natural number even if the proposed table overflows. -/
def partialMatch (a b : List ℕ) (used order : ℕ) : Bool :=
  let table := Matching.slot (Matching.pack a)
  let mask := (1 <<< a.length) - 1
  (used &&& mask == used) &&
    Matching.scan table id Nat.succ a mask 0 &&
    Matching.scan table (· % 8192) (· >>> 13) b used order

theorem partial_sound {a b : List ℕ} {used order : ℕ}
    (h : partialMatch a b used order = true) : ∃ r, a.Perm (b ++ r) := by
  let mask := (1 <<< a.length) - 1
  let table := Matching.slot (Matching.pack a)
  unfold partialMatch at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hm, ha⟩, hb⟩ := h
  have sub : used.bitIndices ⊆ mask.bitIndices := by
    intro i hi
    have hh : (used &&& mask).testBit i = true := by
      rw [show used &&& mask = used from hm]
      exact Nat.mem_bitIndices.mp hi
    rw [Nat.testBit_and, Bool.and_eq_true] at hh
    exact Nat.mem_bitIndices.mpr hh.2
  obtain ⟨s, hs, hl⟩ := List.subperm_of_subset Nat.bitIndices_nodup sub
  obtain ⟨r, hr⟩ := hl.exists_perm_append
  refine ⟨r.map table, ?_⟩
  have ht := (Matching.scan_perm ha).trans (hr.map table)
  rw [List.map_append] at ht
  exact ht.trans ((((hs.map table).trans (Matching.scan_perm hb).symm)).append_right _)

variable {n : ℕ}

def verify (s : Test n) (D : Directions n) (used order : ℕ) : Bool :=
  let t := primes n
  let p := determinant fun i j => entry t D (s.rows i) (s.cols j)
  let a := if s.negative then p.neg else p.pos
  let b := if s.negative then p.pos else p.neg
  partialMatch a (s.leading t :: b) used order

theorem verify_balanced {s : Test n} {D : Directions n} {used order : ℕ}
    (h : verify s D used order = true) :
    ∃ q : Test n, q.Balanced (primes n) D := by
  obtain ⟨r, hr⟩ := partial_sound h
  refine ⟨{s with rest := r}, hr.trans ?_⟩
  exact List.Perm.cons _ (List.perm_append_comm)

structure Proof where
  packet : Packet
  good : (primes packet.n).Good
  balance : ∃ q : Test packet.n, q.Balanced (primes packet.n) packet.family.directions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- An exact mask forces a positive coefficient on every ray. The
chosen minor would have strict sign, whereas its Gram block has rank
at most three. No hypothesis of positive diagonal entries is needed. -/
theorem Proof.no_orbit (c : Proof) (h : c.packet.triple ∈ keys13)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack c.packet.key)) := by
  intro he
  obtain ⟨y, hy, hy'⟩ := (Transport.realizable_iff σ d _).mpr ⟨x, hc, he⟩
  obtain ⟨τ, b, _, hv⟩ := c.packet.transported h
  obtain ⟨_, hpos, hg⟩ := (hv y hy).2 hy'
  obtain ⟨_, hb⟩ := c.balance
  exact Test.exclude_balanced c.good hb (x := Transport.switch τ b y) hg hpos

end QubitSettings.Seven.Census.Thirteen.Ordinary
