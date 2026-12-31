import QubitMeasurements.Seven.Minor14Filter
import QubitMeasurements.Seven.Minor14Matching
import QubitMeasurements.Seven.Minor14Sign

/-!
# Signed minor certificates on the fourteen-contact direction families

A slot witness matches the two sides of the signed expansion exactly.
Ray labels are disjoint from the seven independent diagonal labels.
-/

namespace QubitSettings.Seven.Census.Fourteen.Ordinary

open Cone Minor

def primes (n : ℕ) : Labels n where
  ray i := ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] (Fin.ofNat 11 i.val)
  diag := ![37, 41, 43, 47, 53, 59, 61]

theorem primes8 : (primes 8).Good := by decide +kernel
theorem primes9 : (primes 9).Good := by decide +kernel
theorem primes10 : (primes 10).Good := by decide +kernel
theorem primes11 : (primes 11).Good := by decide +kernel

def verify {n : ℕ} (s : Test n) (D : Directions n) (order : ℕ) : Bool :=
  let t := primes n
  let p := determinant fun i j => entry t D (s.rows i) (s.cols j)
  let a := if s.negative then p.neg else p.pos
  let b := if s.negative then p.pos else p.neg
  Matching.verify a (s.leading t :: (s.rest ++ b)) order

theorem verify_balanced {n : ℕ} {s : Test n} {D : Directions n} {order : ℕ}
    (h : verify s D order = true) : s.Balanced (primes n) D :=
  Matching.verify_perm h

structure Proof where
  packet : Packet
  test : Test packet.n
  good : (primes packet.n).Good
  balance : test.Balanced (primes packet.n) packet.family.directions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- All terms are tested on the same chamber orientation. Transport
back to the supplied orbit only requires the binding of its triple. -/
theorem Proof.no_orbit (c : Proof) (h : c.packet.triple ∈ keys14)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack c.packet.key)) := by
  intro he
  obtain ⟨y, hy, hy'⟩ := (Transport.realizable_iff σ d _).mpr ⟨x, hc, he⟩
  obtain ⟨τ, b, _, hv⟩ := c.packet.transported h
  obtain ⟨_, hpos, hg⟩ := (hv y hy).2 hy'
  exact Test.exclude_balanced c.good c.balance (x := Transport.switch τ b y) hg hpos

end QubitSettings.Seven.Census.Fourteen.Ordinary
