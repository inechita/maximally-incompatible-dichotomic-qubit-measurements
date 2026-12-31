import QubitMeasurements.Seven.CycleWalk
import QubitMeasurements.Seven.Minor14Results

/-!
# Signed cycles on the verified fourteen-contact families

Use the orientation and positive expansion for the exact mask. A tie
outside the mask does not give the strict edge hypotheses.
-/

namespace QubitSettings.Seven.Census.Fourteen.Cycles

open Cone
open QubitSettings.Seven.Census.Cycle
local notation "V3" => EuclideanSpace ℝ (Fin 3)

structure Proof where
  packet : Packet
  walk : Walk packet.n
  good : (Ordinary.primes packet.n).Good
  checked : walk.check (Ordinary.primes packet.n) packet.family.directions = true

theorem Proof.no_orbit (p : Proof) (hp : p.packet.triple ∈ keys14)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack p.packet.key)) := by
  intro he
  obtain ⟨y, hy, hy'⟩ := (Transport.realizable_iff σ d _).mpr ⟨x, hc, he⟩
  obtain ⟨τ, b, _, hv⟩ := p.packet.transported hp
  obtain ⟨_, hpos, hg⟩ := (hv y hy).2 hy'
  exact Walk.exclude p.good p.checked (x := Transport.switch τ b y) hg hpos

/-- Address assignment happens before any minor or cycle is removed. -/
def address (id : ℕ) (p : Proof) : (ℕ × ℕ) × ℕ × Fin 11 × ℕ :=
  ((14, id), p.packet.triple)

end QubitSettings.Seven.Census.Fourteen.Cycles
