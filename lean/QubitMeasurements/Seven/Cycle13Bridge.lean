import QubitMeasurements.Seven.CycleWalk
import QubitMeasurements.Seven.Minor13Proof

/-!
# Signed cycles on the verified thirteen-contact families

The closed-walk sign contradiction is independent of the contact count.
Use the thirteen-contact labels and the positive expansion in the
packet's literal chamber orientation. A closed cone alone supplies only
weak coefficients, so the exact-mask branch is essential.
-/

namespace QubitSettings.Seven.Census.Thirteen.Cycles

open Cone
open QubitSettings.Seven.Census.Cycle
local notation "V3" => EuclideanSpace ℝ (Fin 3)

structure Proof where
  packet : Packet
  walk : Walk packet.n
  good : (Ordinary.primes packet.n).Good
  checked : walk.check (Ordinary.primes packet.n) packet.family.directions = true

theorem Proof.no_orbit (p : Proof) (hp : p.packet.triple ∈ keys13)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack p.packet.key)) := by
  intro he
  obtain ⟨y, hy, hy'⟩ := (Transport.realizable_iff σ d _).mpr ⟨x, hc, he⟩
  obtain ⟨τ, b, _, hv⟩ := p.packet.transported hp
  obtain ⟨_, hpos, hg⟩ := (hv y hy).2 hy'
  exact Walk.exclude p.good p.checked (x := Transport.switch τ b y) hg hpos

end QubitSettings.Seven.Census.Thirteen.Cycles
