import QubitMeasurements.Seven.ParallelProbe
import QubitMeasurements.Seven.ParallelScreen
import QubitMeasurements.Seven.ThirteenMilestone

/-!
# Parallelism in the thirteen-contact direction families

Use the screened contact list in the chamber's literal orientation.
Transport fixes a signed coordinate change before applying the Gram test.
-/

namespace QubitSettings.Seven.Census.Thirteen.Perpendicular

open Cone
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def literal (t : ℕ × Fin 11 × ℕ) := retain t.2.2 (template t.2.1)

structure Proof where
  packet : Packet
  test : Parallel.Test
  checked : test.WithProbe packet.family.directions
  screened : Parallel.screen (literal packet.triple) = true

theorem Proof.pairwise_independent (p : Proof)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (literal p.packet.triple).toFinset) :
    (∀ i, x i ≠ 0) ∧ ∀ i j, i ≠ j → LinearIndependent ℝ ![x i, x j] :=
  ⟨(Parallel.screen_sound p.screened).nonzero he,
    fun _ _ hij => (Parallel.screen_sound p.screened).independent hc he hij⟩

theorem Proof.no_orbit (p : Proof) (hp : p.packet.triple ∈ keys13)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack p.packet.key)) := by
  intro he
  obtain ⟨y, hy, hy'⟩ := (Transport.realizable_iff σ d _).mpr ⟨x, hc, he⟩
  obtain ⟨τ, b, hb, hv⟩ := p.packet.transported hp
  have hcap : maxSignedSum (Transport.switch τ b y) ≤ 1 := by
    rw [(Transport.switch_related τ b y).cap]
    exact hy
  have hex : Transport.Exact (Transport.switch τ b y) (literal p.packet.triple).toFinset :=
    (Transport.exact_switch_iff τ b y _).mpr (hb.symm ▸ hy')
  obtain ⟨_, hpos, hg⟩ := (hv y hy).2 hy'
  exact p.checked.exclude (Parallel.screen_sound p.screened) hcap hex hg hpos

end QubitSettings.Seven.Census.Thirteen.Perpendicular
