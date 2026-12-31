import QubitMeasurements.Seven.ParallelTest
import QubitMeasurements.Seven.ParallelScreen
import QubitMeasurements.Seven.CycleResults

/-!
# The seventeen supplied masks remaining at fourteen contacts

The pair test is made on the literal oriented list. Signed transport
fixes that orientation before the geometric obstruction is applied.
-/

namespace QubitSettings.Seven.Census.Fourteen.Perpendicular

open Cone
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def records := keys14.filter fun t => Cycles.remaining.contains t.1

def literal (t : ℕ × Fin 11 × ℕ) := retain t.2.2 (template t.2.1)

theorem records_eq : records.map Prod.fst = Cycles.remaining := by decide +kernel

theorem records_count : records.length = 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem screens : records.all (fun t => Parallel.screen (literal t)) = true := by
  decide +kernel

theorem separates : ∀ t ∈ records, Parallel.Separates (literal t) :=
  fun t ht => Parallel.screen_sound (List.all_eq_true.mp screens t ht)

/-- Even on the other twelve records, every capped realization of the
literal exact mask has nonzero, pairwise independent columns. -/
theorem pairwise_independent {t : ℕ × Fin 11 × ℕ} (ht : t ∈ records)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (literal t).toFinset) :
    (∀ i, x i ≠ 0) ∧ ∀ i j, i ≠ j → LinearIndependent ℝ ![x i, x j] :=
  ⟨(separates t ht).nonzero he, fun _ _ hij => (separates t ht).independent hc he hij⟩

structure Proof where
  packet : Packet
  test : Parallel.Test
  checked : test.Valid packet.family.directions

theorem Proof.no_orbit (p : Proof) (hp : p.packet.triple ∈ records)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack p.packet.key)) := by
  intro he
  obtain ⟨y, hy, hy'⟩ := (Transport.realizable_iff σ d _).mpr ⟨x, hc, he⟩
  obtain ⟨τ, b, hb, hv⟩ := p.packet.transported (List.mem_filter.mp hp).1
  have hcap : maxSignedSum (Transport.switch τ b y) ≤ 1 := by
    rw [(Transport.switch_related τ b y).cap]
    exact hy
  have hex : Transport.Exact (Transport.switch τ b y) (literal p.packet.triple).toFinset :=
    (Transport.exact_switch_iff τ b y _).mpr (hb.symm ▸ hy')
  obtain ⟨_, hpos, hg⟩ := (hv y hy).2 hy'
  exact p.checked.exclude (separates _ hp) hcap hex hg hpos

end QubitSettings.Seven.Census.Fourteen.Perpendicular
