import QubitMeasurements.Seven.Minor13Filter
import QubitMeasurements.Seven.Minor13Cases008

/-!
# Ordinary minor exclusions at thirteen contacts

The compiled interval contains the first 37 proposed tests, through
local ID 52. Local IDs are assigned before the ordinary-minor filter.
The conclusion preserves the actual tuple and its signed orientation.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

local notation "V3" => EuclideanSpace ℝ (Fin 3)

def entries : List (ℕ × Proof) :=
  part001 ++
  part002 ++
  part003 ++
  part004 ++
  part005 ++
  part006 ++
  part007 ++
  part008

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem projection :
    entries.map (fun q => (q.2.packet.triple, q.1)) = candidates.take 37 := by
  decide +kernel

def verified : Batch 37 := ⟨entries, projection, by decide⟩

theorem excluded_card : verified.excluded.toFinset.card = 37 :=
  verified.excluded_card

theorem no_indexed {g id k : ℕ} (h : ((g, id), k) ∈ verified.indexed)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    g = 13 ∧ ¬ Transport.Exact x (Transport.mask σ d (unpack k)) :=
  verified.no_indexed h σ d hc

theorem no_orbit {k : ℕ} (hk : k ∈ verified.excluded)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack k)) :=
  verified.rejected hk σ d hc

theorem survivors_card : verified.survivors.card = 5611 :=
  verified.survivors_card

theorem remaining_card : verified.remaining.card = 1390 :=
  verified.remaining_card

theorem filter_exact (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ verified.survivors ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  verified.filter_exact k σ d hc

theorem only_remaining {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 13) : k ∈ verified.remaining :=
  verified.only_remaining hk σ d hc he hn

end QubitSettings.Seven.Census.Thirteen.Ordinary
