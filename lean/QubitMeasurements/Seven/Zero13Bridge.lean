import QubitMeasurements.Seven.CycleWalk
import QubitMeasurements.Seven.Minor13Proof

/-!
# Zero products and strict incident products at thirteen contacts

For each signed orientation fix a single move to the chamber before
quantifying over tuples. The nonnegative expansion suffices for a
vanishing product, even on a boundary with additional contacts.
Only the complete mask supplies the positive expansion used for the
two incident products. Their probes may coincide.
-/

namespace QubitSettings.Seven.Census.Thirteen

open Cone Interpolation
open QubitSettings.Seven.Census.Cycle
local notation "V3" => EuclideanSpace ℝ (Fin 3)

theorem Packet.signed_expansions (p : Packet) (hp : p.triple ∈ keys13)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) :
    ∃ τ b, Transport.mask τ b (retained p.chamber p.deleted) = unpack p.key ∧
      ∀ x : Fin 7 → V3, maxSignedSum x ≤ 1 →
        let y := Transport.switch τ b (Transport.switch σ d x)
        ((∀ t ∈ Transport.mask σ d (unpack p.key), Slack.deficit x t = 0) →
          ∃ c, (∀ i, 0 ≤ c i) ∧ p.Expansion y c) ∧
        (Transport.Exact x (Transport.mask σ d (unpack p.key)) →
          ∃ c, (∀ i, 0 < c i) ∧ p.Expansion y c) := by
  obtain ⟨τ, b, hb, hv⟩ := p.transported hp
  refine ⟨τ, b, hb, fun x hc => ?_⟩
  have hcap : maxSignedSum (Transport.switch σ d x) ≤ 1 := by
    rw [(Transport.switch_related σ d x).cap]
    exact hc
  obtain ⟨hw, hs⟩ := hv (Transport.switch σ d x) hcap
  refine ⟨fun h => hw ?_, fun h => hs ((Transport.exact_switch_iff σ d x _).mpr h)⟩
  intro t ht
  rw [Transport.deficit_eq (O := LinearIsometryEquiv.refl ℝ V3) (σ := σ) (d := d)
    (x := Transport.switch σ d x) (y := x) (fun _ => rfl) t]
  exact h _ ((Transport.mem_mask σ d _ _).mpr ht)

namespace Zeros

structure Test (n : ℕ) where
  a : Node
  b : Node
  u : Node
  w : Node
  order : ℕ
  left : Edge n
  right : Edge n

variable {n : ℕ}

def Test.Valid (s : Test n) (D : Minor.Directions n) : Prop :=
  verifyZero (Ordinary.primes n) D s.a s.b s.order = true ∧
  Cycle.verify (Ordinary.primes n) D s.a s.u s.left = true ∧
  Cycle.verify (Ordinary.primes n) D s.b s.w s.right = true

instance (s : Test n) (D : Minor.Directions n) : Decidable (s.Valid D) := by
  unfold Test.Valid
  infer_instance

structure Proof where
  packet : Packet
  test : Test packet.n
  good : (Ordinary.primes packet.n).Good
  checked : test.Valid packet.family.directions

/-- Both implications use the very same tuple in literal chamber coordinates. -/
theorem Proof.boundary (p : Proof) (hp : p.packet.triple ∈ keys13)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) :
    ∃ τ b, Transport.mask τ b (retained p.packet.chamber p.packet.deleted) = unpack p.packet.key ∧
      ∀ x : Fin 7 → V3, maxSignedSum x ≤ 1 →
        let y := Transport.switch τ b (Transport.switch σ d x)
        ((∀ t ∈ Transport.mask σ d (unpack p.packet.key), Slack.deficit x t = 0) →
          value y p.test.a * value y p.test.b = 0) ∧
        (Transport.Exact x (Transport.mask σ d (unpack p.packet.key)) →
          value y p.test.a * value y p.test.u ≠ 0 ∧
          value y p.test.b * value y p.test.w ≠ 0) := by
  obtain ⟨τ, b, hb, hv⟩ := p.packet.signed_expansions hp σ d
  refine ⟨τ, b, hb, fun x hc => ?_⟩
  obtain ⟨hw, hs⟩ := hv x hc
  constructor
  · intro h
    obtain ⟨c, hn, hg⟩ := hw h
    exact edge_zero p.good hg hn p.checked.1
  · intro h
    obtain ⟨c, hn, hg⟩ := hs h
    exact ⟨edge_ne p.good hg hn p.checked.2.1, edge_ne p.good hg hn p.checked.2.2⟩

theorem Proof.no_orbit (p : Proof) (hp : p.packet.triple ∈ keys13)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack p.packet.key)) := by
  intro he
  obtain ⟨τ, b, _, hv⟩ := p.boundary hp σ d
  obtain ⟨hw, hs⟩ := hv x hc
  obtain ⟨hl, hr⟩ := hs he
  exact no_zero (value (Transport.switch τ b (Transport.switch σ d x)))
    (hw fun t ht => (he t).mpr ht) hl hr

end Zeros
end QubitSettings.Seven.Census.Thirteen
