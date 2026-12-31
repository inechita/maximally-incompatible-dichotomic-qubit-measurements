import QubitMeasurements.Seven.ThirteenCheck
import QubitMeasurements.Seven.ThirteenGram
import QubitMeasurements.Seven.ThirteenIndex

/-!
# Signed transport of the thirteen-contact Gram expansions

A single signed change of coordinates is fixed before quantifying over
tuples. Extra contacts are allowed for the closed cone. A strict sign
test can be applied only when the complete mask is known.
-/

namespace QubitSettings.Seven.Census.Thirteen

open Cone Interpolation
local notation "V3" => EuclideanSpace ℝ (Fin 3)

namespace Packet

variable (p : Packet)

theorem binding (hp : p.triple ∈ keys13) :
    ∃ σ d, Transport.mask σ d (retained p.chamber p.deleted) = unpack p.key := by
  rw [← index_eq] at hp
  obtain ⟨e, he, h⟩ := List.mem_map.mp hp
  obtain ⟨σ, d, hb, _⟩ := record_coverage (List.mem_filter.mp he).1
  simp only [High.triple, triple, Prod.mk.injEq] at h
  rw [h.1, h.2.1, h.2.2] at hb
  exact ⟨σ, d, hb⟩

def Expansion (x : Fin 7 → V3) (c : Fin p.n → ℝ) : Prop :=
  Minor.Represents p.family.directions (fun i j => inner ℝ (x i) (x j)) c
    (fun i => ‖x i‖ ^ 2)

def Transported : Prop :=
  ∃ σ d, Transport.mask σ d (retained p.chamber p.deleted) = unpack p.key ∧
    ∀ y : Fin 7 → V3, maxSignedSum y ≤ 1 →
      ((∀ t ∈ unpack p.key, Slack.deficit y t = 0) →
        ∃ c, (∀ i, 0 ≤ c i) ∧ p.Expansion (Transport.switch σ d y) c) ∧
      (Transport.Exact y (unpack p.key) →
        ∃ c, (∀ i, 0 < c i) ∧ p.Expansion (Transport.switch σ d y) c)

theorem transported (hp : p.triple ∈ keys13) : p.Transported := by
  obtain ⟨σ, d, hb⟩ := p.binding hp
  refine ⟨σ, d, hb, fun y hy => ?_⟩
  have hc : maxSignedSum (Transport.switch σ d y) ≤ 1 := by
    rw [(Transport.switch_related σ d y).cap]
    exact hy
  constructor
  · intro hz
    apply p.family.closed hc
    intro t ht
    rw [Transport.deficit_eq (O := LinearIsometryEquiv.refl ℝ V3) (σ := σ) (d := d)
      (x := Transport.switch σ d y) (y := y) (fun _ => rfl) t]
    apply hz
    rw [← hb, Transport.mem_mask]
    exact ht
  · intro he
    apply p.family.represents hc
    rw [Transport.exact_switch_iff, hb]
    exact he

/-- A future signed-minor calculation on the literal direction array
can be used directly under any signed relabeling of the supplied key. -/
theorem minor_exclusion (hp : p.triple ∈ keys13)
    {s : Minor.Test p.n} {t : Minor.Labels p.n} (ht : t.Good)
    (hs : s.check t p.family.directions = true)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack p.key)) := by
  intro he
  obtain ⟨y, hy, hy'⟩ := (Transport.realizable_iff σ d _).mpr ⟨x, hc, he⟩
  obtain ⟨τ, b, _, hv⟩ := p.transported hp
  obtain ⟨_, hpos, hg⟩ := (hv y hy).2 hy'
  exact Minor.Test.exclude ht hs (x := Transport.switch τ b y) hg hpos

end Packet

end QubitSettings.Seven.Census.Thirteen
