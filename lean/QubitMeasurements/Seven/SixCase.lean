import QubitMeasurements.Seven.SixOrient

/-! Transport the cap, the exact contacts and the objective through
the external action, the chamber identification and the local anchor. -/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Cone Interpolation

def Case (key : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3),
    maxSignedSum x ≤ 1 → Transport.Exact x (Transport.mask σ d (unpack key)) →
      ∃ z, normSum z = normSum x ∧ Input z

theorem bind (q : Packet) (p : Place) (hq : q.triple ∈ keys13)
    (h : ∀ {y : Fin 7 → V3}, maxSignedSum y ≤ 1 →
      (∀ t ∈ retained q.chamber q.deleted, Slack.deficit y t = 0) →
        Input (Transport.switch p.σ p.d y)) : Case q.key := by
  obtain ⟨τ,b,hb⟩ := q.binding hq
  intro σ d x hc he
  let y := Transport.switch τ b (Transport.switch σ d x)
  have hc' : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related τ b _).cap, (Transport.switch_related σ d _).cap]
  have he' : Transport.Exact y (retained q.chamber q.deleted) := by
    unfold y
    rwa [Transport.exact_switch_iff, hb, Transport.exact_switch_iff]
  refine ⟨_, ?_, h hc' (fun t ht => (he' t).mpr ht)⟩
  unfold y
  rw [(Transport.switch_related p.σ p.d _).length, (Transport.switch_related τ b _).length,
    (Transport.switch_related σ d _).length]

end QubitSettings.Seven.Census.Thirteen.SixContacts
