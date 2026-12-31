import QubitMeasurements.Seven.PositiveCriteria
import QubitMeasurements.Seven.Positive5934

/-!
# Appendix I: the strict linear test on the supplied inventory

The partition concerns explicit integer keys. Signed orbit separation,
coverage of geometric maximizers, and rank-three realization of a positive
record are separate mathematical questions.
-/

namespace QubitSettings.Seven.Census.Positive

def accepted : Finset ℕ := (list5934.map Record.key).toFinset

def inventory : Finset ℕ := accepted ∪ keys.toFinset

theorem checked_record {e : Record} (he : e ∈ list5934) : e.check = true :=
  List.all_eq_true.mp valid5934.1 e he

theorem accepted_card : accepted.card = 5934 := by
  have hn : (list5934.map Record.key).Nodup :=
    (List.isChain_iff_pairwise.mp valid5934.2.2.1).imp (fun {_ _} h => ne_of_lt h)
  rw [accepted, List.toFinset_card_of_nodup hn, List.length_map, valid5934.2.1]

theorem accepted_key {k : ℕ} (hk : k ∈ accepted) :
    ∃ G, Strict (form 0 G) (unpack k) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  exact Record.quadratic (checked_record he)

theorem disjoint : Disjoint accepted keys.toFinset := by
  refine Finset.disjoint_left.mpr fun k hp hn => ?_
  obtain ⟨G, hg⟩ := accepted_key hp
  exact rejected_key (List.mem_toFinset.mp hn) 0 G hg

theorem inventory_card : inventory.card = 6170 := by
  rw [inventory, Finset.card_union_of_disjoint disjoint, accepted_card, keys_card]

/-- Exact dichotomy for the quadratic sign test over the supplied inventory. -/
theorem classified {k : ℕ} (hk : k ∈ inventory) :
    (∃ c G, Strict (form c G) (unpack k)) ↔ k ∈ accepted := by
  constructor
  · rintro ⟨c, G, hs⟩
    exact (Finset.mem_union.mp hk).resolve_right fun hn =>
      rejected_key (List.mem_toFinset.mp hn) c G hs
  · intro hp
    exact ⟨0, accepted_key hp⟩

theorem strict_slack_5934 :
    accepted.card = 5934 ∧ ∀ e ∈ list5934,
      Slack.Positive e.matrix e.witness ∧ Slack.Feasible e.matrix ∧
      ∃ G, Strict (form 0 G) (unpack e.key) := by
  refine ⟨accepted_card, fun e he => ?_⟩
  have h := checked_record he
  exact ⟨Record.positive h, Record.feasible h, Record.quadratic h⟩

/-- The filtering statement preserves the given tuple. It supplies no
premise that an arbitrary optimizer occurs in the inventory. -/
theorem filter_exact {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1) :
    (∃ k ∈ inventory, ∃ σ d, Transport.Exact x (Transport.mask σ d (unpack k))) ↔
      ∃ k ∈ accepted, ∃ σ d, Transport.Exact x (Transport.mask σ d (unpack k)) := by
  constructor
  · rintro ⟨k, hk, σ, d, he⟩
    exact ⟨k, (Finset.mem_union.mp hk).resolve_right fun hn =>
      no_rejected_orbit (List.mem_toFinset.mp hn) σ d hc he, σ, d, he⟩
  · rintro ⟨k, hk, hs⟩
    exact ⟨k, Finset.mem_union_left _ hk, hs⟩

end QubitSettings.Seven.Census.Positive
