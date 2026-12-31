import QubitMeasurements.Seven.Minor13Filter

/-!
# Appending a consecutive interval of verified ordinary minors

A batch stores its exact projection to ordered triples and the original
thirteen-contact IDs. An extension checks only the next interval.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary.Batch

variable {n m : ℕ} (b : Batch n)

def extend (extra : List (ℕ × Proof))
    (h : extra.map (fun q => (q.2.packet.triple, q.1)) = (candidates.drop n).take m)
    (hmax : n + m ≤ 1181) : Batch (n + m) where
  entries := b.entries ++ extra
  projection := by rw [List.map_append, b.projection, h, List.take_add]
  bound := hmax

theorem nodup : b.excluded.Nodup := by
  rw [b.keys]
  exact Thirteen.distinct.sublist ((sublist n).map Prod.fst)

theorem extend_keys (extra : List (ℕ × Proof))
    (h : extra.map (fun q => (q.2.packet.triple, q.1)) = (candidates.drop n).take m)
    (hmax : n + m ≤ 1181) :
    (b.extend extra h hmax).excluded =
      b.excluded ++ extra.map (fun q => q.2.packet.key) := by
  simp only [excluded, extend, List.map_append]

theorem extend_fresh (extra : List (ℕ × Proof))
    (h : extra.map (fun q => (q.2.packet.triple, q.1)) = (candidates.drop n).take m)
    (hmax : n + m ≤ 1181) :
    let newKeys := extra.map fun q => q.2.packet.key
    List.Disjoint b.excluded newKeys ∧ newKeys.toFinset.card = m := by
  have hd := (b.extend extra h hmax).nodup
  rw [extend_keys, List.nodup_append] at hd
  refine ⟨fun ⦃a⦄ ha hb => hd.2.2 a ha a hb rfl, ?_⟩
  have hl := congrArg List.length h
  rw [List.length_map, List.length_take, List.length_drop, candidate_count,
    min_eq_left (by omega)] at hl
  rw [List.toFinset_card_of_nodup hd.2.1, List.length_map, hl]

end QubitSettings.Seven.Census.Thirteen.Ordinary.Batch
