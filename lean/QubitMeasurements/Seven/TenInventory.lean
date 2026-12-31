import QubitMeasurements.Seven.TenCount

/-! Exact size of the height-twelve portion of the supplied inventory.
This count concerns distinct keys. Coverage uses the traversal separately. -/

namespace QubitSettings.Seven.Census.Deletion.Ten

def negativeList : List ℕ := keys.filter fun k => decide ((unpack k).card = 12)

def inventory12 : Finset ℕ := Positive.inventory.filter fun k => (unpack k).card = 12

theorem negative_iff {k : ℕ} :
    k ∈ negativeList ↔ k ∈ keys ∧ (unpack k).card = 12 := by
  simp only [negativeList,List.mem_filter,decide_eq_true_eq]

theorem negative_distinct : negativeList.Nodup :=
  keys_nodup.sublist List.filter_sublist

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
theorem negative_length : negativeList.length = 195 := by decide +kernel

theorem negative_count : negativeList.toFinset.card = 195 := by
  rw [List.toFinset_card_of_nodup negative_distinct,negative_length]

theorem separate : Disjoint keyList.toFinset negativeList.toFinset := by
  refine Finset.disjoint_left.mpr fun k hp hn => ?_
  have ha := (key_iff.mp (List.mem_toFinset.mp hp)).1
  have hb := (negative_iff.mp (List.mem_toFinset.mp hn)).1
  exact Finset.disjoint_left.mp Positive.disjoint ha (List.mem_toFinset.mpr hb)

theorem partition : inventory12 = keyList.toFinset ∪ negativeList.toFinset := by
  ext k
  simp only [inventory12,Positive.inventory,Finset.mem_filter,Finset.mem_union,
    List.mem_toFinset,key_iff,negative_iff]
  constructor
  · rintro ⟨ha|hb,hc⟩
    · exact .inl ⟨ha,hc⟩
    · exact .inr ⟨hb,hc⟩
  · rintro (⟨ha,hc⟩|⟨hb,hc⟩)
    · exact ⟨.inl ha,hc⟩
    · exact ⟨.inr hb,hc⟩

theorem inventory_count : inventory12.card = 4401 := by
  rw [partition,Finset.card_union_of_disjoint separate,key_count,negative_count]

end QubitSettings.Seven.Census.Deletion.Ten
