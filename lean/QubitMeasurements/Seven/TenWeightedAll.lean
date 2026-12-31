import QubitMeasurements.Seven.TenWeighted
import QubitMeasurements.Seven.TenWeightPart8
import QubitMeasurements.Seven.TenWeightPart9
import QubitMeasurements.Seven.TenWeightPart10
import QubitMeasurements.Seven.TenWeightPart11

/-! The direct and mixed marked-frame estimates as one disjoint list. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Weighted

def additional : List ℕ :=
  [318129705287,
   140749299813895,
   140950139642401,
   175933671869959,
   1125960053174567,
   5348033148504647,
   36028808830141671,
   144115325531914983,
   288441499564212455,
   576531121115632663,
   1153207399375503403,
   2305851805341453847,
   2342471048668512263,
   4648841325255590147]

theorem strict_additional {k : ℕ} (hk : k ∈ additional) : Nine.Canonical (· < benchmark) k := by
  simp only [additional,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact strict440
  · exact strict1109
  · exact strict1139
  · exact strict1230
  · exact strict1607
  · exact strict1866
  · exact strict2090
  · exact strict2430
  · exact strict2551
  · exact strict2697
  · exact strict3001
  · exact strict3097
  · exact strict3207
  · exact strict3520

def allKeys : List ℕ := keysWeighted ++ additional

theorem distinct : allKeys.Nodup := by decide +kernel

theorem count : allKeys.length = 47 := by decide +kernel

theorem strict_all {k : ℕ} (hk : k ∈ allKeys) : Nine.Canonical (· < benchmark) k :=
  (List.mem_append.mp hk).elim strict strict_additional

theorem excluded_all {k : ℕ} (hk : k ∈ allKeys) : Nine.Canonical (· < R 7) k := by
  intro x hc he
  exact (strict_all hk x hc he).trans_le benchmark_le_R

end QubitSettings.Seven.Census.Deletion.Ten.Weighted
