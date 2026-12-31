import QubitMeasurements.Seven.TenCapData0
import QubitMeasurements.Seven.TenCapData1

/-! Four two-price exclusions, each strict at the upstream optimum. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Capped

def keysCapped : List ℕ := [13958963303,15040791783,571754637511751,2305843722731913991]

theorem excluded {k : ℕ} (hk : k ∈ keysCapped) : Nine.Canonical (· < R 7) k := by
  simp only [keysCapped,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact bound63
  · exact bound75
  · exact bound1536
  · exact bound3077

end QubitSettings.Seven.Census.Deletion.Ten.Capped
