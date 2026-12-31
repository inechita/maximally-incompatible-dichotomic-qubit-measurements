import QubitMeasurements.Seven.TenA10Case679
import QubitMeasurements.Seven.TenA10Case3536
import QubitMeasurements.Seven.TenA10Case4164

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def keysA10 : List ℕ := [2207634424295, 4674736413213738067, 13839703217031612507]

theorem strict {k : ℕ} (hk : k ∈ keysA10) : Nine.Canonical (· < benchmark) k := by
  simp only [keysA10,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact strict679
  · exact strict3536
  · exact strict4164

theorem excluded {k : ℕ} (hk : k ∈ keysA10) : Nine.Canonical (· < R 7) k := by
  intro x hc he
  exact (strict hk x hc he).trans_le benchmark_le_R

end

end QubitSettings.Seven.Census.Deletion.Ten.A10
