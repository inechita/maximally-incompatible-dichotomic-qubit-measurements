import QubitMeasurements.Seven.TenA10FastCase739
import QubitMeasurements.Seven.TenA10FastCase1798
import QubitMeasurements.Seven.TenA10FastCase2834

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def keys : List ℕ := [2886235062759, 4503677005203487, 613616222390714389]

theorem strict {k : ℕ} (hk : k ∈ keys) : Nine.Canonical (· < benchmark) k := by
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact strict739
  · exact strict1798
  · exact strict2834

theorem excluded {k : ℕ} (hk : k ∈ keys) : Nine.Canonical (· < R 7) k := by
  intro x hc he
  exact (strict hk x hc he).trans_le benchmark_le_R

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
