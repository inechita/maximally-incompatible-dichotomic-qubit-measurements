import QubitMeasurements.Seven.TenA4Part0
import QubitMeasurements.Seven.TenA4Part1
import QubitMeasurements.Seven.TenA4Part2

/-! Strict exclusion of optimizer equality. Signed and homogeneous
statements follow directly from Nine.signed and Nine.signed_ratio. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Paired

def keysA4 : List ℕ :=
  [77510741591,302040547335,13194176235095,36029089078838247,72070788178511293,3458799771207114813,5764607592894567707]

theorem excluded {k : ℕ} (hk : k ∈ keysA4) : Nine.Canonical (· < R 7) k := by
  simp only [keysA4,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound262
  · exact bound435
  · exact bound905
  · exact bound2125
  · exact bound2381
  · exact bound3318
  · exact bound3673

end QubitSettings.Seven.Census.Deletion.Ten.Paired
