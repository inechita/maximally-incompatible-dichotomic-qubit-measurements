import QubitMeasurements.Seven.TenSixPart0
import QubitMeasurements.Seven.TenSixPart1
import QubitMeasurements.Seven.TenSixPart2
import QubitMeasurements.Seven.TenSixPart3

/-! A strict score bound on every capped tuple with one of these twenty
twelve-contact masks. The proof permits all ties among the column norms. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Six

def keysSix : List ℕ :=
  [16106176719,
   16106176731,
   16106675459,
   16110354651,
   16273902663,
   27380445239,
   27648864311,
   116417102595,
   382570857227,
   6597076059767,
   211106232750299,
   299067163381947,
   299067163390011,
   1688858450485367,
   54043212710413287,
   72057603718463695,
   72060892573860827,
   144537409130954959,
   576498135699558943,
   578714751141155359]

theorem strict {k : ℕ} (hk : k ∈ keysSix) : Nine.Canonical (· < benchmark) k := by
  simp only [keysSix,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound92
  · exact bound93
  · exact bound94
  · exact bound96
  · exact bound103
  · exact bound160
  · exact bound171
  · exact bound316
  · exact bound459
  · exact bound842
  · exact bound1256
  · exact bound1432
  · exact bound1434
  · exact bound1685
  · exact bound2302
  · exact bound2334
  · exact bound2372
  · exact bound2467
  · exact bound2691
  · exact bound2779

theorem excluded {k : ℕ} (hk : k ∈ keysSix) : Nine.Canonical (· < R 7) k := by
  intro x hc he
  exact (strict hk x hc he).trans_le benchmark_le_R

end QubitSettings.Seven.Census.Deletion.Ten.Six
