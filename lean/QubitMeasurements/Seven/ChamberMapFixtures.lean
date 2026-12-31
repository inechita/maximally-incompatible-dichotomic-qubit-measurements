import QubitMeasurements.Seven.ChamberMapTable

/-! Every unlisted word in every row has a checked circuit. The two tests below reject a reversed sign and a repeated index on the same absent word. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

set_option maxHeartbeats 6000000 in
theorem table_complete : ∀ a t, Valid a t := by decide +kernel

theorem corrupt_polarity :
    let n := field 0 2
    2 ∉ template 0 ∧ ¬ Blocks (chi 0) 2 (digit n 0) (digit n 3) (digit n 6)
      (digit n 9) (-polarity n) := by decide +kernel

theorem corrupt_index :
    let n := field 0 2
    ¬ Blocks (chi 0) 2 (digit n 0) (digit n 0) (digit n 6)
      (digit n 9) (polarity n) := by decide +kernel

end QubitSettings.Seven.Census.Arrangement
