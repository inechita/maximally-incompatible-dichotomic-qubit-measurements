import QubitMeasurements.Seven.ChamberMapSearch

/-! A complete prefix, with failures for a switched bit and a missing sibling. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

set_option maxHeartbeats 16000000 in
/-- Prefix 7 of length 5, with 11 signed placements. -/
theorem branch_5_7 : Region 5 7 := by
  intro x S hx hn hs hk
  exact sound (f := 15) (w := 0xad1d68c000d568ec4762300035623b1998009cb894e519ac300035ab300035aa300035aa3d518001a000b5a3500035a35d1a8001a000b5a23d19e8d4000d0005a00134fe90d6331a3856b0c000d6acc000d6a8c000d6a8f54600068002d68d4000d3b95487a1a168dac300035ab300035aa300035aa3d518001a000b45b9d444c29d1a6b0c000d6acc000d6a8c000d6a8f54600068002d001ac006fda23d19cfa4358cc68e15ac300035ab300035aa300035aa3d518001a000b4006b000f60022c00fc59a3d19e8cc000d68cf46600068002d688f466b06c05667509c6b0c000d6acc000d6a8c000d6a8f54600068002d001ac003d8008b001960036ccd1e68c000d668f447a2300035a23d198864758c468ea1ac300035ab300035aa3000346fcab18c235716b14000d6ad4000d3c1b01599d4271ac700034fdac443c3531a18129cb814e5c0001b0007f001d0005c4010d0023a004b400a68015d002fa014e002a40055800af001620) hx hn hs hk rfl (by decide +kernel)

theorem reject_missing : checkTree 1 19 0 0 = false := by decide +kernel

theorem reject_turn : accept 0 562231907108488 = false := by decide +kernel

end QubitSettings.Seven.Census.Arrangement
