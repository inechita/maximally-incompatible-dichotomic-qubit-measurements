import QubitMeasurements.Seven.TenRaysBase

/-! Complete native families for twelve contacts. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Rays

open Thirteen

-- (12,2691) K576498135699558943 · 13 rays · 6 pivot leaves
def pivots2691 : Pivots 13 where
  seeds := ![seed157, seed054, seed024, seed010, seed156, seed003, seed018, seed051, seed021, seed022, seed052, seed064, seed068]
  tree := fork 6 [(51, fork 11 [(57, fork 12 [(58, fork 1 [(7, fork 2 [(15, fork 8 [(39, fork 9 [(43, fork 0 [(0, fork 3 [(16, fork 5 [(32, leaf)])]), (16, fork 4 [(0, fork 5 [(17, leaf)])])])])])]), (15, fork 7 [(7, fork 8 [(39, fork 9 [(43, fork 0 [(0, fork 3 [(16, fork 5 [(32, leaf)])]), (16, fork 4 [(0, fork 5 [(17, leaf)])])])])]), (39, fork 9 [(11, fork 10 [(7, fork 0 [(0, fork 3 [(24, fork 5 [(32, leaf)])]), (24, fork 4 [(0, fork 5 [(27, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2691 : pivots2691.Good 0 615033 := by decide +kernel

def rec2691 : Thirteen.Family 13 0 615033 := certified2691.family

end QubitSettings.Seven.Census.Deletion.Ten.Rays
