import QubitMeasurements.Seven.TenRaysBase

/-! Exact native ten-deletion families for the two direct payment comparisons. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.CreditRays

open Thirteen Rays

-- (12,1222) K168231722290181 · 11 rays · 2 pivot leaves
def pivots1222 : Pivots 11 where
  seeds := ![seed157, seed010, seed007, seed009, seed035, seed063, seed064, seed090, seed040, seed016, seed077]
  tree := fork 0 [(0, fork 6 [(50, fork 7 [(3, fork 8 [(5, fork 1 [(23, fork 2 [(47, fork 4 [(43, fork 5 [(42, fork 9 [(40, fork 10 [(31, leaf)])])])])]), (31, fork 2 [(39, fork 3 [(23, fork 4 [(59, fork 5 [(49, fork 9 [(56, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1222 : pivots1222.Good 1 890405 := by decide +kernel

def rec1222 : Thirteen.Family 11 1 890405 := certified1222.family

-- (12,1595) K1125927023022615 · 12 rays · 3 pivot leaves
def pivots1595 : Pivots 12 where
  seeds := ![seed157, seed007, seed023, seed009, seed035, seed062, seed063, seed064, seed066, seed090, seed040, seed083]
  tree := fork 0 [(0, fork 4 [(59, fork 9 [(3, fork 1 [(17, fork 2 [(42, fork 5 [(49, fork 7 [(34, fork 8 [(23, fork 10 [(21, fork 11 [(39, leaf)])])])])])]), (39, fork 2 [(15, fork 10 [(5, fork 3 [(23, fork 5 [(33, fork 6 [(17, fork 7 [(50, leaf)])])]), (17, fork 5 [(49, fork 7 [(34, fork 8 [(23, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1595 : pivots1595.Good 1 857749 := by decide +kernel

def rec1595 : Thirteen.Family 12 1 857749 := certified1595.family

end QubitSettings.Seven.Census.Deletion.Ten.CreditRays
