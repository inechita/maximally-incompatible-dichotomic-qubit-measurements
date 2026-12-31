import QubitMeasurements.Seven.TenRaysBase

/-! Exact native ten-deletion families for the two-frame comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Credit964Rays

open Thirteen Rays

-- (12,964) K18833434608647 · 10 rays · 1 pivot leaves
def pivots964 : Pivots 10 where
  seeds := ![seed157, seed007, seed023, seed009, seed035, seed063, seed064, seed090, seed040, seed016]
  tree := fork 0 [(0, fork 1 [(39, fork 2 [(15, fork 3 [(23, fork 4 [(59, fork 5 [(49, fork 6 [(50, fork 7 [(3, fork 8 [(5, fork 9 [(56, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified964 : pivots964.Good 1 890389 := by decide +kernel

def rec964 : Thirteen.Family 10 1 890389 := certified964.family

end QubitSettings.Seven.Census.Deletion.Ten.Credit964Rays
