import QubitMeasurements.Seven.TenRaysBase

/-! Exact native ten-deletion families for the A10 comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.A10PlainRays

open Thirteen Rays

-- (12,739) K2886235062759 · 12 rays · 3 pivot leaves
def pivots739 : Pivots 12 where
  seeds := ![seed228, seed157, seed156, seed006, seed007, seed009, seed051, seed021, seed022, seed064, seed183, seed040]
  tree := fork 0 [(1, fork 1 [(30, fork 11 [(60, fork 2 [(32, fork 3 [(35, fork 6 [(7, fork 9 [(50, fork 4 [(19, fork 7 [(27, fork 8 [(40, leaf)])]), (27, fork 5 [(19, fork 8 [(11, leaf)])])])])])]), (40, fork 3 [(43, fork 4 [(19, fork 6 [(23, fork 7 [(11, fork 9 [(41, fork 10 [(32, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified739 : pivots739.Good 1 608075 := by decide +kernel

def rec739 : Thirteen.Family 12 1 608075 := certified739.family

-- (12,1798) K4503677005203487 · 12 rays · 4 pivot leaves
def pivots1798 : Pivots 12 where
  seeds := ![seed228, seed157, seed010, seed227, seed002, seed156, seed003, seed154, seed021, seed022, seed068, seed146]
  tree := fork 7 [(48, fork 8 [(39, fork 9 [(43, fork 10 [(58, fork 11 [(63, fork 3 [(1, fork 4 [(33, fork 1 [(14, fork 2 [(28, fork 6 [(46, leaf)])]), (28, fork 5 [(14, fork 6 [(17, leaf)])])])]), (33, fork 0 [(1, fork 1 [(14, fork 2 [(30, fork 6 [(46, leaf)])]), (30, fork 5 [(14, fork 6 [(19, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1798 : pivots1798.Good 0 2640611 := by decide +kernel

def rec1798 : Thirteen.Family 12 0 2640611 := certified1798.family

-- (12,2834) K613616222390714389 · 12 rays · 4 pivot leaves
def pivots2834 : Pivots 12 where
  seeds := ![seed228, seed157, seed156, seed007, seed009, seed154, seed155, seed051, seed021, seed022, seed064, seed068]
  tree := fork 0 [(1, fork 7 [(7, fork 10 [(57, fork 11 [(58, fork 1 [(14, fork 5 [(32, fork 6 [(30, fork 3 [(44, fork 8 [(27, fork 9 [(40, leaf)])]), (27, fork 4 [(44, fork 9 [(11, leaf)])])])])]), (30, fork 2 [(14, fork 5 [(48, fork 3 [(19, fork 8 [(27, fork 9 [(43, leaf)])]), (27, fork 4 [(19, fork 9 [(11, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2834 : pivots2834.Good 0 609867 := by decide +kernel

def rec2834 : Thirteen.Family 12 0 609867 := certified2834.family

end QubitSettings.Seven.Census.Deletion.Ten.A10PlainRays
