import QubitMeasurements.Seven.TenRaysBase

/-! Exact native ten-deletion families for the doubled-contact comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.DoubledRays

open Thirteen Rays

-- (12,940) K17670653743363 · 13 rays · 5 pivot leaves
def pivots940 : Pivots 13 where
  seeds := ![seed228, seed157, seed156, seed007, seed009, seed051, seed021, seed022, seed063, seed064, seed068, seed076, seed241]
  tree := fork 1 [(30, fork 2 [(32, fork 0 [(1, fork 5 [(7, fork 8 [(57, fork 10 [(50, fork 11 [(49, fork 3 [(19, fork 6 [(27, fork 7 [(41, leaf)])]), (27, fork 4 [(19, fork 7 [(9, leaf)])])])])]), (49, fork 9 [(57, fork 10 [(58, fork 3 [(19, fork 6 [(27, fork 7 [(43, leaf)])]), (27, fork 4 [(19, fork 7 [(11, leaf)])])])])])])]), (9, fork 3 [(27, fork 4 [(41, fork 5 [(54, fork 8 [(57, fork 10 [(50, fork 11 [(11, fork 12 [(1, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified940 : pivots940.Good 0 611915 := by decide +kernel

def rec940 : Thirteen.Family 13 0 611915 := certified940.family

-- (12,1543) K598134325932615 · 15 rays · 14 pivot leaves
def pivots1543 : Pivots 15 where
  seeds := ![seed228, seed157, seed227, seed156, seed007, seed009, seed051, seed021, seed022, seed064, seed066, seed181, seed068, seed071, seed243]
  tree := fork 1 [(14, fork 2 [(32, fork 0 [(28, fork 6 [(7, fork 9 [(57, fork 12 [(34, fork 13 [(30, fork 4 [(46, fork 7 [(25, fork 8 [(43, leaf)])]), (25, fork 5 [(46, fork 8 [(11, leaf)])])])])]), (25, fork 5 [(46, fork 8 [(11, fork 10 [(57, fork 12 [(34, fork 13 [(27, leaf)])])])])]), (34, fork 10 [(57, fork 13 [(58, fork 4 [(46, fork 7 [(25, fork 8 [(42, leaf)])]), (25, fork 5 [(46, fork 8 [(11, leaf)])])])])])])]), (25, fork 5 [(46, fork 6 [(38, fork 8 [(11, fork 10 [(57, fork 12 [(34, fork 13 [(27, fork 14 [(28, leaf)])])])])])])])])]), (28, fork 2 [(1, fork 3 [(14, fork 6 [(7, fork 9 [(57, fork 12 [(29, fork 13 [(30, fork 4 [(17, fork 7 [(25, fork 8 [(43, leaf)])]), (25, fork 5 [(17, fork 8 [(11, leaf)])])])])]), (25, fork 5 [(17, fork 8 [(11, fork 10 [(57, fork 12 [(29, fork 13 [(27, leaf)])])])])]), (29, fork 10 [(57, fork 13 [(58, fork 4 [(17, fork 7 [(25, fork 8 [(42, leaf)])]), (25, fork 5 [(17, fork 8 [(11, leaf)])])])])])])]), (42, fork 4 [(17, fork 6 [(21, fork 7 [(11, fork 9 [(29, fork 10 [(43, fork 11 [(14, fork 13 [(58, leaf)])])])])])])])])]), (30, fork 0 [(28, fork 2 [(33, fork 3 [(14, fork 6 [(7, fork 9 [(57, fork 12 [(58, fork 4 [(19, fork 7 [(27, fork 8 [(43, leaf)])]), (27, fork 5 [(19, fork 8 [(11, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1543 : pivots1543.Good 0 607947 := by decide +kernel

def rec1543 : Thirteen.Family 15 0 607947 := certified1543.family

end QubitSettings.Seven.Census.Deletion.Ten.DoubledRays
