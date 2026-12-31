import QubitMeasurements.Seven.TenRaysBase

/-! Exact native ten-deletion families for the A10 comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.A10Rays

open Thirteen Rays

-- (12,679) K2207634424295 · 14 rays · 11 pivot leaves
def pivots679 : Pivots 14 where
  seeds := ![seed228, seed157, seed004, seed006, seed007, seed023, seed009, seed021, seed022, seed064, seed114, seed066, seed040, seed083]
  tree := fork 12 [(21, fork 1 [(0, fork 2 [(35, fork 4 [(17, fork 5 [(42, fork 7 [(55, fork 9 [(34, fork 10 [(1, fork 11 [(23, fork 13 [(60, leaf)])])])])])])])])]), (60, fork 2 [(30, fork 0 [(0, fork 3 [(35, fork 5 [(14, fork 9 [(2, fork 10 [(33, fork 4 [(19, fork 7 [(27, fork 8 [(23, leaf)])]), (27, fork 6 [(19, fork 8 [(55, leaf)])])])])])])])]), (33, fork 0 [(1, fork 1 [(30, fork 3 [(35, fork 5 [(15, fork 9 [(50, fork 4 [(19, fork 7 [(27, fork 8 [(23, leaf)])]), (27, fork 6 [(19, fork 8 [(55, leaf)])])])])])])])]), (35, fork 9 [(34, fork 1 [(0, fork 5 [(14, fork 10 [(1, fork 11 [(30, fork 4 [(17, fork 7 [(27, fork 8 [(21, leaf)])]), (27, fork 6 [(17, fork 8 [(55, leaf)])])])])])]), (30, fork 0 [(0, fork 5 [(14, fork 10 [(33, fork 4 [(19, fork 7 [(27, fork 8 [(23, leaf)])]), (27, fork 6 [(19, fork 8 [(55, leaf)])])])])])]), (14, fork 0 [(0, fork 10 [(15, fork 11 [(30, fork 4 [(46, fork 7 [(27, fork 8 [(42, leaf)])]), (27, fork 6 [(46, fork 8 [(55, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified679 : pivots679.Good 1 608147 := by decide +kernel

def rec679 : Thirteen.Family 14 1 608147 := certified679.family

-- (12,3536) K4674736413213738067 · 14 rays · 8 pivot leaves
def pivots3536 : Pivots 14 where
  seeds := ![seed228, seed157, seed156, seed007, seed009, seed018, seed051, seed021, seed022, seed028, seed152, seed150, seed256, seed068]
  tree := fork 13 [(61, fork 0 [(1, fork 5 [(51, fork 9 [(7, fork 1 [(6, fork 10 [(30, fork 11 [(32, fork 3 [(47, fork 7 [(36, fork 8 [(20, leaf)])]), (36, fork 4 [(47, fork 8 [(52, leaf)])])])])]), (20, fork 2 [(6, fork 3 [(47, fork 7 [(52, fork 10 [(30, fork 11 [(43, leaf)])])])])]), (30, fork 2 [(6, fork 11 [(56, fork 3 [(47, fork 7 [(27, fork 8 [(20, leaf)])]), (27, fork 4 [(47, fork 8 [(52, leaf)])])])])])]), (56, fork 1 [(30, fork 2 [(32, fork 6 [(7, fork 3 [(47, fork 7 [(27, fork 8 [(43, leaf)])]), (27, fork 4 [(47, fork 8 [(11, leaf)])])])])])])])]), (20, fork 2 [(6, fork 3 [(47, fork 5 [(22, fork 7 [(52, fork 9 [(7, fork 10 [(30, fork 11 [(43, fork 12 [(1, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3536 : pivots3536.Good 0 583243 := by decide +kernel

def rec3536 : Thirteen.Family 14 0 583243 := certified3536.family

-- (12,4164) K13839703217031612507 · 13 rays · 5 pivot leaves
def pivots4164 : Pivots 13 where
  seeds := ![seed228, seed157, seed006, seed007, seed023, seed009, seed013, seed155, seed021, seed022, seed064, seed040, seed161]
  tree := fork 0 [(1, fork 10 [(57, fork 2 [(35, fork 11 [(60, fork 1 [(30, fork 4 [(14, fork 6 [(48, fork 3 [(19, fork 8 [(27, fork 9 [(23, leaf)])]), (27, fork 5 [(19, fork 9 [(55, leaf)])])])])]), (14, fork 6 [(15, fork 7 [(30, fork 3 [(46, fork 8 [(27, fork 9 [(40, leaf)])]), (27, fork 5 [(46, fork 9 [(55, leaf)])])])])])])]), (46, fork 1 [(14, fork 6 [(15, fork 7 [(19, fork 8 [(27, fork 9 [(40, fork 11 [(44, fork 12 [(35, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified4164 : pivots4164.Good 1 610067 := by decide +kernel

def rec4164 : Thirteen.Family 13 1 610067 := certified4164.family

end QubitSettings.Seven.Census.Deletion.Ten.A10Rays
