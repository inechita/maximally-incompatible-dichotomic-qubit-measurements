import QubitMeasurements.Seven.TenRaysBase

/-! Exact native ten-deletion families for the mixed payment comparisons. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.MixedRays

open Thirteen Rays

-- (12,289) K90364184103 · 12 rays · 3 pivot leaves
def pivots289 : Pivots 12 where
  seeds := ![seed228, seed157, seed006, seed007, seed023, seed009, seed021, seed022, seed035, seed064, seed040, seed166]
  tree := fork 0 [(1, fork 4 [(15, fork 9 [(50, fork 1 [(30, fork 2 [(35, fork 8 [(59, fork 10 [(60, fork 3 [(19, fork 6 [(26, fork 7 [(23, leaf)])]), (26, fork 5 [(19, fork 7 [(55, leaf)])])])])])]), (26, fork 2 [(39, fork 5 [(19, fork 7 [(55, fork 8 [(27, fork 10 [(37, fork 11 [(30, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified289 : pivots289.Good 1 870163 := by decide +kernel

def rec289 : Thirteen.Family 12 1 870163 := certified289.family

-- (12,593) K1116727280103 · 12 rays · 3 pivot leaves
def pivots593 : Pivots 12 where
  seeds := ![seed246, seed228, seed157, seed009, seed035, seed063, seed064, seed089, seed090, seed040, seed016, seed166]
  tree := fork 5 [(49, fork 6 [(50, fork 10 [(56, fork 2 [(30, fork 3 [(23, fork 4 [(59, fork 7 [(35, fork 0 [(1, fork 8 [(26, fork 9 [(5, leaf)])]), (26, fork 1 [(1, fork 9 [(37, leaf)])])])])])]), (26, fork 1 [(1, fork 3 [(19, fork 4 [(27, fork 7 [(3, fork 9 [(37, fork 11 [(30, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified593 : pivots593.Good 1 890119 := by decide +kernel

def rec593 : Thirteen.Family 12 1 890119 := certified593.family

-- (12,3214) K2346376042321543189 · 12 rays · 4 pivot leaves
def pivots3214 : Pivots 12 where
  seeds := ![seed228, seed157, seed006, seed007, seed023, seed009, seed021, seed022, seed223, seed064, seed040, seed016]
  tree := fork 1 [(30, fork 2 [(35, fork 4 [(15, fork 9 [(50, fork 0 [(1, fork 10 [(5, fork 11 [(56, fork 3 [(19, fork 6 [(27, fork 7 [(23, leaf)])]), (27, fork 5 [(19, fork 7 [(55, leaf)])])])])]), (5, fork 8 [(1, fork 11 [(60, fork 3 [(19, fork 6 [(36, fork 7 [(23, leaf)])]), (36, fork 5 [(19, fork 7 [(52, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3214 : pivots3214.Good 1 640787 := by decide +kernel

def rec3214 : Thirteen.Family 12 1 640787 := certified3214.family

end QubitSettings.Seven.Census.Deletion.Ten.MixedRays
