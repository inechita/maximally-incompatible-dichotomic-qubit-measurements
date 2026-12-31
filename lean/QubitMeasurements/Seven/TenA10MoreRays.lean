import QubitMeasurements.Seven.TenRaysBase

/-! Exact native ten-deletion families for the A10 comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.A10MoreRays

open Thirteen Rays

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh444 : Thirteen.Fits 28276456579720841738302089394398594250490308965192281049219253632523899649 64319595713797238566442072 ∧ Thirteen.Supports 28276456579720841738302089394398594250490308965192281049219253632523899649 2660774108521788925 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed444 : Seed := ⟨_, _, _, fresh444.1, fresh444.2⟩

-- (12,566) K1103820229299 · 14 rays · 9 pivot leaves
def pivots566 : Pivots 14 where
  seeds := ![seed248, seed246, seed228, seed157, seed156, seed007, seed009, seed018, seed051, seed021, seed022, seed068, seed199, seed444]
  tree := fork 4 [(32, fork 3 [(30, fork 2 [(28, fork 7 [(51, fork 11 [(58, fork 0 [(3, fork 8 [(7, fork 5 [(47, fork 9 [(27, fork 10 [(43, leaf)])]), (27, fork 6 [(47, fork 10 [(11, leaf)])])])]), (7, fork 1 [(3, fork 5 [(47, fork 9 [(39, fork 10 [(43, leaf)])]), (39, fork 6 [(47, fork 10 [(52, leaf)])])])])])])])]), (28, fork 11 [(29, fork 7 [(9, fork 0 [(1, fork 5 [(25, fork 6 [(43, fork 8 [(52, fork 12 [(11, fork 13 [(51, leaf)])])])])])]), (51, fork 12 [(30, fork 0 [(1, fork 8 [(7, fork 5 [(47, fork 9 [(25, fork 10 [(43, leaf)])]), (25, fork 6 [(47, fork 10 [(9, leaf)])])])]), (7, fork 1 [(1, fork 5 [(47, fork 9 [(39, fork 10 [(43, leaf)])]), (39, fork 6 [(47, fork 10 [(52, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified566 : pivots566.Good 0 550479 := by decide +kernel

def rec566 : Thirteen.Family 14 0 550479 := certified566.family

-- (12,1080) K87960930694435 · 14 rays · 8 pivot leaves
def pivots1080 : Pivots 14 where
  seeds := ![seed157, seed004, seed006, seed007, seed023, seed009, seed021, seed022, seed064, seed066, seed089, seed090, seed040, seed083]
  tree := fork 0 [(0, fork 4 [(15, fork 12 [(5, fork 1 [(39, fork 5 [(17, fork 7 [(55, fork 8 [(25, fork 9 [(33, fork 10 [(35, fork 11 [(27, leaf)])])])])])]), (35, fork 8 [(34, fork 9 [(33, fork 11 [(3, fork 3 [(17, fork 6 [(39, fork 7 [(42, leaf)])]), (39, fork 5 [(17, fork 7 [(55, leaf)])])])])])]), (33, fork 8 [(50, fork 7 [(55, fork 5 [(23, fork 2 [(39, fork 10 [(35, fork 11 [(27, leaf)])]), (35, fork 3 [(39, fork 11 [(3, leaf)])])])]), (23, fork 6 [(55, fork 2 [(17, fork 10 [(35, fork 11 [(19, leaf)])]), (35, fork 3 [(17, fork 11 [(3, leaf)])])])])])])])]), (42, fork 1 [(35, fork 3 [(17, fork 6 [(55, fork 8 [(34, fork 9 [(23, fork 11 [(3, fork 12 [(21, fork 13 [(15, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1080 : pivots1080.Good 1 608149 := by decide +kernel

def rec1080 : Thirteen.Family 14 1 608149 := certified1080.family

end QubitSettings.Seven.Census.Deletion.Ten.A10MoreRays
