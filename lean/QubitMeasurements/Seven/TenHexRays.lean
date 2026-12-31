import QubitMeasurements.Seven.TenRaysBase

/-! Exact native ten-deletion families for the A9 frame bounds. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.HexRays

open Thirteen Rays

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh340 : Thirteen.Fits 117329800614115371520639421856739313918229011986214609340699021108510994 82458776070926896416969816 ∧ Thirteen.Supports 117329800614115371520639421856739313918229011986214609340699021108510994 897829255172276087 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed340 : Seed := ⟨_, _, _, fresh340.1, fresh340.2⟩

-- (12,515) K687212596539 · 14 rays · 7 pivot leaves
def pivots515 : Pivots 14 where
  seeds := ![seed228, seed157, seed010, seed156, seed003, seed007, seed009, seed018, seed051, seed021, seed022, seed052, seed068, seed242]
  tree := fork 7 [(51, fork 8 [(7, fork 0 [(1, fork 12 [(58, fork 1 [(14, fork 2 [(30, fork 4 [(32, fork 5 [(47, fork 9 [(39, fork 10 [(43, leaf)])]), (39, fork 6 [(47, fork 10 [(11, leaf)])])])])]), (30, fork 3 [(14, fork 4 [(31, fork 5 [(47, fork 9 [(39, fork 10 [(43, leaf)])]), (39, fork 6 [(47, fork 10 [(11, leaf)])])])])])])])]), (39, fork 6 [(47, fork 10 [(11, fork 0 [(1, fork 11 [(7, fork 12 [(58, fork 1 [(14, fork 2 [(24, fork 4 [(32, leaf)])]), (24, fork 3 [(14, fork 4 [(27, leaf)])])])])]), (24, fork 3 [(14, fork 4 [(27, fork 11 [(30, fork 12 [(26, fork 13 [(1, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified515 : pivots515.Good 0 550507 := by decide +kernel

def rec515 : Thirteen.Family 14 0 550507 := certified515.family

-- (12,1324) K281483567815427 · 13 rays · 5 pivot leaves
def pivots1324 : Pivots 13 where
  seeds := ![seed157, seed156, seed006, seed053, seed007, seed023, seed009, seed051, seed021, seed022, seed064, seed183, seed040]
  tree := fork 0 [(30, fork 12 [(60, fork 1 [(32, fork 2 [(35, fork 10 [(50, fork 3 [(7, fork 5 [(15, fork 4 [(19, fork 8 [(27, fork 9 [(23, leaf)])]), (27, fork 6 [(19, fork 9 [(55, leaf)])])])]), (15, fork 7 [(7, fork 4 [(19, fork 8 [(27, fork 9 [(40, leaf)])]), (27, fork 6 [(19, fork 9 [(11, leaf)])])])])])])]), (40, fork 2 [(43, fork 3 [(15, fork 4 [(19, fork 7 [(23, fork 8 [(11, fork 10 [(41, fork 11 [(32, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1324 : pivots1324.Good 1 608089 := by decide +kernel

def rec1324 : Thirteen.Family 13 1 608089 := certified1324.family

-- (12,2403) K72626050139423975 · 13 rays · 5 pivot leaves
def pivots2403 : Pivots 13 where
  seeds := ![seed228, seed157, seed010, seed156, seed003, seed154, seed018, seed051, seed021, seed022, seed052, seed068, seed242]
  tree := fork 5 [(48, fork 6 [(51, fork 0 [(1, fork 11 [(58, fork 7 [(7, fork 8 [(39, fork 9 [(43, fork 1 [(14, fork 2 [(30, fork 4 [(46, leaf)])]), (30, fork 3 [(14, fork 4 [(31, leaf)])])])])]), (39, fork 9 [(11, fork 10 [(7, fork 1 [(14, fork 2 [(24, fork 4 [(46, leaf)])]), (24, fork 3 [(14, fork 4 [(27, leaf)])])])])])])]), (24, fork 3 [(14, fork 4 [(27, fork 7 [(39, fork 9 [(11, fork 10 [(30, fork 11 [(26, fork 12 [(1, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2403 : pivots2403.Good 0 551531 := by decide +kernel

def rec2403 : Thirteen.Family 13 0 551531 := certified2403.family

-- (12,2473) K144680337053650503 · 12 rays · 3 pivot leaves
def pivots2473 : Pivots 12 where
  seeds := ![seed157, seed006, seed007, seed023, seed009, seed035, seed063, seed064, seed089, seed090, seed040, seed166]
  tree := fork 3 [(15, fork 6 [(49, fork 7 [(50, fork 0 [(0, fork 4 [(23, fork 5 [(59, fork 10 [(5, fork 1 [(39, fork 8 [(35, fork 9 [(26, leaf)])]), (35, fork 2 [(39, fork 9 [(3, leaf)])])])])])]), (26, fork 1 [(39, fork 4 [(19, fork 5 [(27, fork 8 [(3, fork 10 [(37, fork 11 [(0, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2473 : pivots2473.Good 1 857877 := by decide +kernel

def rec2473 : Thirteen.Family 12 1 857877 := certified2473.family

-- (12,748) K3298542355795 · 15 rays · 12 pivot leaves
def part748_0 : Thirteen.Plan 15 9 :=
  fork 0 [(1, fork 5 [(33, fork 12 [(5, fork 13 [(3, fork 8 [(46, fork 2 [(12, fork 3 [(25, fork 9 [(38, fork 10 [(47, leaf)])])])]), (47, fork 9 [(48, fork 2 [(12, fork 3 [(28, fork 7 [(46, leaf)])]), (28, fork 6 [(12, fork 7 [(25, leaf)])])])])])])])]), (3, fork 12 [(58, fork 8 [(46, fork 2 [(14, fork 9 [(38, fork 10 [(47, fork 1 [(1, fork 3 [(25, fork 5 [(33, leaf)])]), (25, fork 4 [(1, fork 5 [(31, leaf)])])])])])]), (47, fork 9 [(48, fork 4 [(1, fork 5 [(33, fork 2 [(14, fork 3 [(28, fork 7 [(46, leaf)])]), (28, fork 6 [(14, fork 7 [(25, leaf)])])])]), (33, fork 1 [(1, fork 2 [(14, fork 3 [(30, fork 7 [(46, leaf)])]), (30, fork 6 [(14, fork 7 [(31, leaf)])])])])])])])]), (25, fork 5 [(31, fork 12 [(29, fork 4 [(1, fork 13 [(3, fork 2 [(12, fork 8 [(46, fork 9 [(38, fork 10 [(28, leaf)])])]), (28, fork 6 [(12, fork 8 [(47, fork 9 [(48, leaf)])])])])]), (12, fork 8 [(46, fork 9 [(38, fork 10 [(28, fork 13 [(14, fork 14 [(1, leaf)])])])])])])])])]

def pivots748 : Pivots 15 where
  seeds := ![seed246, seed228, seed157, seed010, seed227, seed002, seed156, seed003, seed009, seed154, seed155, seed022, seed068, seed199, seed262]
  tree := fork 11 [(55, part748_0)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified748 : pivots748.Good 0 543975 := by decide +kernel

def rec748 : Thirteen.Family 15 0 543975 := certified748.family

-- (12,1794) K4503617345234991 · 14 rays · 12 pivot leaves
def pivots1794 : Pivots 14 where
  seeds := ![seed228, seed157, seed227, seed156, seed007, seed009, seed154, seed155, seed021, seed022, seed045, seed340, seed068, seed071]
  tree := fork 2 [(1, fork 10 [(59, fork 12 [(29, fork 13 [(33, fork 1 [(14, fork 6 [(32, fork 7 [(28, fork 4 [(46, fork 8 [(25, fork 9 [(40, leaf)])]), (25, fork 5 [(46, fork 9 [(55, leaf)])])])])]), (28, fork 3 [(14, fork 6 [(48, fork 4 [(17, fork 8 [(25, fork 9 [(23, leaf)])]), (25, fork 5 [(17, fork 9 [(55, leaf)])])])])])])])])]), (32, fork 0 [(1, fork 1 [(14, fork 7 [(48, fork 10 [(59, fork 12 [(34, fork 13 [(33, fork 4 [(46, fork 8 [(38, fork 9 [(40, leaf)])]), (38, fork 5 [(46, fork 9 [(55, leaf)])])])])])])])])]), (33, fork 0 [(1, fork 10 [(59, fork 12 [(61, fork 1 [(14, fork 6 [(32, fork 7 [(30, fork 4 [(46, fork 8 [(39, fork 9 [(40, leaf)])]), (39, fork 5 [(46, fork 9 [(55, leaf)])])])])]), (30, fork 3 [(14, fork 6 [(48, fork 4 [(19, fork 8 [(39, fork 9 [(23, leaf)])]), (39, fork 5 [(19, fork 9 [(55, leaf)])])])])])])])])]), (40, fork 1 [(14, fork 4 [(46, fork 7 [(23, fork 8 [(55, fork 0 [(1, fork 6 [(32, fork 10 [(59, fork 12 [(29, fork 13 [(33, leaf)])])])]), (29, fork 6 [(34, fork 10 [(42, fork 11 [(1, fork 13 [(61, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1794 : pivots1794.Good 0 675523 := by decide +kernel

def rec1794 : Thirteen.Family 14 0 675523 := certified1794.family

-- (12,2170) K36099715519091163 · 14 rays · 12 pivot leaves
def pivots2170 : Pivots 14 where
  seeds := ![seed228, seed157, seed227, seed156, seed007, seed009, seed154, seed155, seed051, seed021, seed022, seed068, seed071, seed243]
  tree := fork 2 [(1, fork 8 [(7, fork 11 [(29, fork 12 [(33, fork 1 [(14, fork 6 [(32, fork 7 [(28, fork 4 [(46, fork 9 [(25, fork 10 [(40, leaf)])]), (25, fork 5 [(46, fork 10 [(11, leaf)])])])])]), (28, fork 3 [(14, fork 6 [(48, fork 4 [(17, fork 9 [(25, fork 10 [(43, leaf)])]), (25, fork 5 [(17, fork 10 [(11, leaf)])])])])])])])])]), (32, fork 1 [(14, fork 7 [(48, fork 11 [(34, fork 0 [(1, fork 8 [(7, fork 12 [(33, fork 4 [(46, fork 9 [(25, fork 10 [(40, leaf)])]), (25, fork 5 [(46, fork 10 [(11, leaf)])])])])]), (25, fork 5 [(46, fork 8 [(38, fork 10 [(11, fork 12 [(27, fork 13 [(1, leaf)])])])])])])])])]), (33, fork 0 [(1, fork 8 [(7, fork 11 [(58, fork 1 [(14, fork 6 [(32, fork 7 [(30, fork 4 [(46, fork 9 [(27, fork 10 [(40, leaf)])]), (27, fork 5 [(46, fork 10 [(11, leaf)])])])])]), (30, fork 3 [(14, fork 6 [(48, fork 4 [(19, fork 9 [(27, fork 10 [(43, leaf)])]), (27, fork 5 [(19, fork 10 [(11, leaf)])])])])])])])])]), (40, fork 0 [(1, fork 1 [(14, fork 4 [(46, fork 6 [(32, fork 7 [(43, fork 8 [(7, fork 9 [(11, fork 11 [(42, fork 12 [(33, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2170 : pivots2170.Good 0 544459 := by decide +kernel

def rec2170 : Thirteen.Family 14 0 544459 := certified2170.family

end QubitSettings.Seven.Census.Deletion.Ten.HexRays
