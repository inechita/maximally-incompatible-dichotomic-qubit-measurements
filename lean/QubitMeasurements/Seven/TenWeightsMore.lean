import QubitMeasurements.Seven.TenWeightsRays

/-! Exact native ten-deletion families for the weighted comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Rays

open Thirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh471 : Thirteen.Fits 28381302120701880779005161145094263346308412784546509445639928805075255552 62057563654485948179432518 ∧ Thirteen.Supports 28381302120701880779005161145094263346308412784546509445639928805075255552 3117101455682847444 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed471 : Seed := ⟨_, _, _, fresh471.1, fresh471.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh474 : Thirteen.Fits 28381302120701881220460008748951548311744095655456064154288726241583497729 62057564730847358649320792 ∧ Thirteen.Supports 28381302120701881220460008748951548311744095655456064154288726241583497729 3117335180037584885 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed474 : Seed := ⟨_, _, _, fresh474.1, fresh474.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh510 : Thirteen.Fits 31914133539781353500874987511214300123409147211148162119680392734309486849 100592368081851626462397272 ∧ Thirteen.Supports 31914133539781353500874987511214300123409147211148162119680392734309486849 4283414832553598813 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed510 : Seed := ⟨_, _, _, fresh510.1, fresh510.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh536 : Thirteen.Fits 58417702228927808775146019524943626586735403658969428054521501866148434689 61982006867401888510465112 ∧ Thirteen.Supports 58417702228927808775146019524943626586735403658969428054521501866148434689 4283612590027789565 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed536 : Seed := ⟨_, _, _, fresh536.1, fresh536.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh537 : Thirteen.Fits 58417702228927808775152404728165169529204396904791906948347665923211203329 61982006871623944710079832 ∧ Thirteen.Supports 58417702228927808775152404728165169529204396904791906948347665923211203329 4283626196265402365 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed537 : Seed := ⟨_, _, _, fresh537.1, fresh537.2⟩

-- (12,278) K85900276247 · 15 rays · 11 pivot leaves
def pivots278 : Pivots 15 where
  seeds := ![seed157, seed009, seed155, seed035, seed134, seed063, seed064, seed089, seed090, seed040, seed016, seed005, seed166, seed163, seed510]
  tree := fork 3 [(9, fork 0 [(8, fork 1 [(40, fork 2 [(50, fork 9 [(13, fork 11 [(56, fork 4 [(59, fork 5 [(38, fork 7 [(35, fork 8 [(27, leaf)])])]), (35, fork 5 [(34, fork 8 [(3, fork 13 [(59, leaf)])])])])])])])])]), (27, fork 7 [(3, fork 9 [(37, fork 0 [(8, fork 1 [(40, fork 2 [(26, fork 4 [(59, fork 5 [(14, fork 6 [(9, fork 11 [(56, leaf)])])])])])]), (14, fork 1 [(46, fork 2 [(26, fork 4 [(59, fork 6 [(38, fork 10 [(8, fork 11 [(49, leaf)])])])])])]), (26, fork 1 [(19, fork 6 [(50, fork 4 [(59, fork 5 [(14, fork 10 [(8, fork 11 [(48, leaf)])])]), (48, fork 5 [(49, fork 10 [(56, fork 12 [(59, leaf)])])])])])])])])]), (38, fork 0 [(14, fork 1 [(46, fork 2 [(50, fork 7 [(34, fork 11 [(49, fork 4 [(59, fork 8 [(27, fork 9 [(5, fork 10 [(9, leaf)])])]), (5, fork 8 [(37, fork 10 [(13, fork 14 [(59, leaf)])])])])])])])])]), (59, fork 7 [(35, fork 8 [(27, fork 9 [(5, fork 0 [(0, fork 1 [(23, fork 5 [(14, fork 6 [(50, fork 10 [(8, fork 11 [(48, leaf)])])])])]), (8, fork 1 [(40, fork 2 [(0, fork 5 [(14, fork 6 [(9, fork 11 [(56, leaf)])])])])]), (14, fork 1 [(46, fork 2 [(0, fork 6 [(38, fork 10 [(8, fork 11 [(49, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified278 : pivots278.Good 1 892165 := by decide +kernel

def rec278 : Thirteen.Family 15 1 892165 := certified278.family

-- (12,328) K124873869827 · 10 rays · 1 pivot leaves
def pivots328 : Pivots 10 where
  seeds := ![seed228, seed157, seed156, seed007, seed023, seed009, seed035, seed063, seed064, seed040]
  tree := fork 0 [(1, fork 1 [(30, fork 2 [(32, fork 3 [(39, fork 4 [(15, fork 5 [(23, fork 6 [(59, fork 7 [(49, fork 8 [(50, fork 9 [(60, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified328 : pivots328.Good 1 857683 := by decide +kernel

def rec328 : Thirteen.Family 10 1 857683 := certified328.family

-- (12,458) K382554738953 · 14 rays · 7 pivot leaves
def pivots458 : Pivots 14 where
  seeds := ![seed010, seed003, seed009, seed015, seed022, seed063, seed090, seed040, seed016, seed031, seed059, seed060, seed099, seed100]
  tree := fork 7 [(5, fork 6 [(2, fork 1 [(34, fork 3 [(49, fork 8 [(57, fork 9 [(6, fork 0 [(16, fork 4 [(43, fork 10 [(47, fork 11 [(26, leaf)])])]), (26, fork 2 [(16, fork 4 [(11, fork 10 [(3, leaf)])])])])])])])]), (3, fork 0 [(26, fork 1 [(32, fork 2 [(47, fork 3 [(51, fork 4 [(11, fork 5 [(2, fork 8 [(56, fork 9 [(62, leaf)])])])])])])])]), (11, fork 2 [(43, fork 3 [(55, fork 8 [(9, fork 9 [(54, fork 0 [(26, fork 1 [(31, fork 5 [(2, fork 10 [(3, leaf)])])]), (31, fork 5 [(34, fork 10 [(32, fork 12 [(26, leaf)])])])])])])])]), (26, fork 1 [(31, fork 2 [(16, fork 8 [(24, fork 9 [(30, fork 4 [(11, fork 3 [(55, fork 5 [(2, fork 10 [(3, leaf)])])]), (55, fork 5 [(49, fork 10 [(51, fork 13 [(11, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified458 : pivots458.Good 2 1692772 := by decide +kernel

def rec458 : Thirteen.Family 14 2 1692772 := certified458.family

-- (12,621) K1151071158741 · 11 rays · 2 pivot leaves
def pivots621 : Pivots 11 where
  seeds := ![seed157, seed007, seed023, seed009, seed035, seed063, seed064, seed040, seed016, seed153, seed177]
  tree := fork 0 [(30, fork 3 [(23, fork 5 [(49, fork 8 [(56, fork 1 [(39, fork 2 [(15, fork 4 [(27, fork 6 [(50, fork 7 [(5, fork 9 [(63, leaf)])])])])]), (27, fork 2 [(11, fork 6 [(54, fork 7 [(52, fork 9 [(59, fork 10 [(39, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified621 : pivots621.Good 1 2987537 := by decide +kernel

def rec621 : Thirteen.Family 11 1 2987537 := certified621.family

-- (12,708) K2250832613911 · 12 rays · 5 pivot leaves
def pivots708 : Pivots 12 where
  seeds := ![seed157, seed156, seed053, seed007, seed023, seed009, seed035, seed169, seed168, seed063, seed064, seed040]
  tree := fork 9 [(49, fork 10 [(50, fork 11 [(60, fork 0 [(8, fork 2 [(15, fork 3 [(24, fork 5 [(40, fork 6 [(11, fork 7 [(30, fork 8 [(32, leaf)])])])])])]), (24, fork 5 [(19, fork 7 [(30, fork 1 [(32, fork 2 [(39, fork 4 [(8, fork 6 [(27, leaf)])])]), (8, fork 2 [(15, fork 6 [(11, fork 8 [(32, leaf)])])])])])]), (30, fork 3 [(24, fork 5 [(23, fork 1 [(32, fork 2 [(7, fork 4 [(8, fork 6 [(59, leaf)])])]), (8, fork 2 [(15, fork 6 [(11, fork 8 [(32, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified708 : pivots708.Good 1 857689 := by decide +kernel

def rec708 : Thirteen.Family 12 1 857689 := certified708.family

-- (12,724) K2405282807891 · 10 rays · 1 pivot leaves
def pivots724 : Pivots 10 where
  seeds := ![seed157, seed010, seed009, seed035, seed063, seed064, seed090, seed040, seed016, seed031]
  tree := fork 0 [(0, fork 1 [(31, fork 2 [(47, fork 3 [(59, fork 4 [(49, fork 5 [(50, fork 6 [(3, fork 7 [(5, fork 8 [(56, fork 9 [(62, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified724 : pivots724.Good 1 1938469 := by decide +kernel

def rec724 : Thirteen.Family 10 1 1938469 := certified724.family

-- (12,768) K3341754896387 · 11 rays · 2 pivot leaves
def pivots768 : Pivots 11 where
  seeds := ![seed228, seed157, seed006, seed007, seed023, seed009, seed035, seed063, seed064, seed040, seed166]
  tree := fork 0 [(1, fork 4 [(15, fork 7 [(49, fork 8 [(50, fork 1 [(30, fork 2 [(35, fork 3 [(26, fork 5 [(23, fork 6 [(59, fork 9 [(60, leaf)])])])])]), (26, fork 2 [(39, fork 5 [(19, fork 6 [(27, fork 9 [(37, fork 10 [(30, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified768 : pivots768.Good 1 857875 := by decide +kernel

def rec768 : Thirteen.Family 11 1 857875 := certified768.family

-- (12,814) K4621437371651 · 12 rays · 3 pivot leaves
def pivots814 : Pivots 12 where
  seeds := ![seed157, seed006, seed007, seed023, seed009, seed035, seed063, seed064, seed040, seed166, seed153, seed177]
  tree := fork 6 [(49, fork 0 [(26, fork 1 [(39, fork 3 [(15, fork 4 [(19, fork 5 [(27, fork 7 [(50, fork 8 [(37, fork 9 [(30, fork 10 [(63, leaf)])])])])])])])]), (30, fork 1 [(35, fork 4 [(23, fork 2 [(26, fork 3 [(15, fork 5 [(27, fork 7 [(50, fork 8 [(5, fork 10 [(63, leaf)])])])])]), (27, fork 3 [(11, fork 7 [(54, fork 8 [(52, fork 10 [(59, fork 11 [(26, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified814 : pivots814.Good 1 2955025 := by decide +kernel

def rec814 : Thirteen.Family 12 1 2955025 := certified814.family

-- (12,910) K13469022881541 · 10 rays · 1 pivot leaves
def pivots910 : Pivots 10 where
  seeds := ![seed157, seed156, seed023, seed009, seed035, seed063, seed064, seed090, seed040, seed016]
  tree := fork 0 [(30, fork 1 [(32, fork 2 [(15, fork 3 [(23, fork 4 [(59, fork 5 [(49, fork 6 [(50, fork 7 [(3, fork 8 [(5, fork 9 [(56, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified910 : pivots910.Good 1 889941 := by decide +kernel

def rec910 : Thirteen.Family 10 1 889941 := certified910.family

-- (12,958) K18700292719879 · 13 rays · 9 pivot leaves
def part958_0 : Thirteen.Plan 13 9 :=
  fork 0 [(0, fork 2 [(26, fork 4 [(23, fork 1 [(5, fork 3 [(15, fork 5 [(52, fork 7 [(53, fork 9 [(7, fork 12 [(60, leaf)])])])])]), (7, fork 3 [(15, fork 5 [(59, fork 7 [(49, fork 11 [(5, fork 12 [(56, leaf)])])])])]), (15, fork 5 [(11, fork 7 [(10, fork 9 [(7, fork 11 [(5, fork 12 [(8, leaf)])])])])])])])]), (8, fork 1 [(15, fork 2 [(26, fork 4 [(40, fork 5 [(11, fork 6 [(0, fork 7 [(10, fork 9 [(56, fork 11 [(60, leaf)])])])])])])])]), (10, fork 1 [(15, fork 2 [(26, fork 4 [(42, fork 5 [(11, fork 6 [(0, fork 9 [(49, fork 11 [(53, fork 12 [(8, leaf)])])])])])])])]), (26, fork 4 [(19, fork 1 [(15, fork 5 [(11, fork 6 [(0, fork 7 [(10, fork 9 [(39, fork 11 [(37, fork 12 [(8, leaf)])])])])])]), (37, fork 7 [(53, fork 12 [(60, fork 3 [(15, fork 5 [(11, fork 6 [(0, fork 9 [(39, leaf)])])]), (11, fork 6 [(52, fork 9 [(27, fork 10 [(15, leaf)])])])])])]), (39, fork 3 [(15, fork 5 [(27, fork 6 [(0, fork 7 [(49, fork 11 [(37, fork 12 [(56, leaf)])])])])])])])])]

def pivots958 : Pivots 13 where
  seeds := ![seed157, seed053, seed007, seed023, seed009, seed035, seed169, seed063, seed064, seed079, seed474, seed040, seed016]
  tree := fork 8 [(50, part958_0)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified958 : pivots958.Good 1 890393 := by decide +kernel

def rec958 : Thirteen.Family 13 1 890393 := certified958.family

-- (12,1530) K566248491582803 · 11 rays · 2 pivot leaves
def pivots1530 : Pivots 11 where
  seeds := ![seed157, seed156, seed006, seed007, seed023, seed009, seed035, seed063, seed064, seed040, seed166]
  tree := fork 1 [(32, fork 4 [(15, fork 7 [(49, fork 8 [(50, fork 0 [(30, fork 2 [(35, fork 3 [(26, fork 5 [(23, fork 6 [(59, fork 9 [(5, leaf)])])])])]), (26, fork 2 [(39, fork 5 [(19, fork 6 [(27, fork 9 [(37, fork 10 [(30, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1530 : pivots1530.Good 1 857937 := by decide +kernel

def rec1530 : Thirteen.Family 11 1 857937 := certified1530.family

-- (12,1601) K1125942857839127 · 12 rays · 4 pivot leaves
def pivots1601 : Pivots 12 where
  seeds := ![seed157, seed006, seed053, seed007, seed023, seed009, seed035, seed169, seed063, seed064, seed040, seed166]
  tree := fork 8 [(49, fork 9 [(50, fork 1 [(35, fork 10 [(60, fork 0 [(0, fork 2 [(7, fork 3 [(26, fork 4 [(8, fork 5 [(23, fork 6 [(59, leaf)])])])])]), (8, fork 2 [(15, fork 3 [(26, fork 5 [(40, fork 6 [(11, fork 7 [(0, leaf)])])])])]), (26, fork 2 [(39, fork 4 [(8, fork 5 [(19, fork 6 [(27, fork 7 [(0, leaf)])])])])])])]), (39, fork 0 [(26, fork 4 [(15, fork 5 [(19, fork 6 [(27, fork 7 [(7, fork 10 [(37, fork 11 [(35, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1601 : pivots1601.Good 1 857881 := by decide +kernel

def rec1601 : Thirteen.Family 12 1 857881 := certified1601.family

-- (12,1623) K1126243588121397 · 11 rays · 2 pivot leaves
def pivots1623 : Pivots 11 where
  seeds := ![seed157, seed006, seed007, seed023, seed009, seed035, seed063, seed064, seed040, seed016, seed166]
  tree := fork 3 [(15, fork 6 [(49, fork 7 [(50, fork 9 [(56, fork 0 [(0, fork 1 [(35, fork 2 [(26, fork 4 [(23, fork 5 [(59, fork 8 [(5, leaf)])])])])]), (26, fork 1 [(39, fork 4 [(19, fork 5 [(27, fork 8 [(37, fork 10 [(0, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1623 : pivots1623.Good 1 890641 := by decide +kernel

def rec1623 : Thirteen.Family 11 1 890641 := certified1623.family

-- (12,2122) K36029005324881323 · 11 rays · 2 pivot leaves
def pivots2122 : Pivots 11 where
  seeds := ![seed157, seed009, seed022, seed035, seed063, seed064, seed089, seed090, seed040, seed016, seed166]
  tree := fork 2 [(55, fork 4 [(49, fork 5 [(50, fork 9 [(56, fork 0 [(0, fork 1 [(47, fork 3 [(59, fork 6 [(35, fork 7 [(26, fork 8 [(5, leaf)])])])])]), (26, fork 1 [(19, fork 3 [(27, fork 6 [(3, fork 8 [(37, fork 10 [(0, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2122 : pivots2122.Good 1 906501 := by decide +kernel

def rec2122 : Thirteen.Family 11 1 906501 := certified2122.family

-- (12,2398) K72341272337056475 · 14 rays · 17 pivot leaves
def pivots2398 : Pivots 14 where
  seeds := ![seed157, seed053, seed007, seed023, seed009, seed035, seed169, seed063, seed212, seed064, seed210, seed218, seed090, seed040]
  tree := fork 1 [(5, fork 0 [(28, fork 2 [(39, fork 5 [(59, fork 12 [(60, fork 3 [(15, fork 4 [(40, fork 7 [(49, fork 9 [(13, fork 10 [(7, leaf)])])])]), (13, fork 4 [(40, fork 7 [(29, fork 8 [(15, fork 10 [(50, leaf)])])])]), (40, fork 7 [(21, fork 8 [(15, fork 9 [(13, fork 10 [(23, leaf)])])])])])])])])]), (7, fork 0 [(0, fork 2 [(39, fork 3 [(15, fork 4 [(23, fork 5 [(59, fork 7 [(49, fork 9 [(50, fork 12 [(3, fork 13 [(5, leaf)])])])])])])])])]), (13, fork 4 [(40, fork 5 [(9, fork 7 [(29, fork 10 [(50, fork 12 [(60, fork 2 [(39, fork 0 [(24, fork 6 [(5, fork 8 [(15, leaf)])])]), (24, fork 6 [(28, fork 8 [(8, fork 11 [(39, leaf)])])])])])])])])]), (15, fork 0 [(8, fork 2 [(39, fork 4 [(40, fork 7 [(49, fork 5 [(9, fork 6 [(59, fork 10 [(50, fork 12 [(11, fork 13 [(13, leaf)])])])]), (11, fork 6 [(59, fork 9 [(9, fork 10 [(3, fork 13 [(60, leaf)])])])]), (59, fork 9 [(9, fork 10 [(7, fork 12 [(11, fork 13 [(5, leaf)])])])])])])])])]), (39, fork 0 [(24, fork 3 [(15, fork 4 [(40, fork 7 [(49, fork 5 [(9, fork 6 [(59, fork 10 [(50, fork 12 [(27, fork 13 [(13, leaf)])])])]), (27, fork 6 [(59, fork 9 [(9, fork 10 [(3, fork 13 [(60, leaf)])])])]), (59, fork 9 [(9, fork 10 [(7, fork 12 [(27, fork 13 [(5, leaf)])])])])])])]), (9, fork 4 [(40, fork 6 [(59, fork 7 [(25, fork 8 [(15, fork 10 [(50, fork 12 [(27, fork 13 [(13, leaf)])])])])])])]), (13, fork 4 [(40, fork 5 [(9, fork 6 [(5, fork 7 [(29, fork 8 [(15, fork 10 [(50, fork 12 [(60, leaf)])])])])])])]), (40, fork 7 [(17, fork 8 [(15, fork 5 [(9, fork 6 [(59, fork 10 [(50, fork 12 [(27, fork 13 [(13, leaf)])])])]), (27, fork 6 [(59, fork 9 [(9, fork 10 [(19, fork 13 [(60, leaf)])])])]), (59, fork 9 [(9, fork 10 [(23, fork 12 [(27, fork 13 [(5, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2398 : pivots2398.Good 1 857629 := by decide +kernel

def rec2398 : Thirteen.Family 14 1 857629 := certified2398.family

-- (12,2753) K577032524657721367 · 14 rays · 14 pivot leaves
def pivots2753 : Pivots 14 where
  seeds := ![seed157, seed009, seed035, seed169, seed063, seed064, seed210, seed090, seed040, seed095, seed016, seed153, seed195, seed209]
  tree := fork 4 [(17, fork 13 [(49, fork 11 [(43, fork 7 [(11, fork 8 [(5, fork 12 [(47, fork 0 [(30, fork 5 [(54, fork 9 [(23, fork 10 [(8, leaf)])])]), (8, fork 5 [(9, fork 6 [(30, fork 9 [(40, leaf)])])])])])])]), (47, fork 2 [(9, fork 0 [(8, fork 3 [(43, fork 6 [(50, fork 7 [(11, fork 8 [(13, fork 9 [(40, leaf)])])])])])]), (11, fork 3 [(43, fork 8 [(37, fork 0 [(26, fork 5 [(50, fork 9 [(19, fork 10 [(8, leaf)])])]), (8, fork 5 [(9, fork 6 [(26, fork 9 [(40, leaf)])])])])])]), (43, fork 7 [(11, fork 8 [(5, fork 0 [(30, fork 5 [(50, fork 9 [(23, fork 10 [(8, leaf)])])]), (8, fork 5 [(9, fork 6 [(30, fork 9 [(40, leaf)])])])])])])])])]), (49, fork 1 [(17, fork 11 [(59, fork 7 [(11, fork 8 [(5, fork 12 [(63, fork 0 [(30, fork 5 [(54, fork 9 [(7, fork 10 [(8, leaf)])])]), (8, fork 5 [(9, fork 6 [(30, fork 9 [(56, leaf)])])])])])])]), (63, fork 2 [(9, fork 0 [(8, fork 3 [(59, fork 6 [(50, fork 7 [(11, fork 8 [(13, fork 9 [(56, leaf)])])])])])]), (11, fork 3 [(59, fork 8 [(37, fork 0 [(26, fork 5 [(50, fork 9 [(3, fork 10 [(8, leaf)])])]), (8, fork 5 [(9, fork 6 [(26, fork 9 [(56, leaf)])])])])])]), (59, fork 7 [(11, fork 8 [(5, fork 0 [(30, fork 5 [(50, fork 9 [(7, fork 10 [(8, leaf)])])]), (8, fork 5 [(9, fork 6 [(30, fork 9 [(56, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2753 : pivots2753.Good 1 2987021 := by decide +kernel

def rec2753 : Thirteen.Family 14 1 2987021 := certified2753.family

-- (12,2755) K577032524659687447 · 13 rays · 7 pivot leaves
def pivots2755 : Pivots 13 where
  seeds := ![seed157, seed009, seed155, seed035, seed063, seed064, seed090, seed040, seed016, seed005, seed163, seed153, seed195]
  tree := fork 0 [(8, fork 1 [(40, fork 9 [(56, fork 2 [(30, fork 4 [(14, fork 7 [(5, fork 5 [(9, fork 6 [(11, fork 11 [(59, fork 12 [(50, leaf)])])]), (50, fork 3 [(9, fork 6 [(3, fork 11 [(63, leaf)])])])])])]), (50, fork 3 [(9, fork 4 [(34, fork 6 [(3, fork 7 [(13, fork 10 [(30, fork 11 [(63, leaf)])])])])])])])])]), (14, fork 1 [(42, fork 2 [(30, fork 7 [(5, fork 8 [(8, fork 9 [(49, fork 5 [(38, fork 6 [(11, fork 11 [(59, fork 12 [(34, leaf)])])]), (34, fork 3 [(38, fork 6 [(3, fork 11 [(63, leaf)])])])])])])])])]), (30, fork 1 [(23, fork 4 [(14, fork 7 [(5, fork 8 [(8, fork 9 [(48, fork 5 [(54, fork 6 [(11, fork 11 [(59, fork 12 [(50, leaf)])])]), (50, fork 3 [(54, fork 6 [(3, fork 11 [(63, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2755 : pivots2755.Good 1 2989061 := by decide +kernel

def rec2755 : Thirteen.Family 13 1 2989061 := certified2755.family

-- (12,2829) K613053126525583379 · 12 rays · 3 pivot leaves
def pivots2829 : Pivots 12 where
  seeds := ![seed157, seed009, seed035, seed063, seed064, seed089, seed090, seed040, seed016, seed166, seed153, seed195]
  tree := fork 3 [(49, fork 8 [(56, fork 0 [(30, fork 1 [(23, fork 5 [(35, fork 7 [(5, fork 4 [(54, fork 6 [(27, fork 10 [(59, fork 11 [(50, leaf)])])]), (50, fork 2 [(54, fork 6 [(26, fork 10 [(63, leaf)])])])])])])]), (26, fork 1 [(19, fork 2 [(27, fork 4 [(50, fork 5 [(3, fork 7 [(37, fork 9 [(30, fork 10 [(63, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2829 : pivots2829.Good 1 2987269 := by decide +kernel

def rec2829 : Thirteen.Family 12 1 2987269 := certified2829.family

-- (12,3023) K1224979171659366619 · 13 rays · 10 pivot leaves
def pivots3023 : Pivots 13 where
  seeds := ![seed010, seed003, seed022, seed063, seed113, seed090, seed040, seed046, seed016, seed005, seed123, seed031, seed056]
  tree := fork 1 [(31, fork 3 [(34, fork 5 [(18, fork 10 [(1, fork 11 [(30, fork 12 [(32, fork 2 [(8, fork 6 [(13, fork 7 [(43, fork 9 [(24, leaf)])])]), (43, fork 6 [(5, fork 8 [(8, fork 9 [(16, leaf)])])])])])])])])]), (32, fork 0 [(18, fork 3 [(2, fork 4 [(31, fork 10 [(3, fork 11 [(30, fork 2 [(8, fork 6 [(45, fork 7 [(43, fork 9 [(56, leaf)])])]), (43, fork 6 [(37, fork 8 [(8, fork 9 [(48, leaf)])])])])])])])]), (30, fork 3 [(6, fork 4 [(31, fork 5 [(18, fork 10 [(62, fork 2 [(8, fork 6 [(12, fork 7 [(43, fork 9 [(56, leaf)])])]), (43, fork 6 [(4, fork 8 [(8, fork 9 [(48, leaf)])])])])])])])]), (31, fork 3 [(34, fork 5 [(18, fork 10 [(1, fork 11 [(30, fork 2 [(8, fork 6 [(13, fork 7 [(43, fork 9 [(56, leaf)])])]), (43, fork 6 [(5, fork 8 [(8, fork 9 [(48, leaf)])])])])])])])])]), (34, fork 0 [(31, fork 5 [(2, fork 10 [(1, fork 11 [(6, fork 12 [(32, fork 2 [(8, fork 6 [(13, fork 7 [(43, fork 9 [(57, leaf)])])]), (43, fork 6 [(5, fork 8 [(8, fork 9 [(49, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3023 : pivots3023.Good 2 1677414 := by decide +kernel

def rec3023 : Thirteen.Family 13 2 1677414 := certified3023.family

-- (12,3204) K2342435366088343811 · 12 rays · 5 pivot leaves
def pivots3204 : Pivots 12 where
  seeds := ![seed157, seed009, seed035, seed169, seed063, seed064, seed210, seed090, seed040, seed095, seed016, seed031]
  tree := fork 1 [(47, fork 4 [(49, fork 11 [(62, fork 2 [(9, fork 0 [(8, fork 3 [(59, fork 6 [(50, fork 7 [(11, fork 8 [(13, fork 9 [(56, leaf)])])])])])]), (11, fork 3 [(59, fork 8 [(37, fork 0 [(26, fork 5 [(50, fork 9 [(3, fork 10 [(8, leaf)])])]), (8, fork 5 [(9, fork 6 [(26, fork 9 [(56, leaf)])])])])])]), (59, fork 7 [(11, fork 8 [(5, fork 0 [(0, fork 5 [(50, fork 9 [(7, fork 10 [(8, leaf)])])]), (8, fork 5 [(9, fork 6 [(0, fork 9 [(56, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3204 : pivots3204.Good 1 1938445 := by decide +kernel

def rec3204 : Thirteen.Family 12 1 1938445 := certified3204.family

-- (12,3248) K2450380555783504103 · 11 rays · 2 pivot leaves
def pivots3248 : Pivots 11 where
  seeds := ![seed157, seed009, seed035, seed062, seed063, seed064, seed066, seed090, seed040, seed016, seed031]
  tree := fork 0 [(0, fork 2 [(59, fork 7 [(3, fork 8 [(5, fork 9 [(56, fork 10 [(62, fork 1 [(23, fork 3 [(33, fork 4 [(17, fork 5 [(50, leaf)])])]), (17, fork 3 [(49, fork 5 [(34, fork 6 [(23, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3248 : pivots3248.Good 1 1938565 := by decide +kernel

def rec3248 : Thirteen.Family 11 1 1938565 := certified3248.family

-- (12,3249) K2450380555783569635 · 11 rays · 2 pivot leaves
def pivots3249 : Pivots 11 where
  seeds := ![seed157, seed010, seed009, seed035, seed062, seed063, seed064, seed066, seed090, seed040, seed016]
  tree := fork 0 [(0, fork 1 [(31, fork 3 [(59, fork 8 [(3, fork 9 [(5, fork 10 [(56, fork 2 [(47, fork 4 [(33, fork 5 [(42, fork 6 [(50, leaf)])])]), (42, fork 4 [(49, fork 6 [(34, fork 7 [(47, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3249 : pivots3249.Good 1 890021 := by decide +kernel

def rec3249 : Thirteen.Family 11 1 890021 := certified3249.family

-- (12,3269) K2882303838960750103 · 14 rays · 14 pivot leaves
def pivots3269 : Pivots 14 where
  seeds := ![seed157, seed009, seed155, seed035, seed169, seed063, seed064, seed210, seed090, seed040, seed095, seed016, seed005, seed163]
  tree := fork 1 [(40, fork 0 [(8, fork 12 [(56, fork 2 [(47, fork 5 [(42, fork 3 [(9, fork 4 [(59, fork 7 [(50, fork 8 [(11, fork 9 [(13, leaf)])])])]), (11, fork 4 [(59, fork 6 [(9, fork 7 [(3, fork 9 [(37, leaf)])])])]), (59, fork 6 [(9, fork 7 [(7, fork 8 [(11, fork 9 [(5, leaf)])])])])])]), (50, fork 3 [(9, fork 4 [(7, fork 5 [(34, fork 8 [(3, fork 9 [(13, fork 13 [(47, leaf)])])])])])])])])]), (42, fork 2 [(47, fork 12 [(49, fork 3 [(9, fork 0 [(8, fork 4 [(59, fork 7 [(34, fork 8 [(11, fork 9 [(13, fork 10 [(40, leaf)])])])])])]), (11, fork 4 [(59, fork 9 [(37, fork 0 [(10, fork 6 [(34, fork 10 [(3, fork 11 [(8, leaf)])])]), (8, fork 6 [(9, fork 7 [(10, fork 10 [(40, leaf)])])])])])]), (59, fork 8 [(11, fork 9 [(5, fork 0 [(14, fork 6 [(34, fork 10 [(7, fork 11 [(8, leaf)])])]), (8, fork 6 [(9, fork 7 [(14, fork 10 [(40, leaf)])])])])])])])])]), (47, fork 5 [(42, fork 12 [(48, fork 3 [(9, fork 0 [(8, fork 4 [(59, fork 7 [(50, fork 8 [(11, fork 9 [(13, fork 10 [(40, leaf)])])])])])]), (11, fork 4 [(59, fork 9 [(37, fork 0 [(26, fork 6 [(50, fork 10 [(3, fork 11 [(8, leaf)])])]), (8, fork 6 [(9, fork 7 [(26, fork 10 [(40, leaf)])])])])])]), (59, fork 8 [(11, fork 9 [(5, fork 0 [(0, fork 6 [(50, fork 10 [(7, fork 11 [(8, leaf)])])]), (8, fork 6 [(9, fork 7 [(0, fork 10 [(40, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3269 : pivots3269.Good 1 891917 := by decide +kernel

def rec3269 : Thirteen.Family 14 1 891917 := certified3269.family

-- (12,3272) K2882306037849787927 · 13 rays · 6 pivot leaves
def pivots3272 : Pivots 13 where
  seeds := ![seed157, seed009, seed035, seed169, seed063, seed064, seed210, seed089, seed090, seed040, seed095, seed016, seed166]
  tree := fork 4 [(49, fork 1 [(47, fork 7 [(35, fork 2 [(9, fork 0 [(8, fork 3 [(59, fork 6 [(50, fork 8 [(27, fork 9 [(13, fork 10 [(56, leaf)])])])])])]), (27, fork 3 [(59, fork 9 [(37, fork 0 [(26, fork 5 [(50, fork 10 [(19, fork 11 [(8, leaf)])])]), (8, fork 5 [(9, fork 6 [(26, fork 10 [(56, leaf)])])])])])]), (59, fork 8 [(27, fork 9 [(5, fork 0 [(0, fork 5 [(50, fork 10 [(7, fork 11 [(8, leaf)])])]), (8, fork 5 [(9, fork 6 [(0, fork 10 [(56, leaf)])])])])])])])]), (19, fork 0 [(26, fork 2 [(27, fork 3 [(7, fork 5 [(50, fork 7 [(3, fork 9 [(37, fork 11 [(56, fork 12 [(47, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3272 : pivots3272.Good 1 890125 := by decide +kernel

def rec3272 : Thirteen.Family 13 1 890125 := certified3272.family

-- (12,3319) K3458834882866843975 · 10 rays · 1 pivot leaves
def pivots3319 : Pivots 10 where
  seeds := ![seed157, seed156, seed007, seed023, seed009, seed035, seed063, seed064, seed090, seed040]
  tree := fork 0 [(30, fork 1 [(32, fork 2 [(39, fork 3 [(15, fork 4 [(23, fork 5 [(59, fork 6 [(49, fork 7 [(50, fork 8 [(3, fork 9 [(5, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3319 : pivots3319.Good 1 857685 := by decide +kernel

def rec3319 : Thirteen.Family 10 1 857685 := certified3319.family

-- (12,3452) K4611967500924748005 · 12 rays · 4 pivot leaves
def pivots3452 : Pivots 12 where
  seeds := ![seed157, seed010, seed009, seed155, seed035, seed063, seed064, seed090, seed040, seed016, seed005, seed163]
  tree := fork 1 [(31, fork 7 [(3, fork 4 [(9, fork 0 [(8, fork 2 [(40, fork 3 [(50, fork 5 [(34, fork 8 [(13, fork 10 [(56, fork 11 [(59, leaf)])])])])])])]), (59, fork 8 [(5, fork 0 [(0, fork 2 [(47, fork 5 [(14, fork 6 [(50, fork 9 [(8, fork 10 [(48, leaf)])])])])]), (8, fork 2 [(40, fork 3 [(0, fork 5 [(14, fork 6 [(9, fork 10 [(56, leaf)])])])])]), (14, fork 2 [(42, fork 3 [(0, fork 6 [(34, fork 9 [(8, fork 10 [(49, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3452 : pivots3452.Good 1 891941 := by decide +kernel

def rec3452 : Thirteen.Family 12 1 891941 := certified3452.family

-- (12,3600) K5188155566891208215 · 14 rays · 14 pivot leaves
def pivots3600 : Pivots 14 where
  seeds := ![seed157, seed007, seed009, seed035, seed169, seed063, seed064, seed210, seed079, seed090, seed040, seed095, seed016, seed536]
  tree := fork 1 [(26, fork 2 [(47, fork 3 [(11, fork 4 [(0, fork 5 [(10, fork 6 [(50, fork 8 [(39, fork 10 [(37, fork 11 [(3, fork 12 [(8, leaf)])])])])])])])])]), (37, fork 2 [(47, fork 3 [(11, fork 4 [(5, fork 5 [(53, fork 8 [(39, fork 0 [(26, fork 6 [(50, fork 11 [(3, fork 12 [(8, leaf)])])]), (8, fork 6 [(13, fork 7 [(26, fork 11 [(60, leaf)])])])])])])])])]), (39, fork 2 [(47, fork 5 [(49, fork 3 [(9, fork 0 [(8, fork 4 [(59, fork 7 [(50, fork 9 [(11, fork 10 [(13, fork 11 [(56, leaf)])])])])])]), (11, fork 4 [(59, fork 10 [(37, fork 0 [(26, fork 6 [(50, fork 11 [(3, fork 12 [(8, leaf)])])]), (8, fork 6 [(9, fork 7 [(26, fork 11 [(56, leaf)])])])])])]), (59, fork 9 [(11, fork 10 [(5, fork 0 [(0, fork 6 [(50, fork 11 [(7, fork 12 [(8, leaf)])])]), (8, fork 6 [(9, fork 7 [(0, fork 11 [(56, leaf)])])])])])])])])]), (47, fork 5 [(42, fork 10 [(5, fork 3 [(43, fork 8 [(39, fork 9 [(37, fork 0 [(0, fork 6 [(50, fork 11 [(23, fork 12 [(8, leaf)])])]), (8, fork 6 [(13, fork 7 [(0, fork 11 [(40, leaf)])])])])])])]), (13, fork 0 [(8, fork 7 [(50, fork 11 [(40, fork 4 [(5, fork 3 [(43, fork 8 [(39, fork 9 [(37, leaf)])])]), (43, fork 8 [(9, fork 9 [(11, fork 13 [(5, leaf)])])])])])])]), (37, fork 3 [(11, fork 4 [(5, fork 8 [(39, fork 0 [(26, fork 6 [(50, fork 11 [(3, fork 12 [(8, leaf)])])]), (8, fork 6 [(13, fork 7 [(26, fork 11 [(40, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3600 : pivots3600.Good 1 890381 := by decide +kernel

def rec3600 : Thirteen.Family 14 1 890381 := certified3600.family

-- (12,3620) K5189281492501790743 · 14 rays · 16 pivot leaves
def pivots3620 : Pivots 14 where
  seeds := ![seed157, seed009, seed035, seed169, seed062, seed063, seed064, seed210, seed066, seed471, seed090, seed040, seed095, seed016]
  tree := fork 1 [(17, fork 8 [(47, fork 0 [(0, fork 6 [(34, fork 11 [(5, fork 13 [(8, fork 2 [(59, fork 4 [(49, fork 10 [(11, fork 12 [(7, leaf)])])]), (11, fork 4 [(10, fork 9 [(59, fork 12 [(3, leaf)])])])])])])]), (8, fork 3 [(0, fork 6 [(34, fork 11 [(5, fork 2 [(59, fork 4 [(49, fork 10 [(11, fork 12 [(56, leaf)])])]), (11, fork 4 [(10, fork 9 [(59, fork 12 [(3, leaf)])])])])])]), (5, fork 6 [(29, fork 7 [(0, fork 2 [(59, fork 4 [(49, fork 10 [(11, fork 12 [(56, leaf)])])]), (11, fork 4 [(53, fork 9 [(59, fork 12 [(60, leaf)])])])])])]), (59, fork 4 [(49, fork 6 [(25, fork 7 [(0, fork 10 [(11, fork 11 [(5, fork 12 [(56, leaf)])])])])])])]), (10, fork 2 [(11, fork 3 [(0, fork 6 [(34, fork 9 [(49, fork 11 [(53, fork 12 [(3, fork 13 [(8, leaf)])])])])])])])])]), (47, fork 5 [(17, fork 0 [(0, fork 6 [(50, fork 11 [(5, fork 13 [(8, fork 2 [(59, fork 4 [(33, fork 10 [(11, fork 12 [(7, leaf)])])]), (11, fork 4 [(26, fork 9 [(59, fork 12 [(3, leaf)])])])])])])]), (8, fork 3 [(0, fork 6 [(50, fork 11 [(5, fork 2 [(59, fork 4 [(33, fork 10 [(11, fork 12 [(56, leaf)])])]), (11, fork 4 [(26, fork 9 [(59, fork 12 [(3, leaf)])])])])])]), (5, fork 6 [(13, fork 7 [(0, fork 2 [(59, fork 4 [(33, fork 10 [(11, fork 12 [(56, leaf)])])]), (11, fork 4 [(37, fork 9 [(59, fork 12 [(60, leaf)])])])])])]), (59, fork 4 [(33, fork 6 [(9, fork 7 [(0, fork 10 [(11, fork 11 [(5, fork 12 [(56, leaf)])])])])])])]), (26, fork 2 [(11, fork 3 [(0, fork 6 [(50, fork 9 [(33, fork 11 [(37, fork 12 [(3, fork 13 [(8, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3620 : pivots3620.Good 1 889997 := by decide +kernel

def rec3620 : Thirteen.Family 14 1 889997 := certified3620.family

-- (12,3622) K5189281493578416151 · 11 rays · 2 pivot leaves
def pivots3622 : Pivots 11 where
  seeds := ![seed157, seed007, seed009, seed035, seed063, seed064, seed090, seed040, seed016, seed153, seed195]
  tree := fork 0 [(30, fork 1 [(39, fork 2 [(23, fork 4 [(49, fork 7 [(5, fork 8 [(56, fork 5 [(54, fork 6 [(11, fork 9 [(59, fork 10 [(50, leaf)])])]), (50, fork 3 [(54, fork 6 [(3, fork 9 [(63, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3622 : pivots3622.Good 1 2987525 := by decide +kernel

def rec3622 : Thirteen.Family 11 1 2987525 := certified3622.family

-- (12,3635) K5206165653186153495 · 11 rays · 2 pivot leaves
def pivots3635 : Pivots 11 where
  seeds := ![seed157, seed023, seed009, seed035, seed062, seed063, seed064, seed066, seed090, seed040, seed016]
  tree := fork 0 [(0, fork 1 [(15, fork 3 [(59, fork 8 [(3, fork 9 [(5, fork 10 [(56, fork 2 [(23, fork 4 [(33, fork 5 [(17, fork 6 [(50, leaf)])])]), (17, fork 4 [(49, fork 6 [(34, fork 7 [(23, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3635 : pivots3635.Good 1 890005 := by decide +kernel

def rec3635 : Thirteen.Family 11 1 890005 := certified3635.family

-- (12,3646) K5332261959964430611 · 12 rays · 4 pivot leaves
def pivots3646 : Pivots 12 where
  seeds := ![seed157, seed053, seed007, seed023, seed009, seed035, seed169, seed063, seed064, seed040, seed153, seed177]
  tree := fork 7 [(49, fork 8 [(50, fork 9 [(60, fork 10 [(63, fork 0 [(30, fork 1 [(7, fork 2 [(24, fork 3 [(8, fork 4 [(23, fork 5 [(54, leaf)])])])])]), (8, fork 1 [(15, fork 2 [(24, fork 4 [(40, fork 5 [(11, fork 6 [(30, leaf)])])])])]), (24, fork 1 [(39, fork 3 [(8, fork 4 [(19, fork 5 [(27, fork 6 [(30, leaf)])])])])])])])]), (54, fork 0 [(30, fork 1 [(7, fork 2 [(27, fork 3 [(11, fork 4 [(23, fork 9 [(52, fork 10 [(59, fork 11 [(50, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3646 : pivots3646.Good 1 2954777 := by decide +kernel

def rec3646 : Thirteen.Family 12 1 2954777 := certified3646.family

-- (12,3838) K8074954201132826647 · 14 rays · 13 pivot leaves
def pivots3838 : Pivots 14 where
  seeds := ![seed157, seed023, seed009, seed035, seed169, seed063, seed212, seed064, seed210, seed090, seed040, seed095, seed016, seed537]
  tree := fork 1 [(9, fork 0 [(24, fork 2 [(47, fork 4 [(59, fork 5 [(25, fork 6 [(15, fork 8 [(50, fork 9 [(27, fork 10 [(13, fork 11 [(56, leaf)])])])])])])])])]), (13, fork 0 [(24, fork 2 [(47, fork 3 [(9, fork 4 [(5, fork 5 [(29, fork 6 [(15, fork 8 [(50, fork 9 [(37, fork 11 [(56, leaf)])])])])])])])])]), (15, fork 2 [(47, fork 5 [(49, fork 3 [(9, fork 0 [(24, fork 4 [(59, fork 8 [(50, fork 9 [(27, fork 10 [(13, fork 11 [(56, leaf)])])])])])]), (27, fork 4 [(59, fork 10 [(37, fork 0 [(26, fork 7 [(50, fork 11 [(3, fork 12 [(24, leaf)])])]), (24, fork 7 [(9, fork 8 [(26, fork 11 [(56, leaf)])])])])])]), (59, fork 9 [(27, fork 10 [(5, fork 0 [(0, fork 7 [(50, fork 11 [(7, fork 12 [(24, leaf)])])]), (24, fork 7 [(9, fork 8 [(0, fork 11 [(56, leaf)])])])])])])])])]), (47, fork 5 [(17, fork 6 [(15, fork 3 [(9, fork 0 [(24, fork 4 [(59, fork 8 [(50, fork 9 [(27, fork 10 [(13, fork 11 [(56, leaf)])])])])])]), (27, fork 4 [(59, fork 10 [(37, fork 0 [(26, fork 7 [(50, fork 11 [(19, fork 12 [(24, leaf)])])]), (24, fork 7 [(9, fork 8 [(26, fork 11 [(56, leaf)])])])])])]), (59, fork 9 [(27, fork 10 [(5, fork 0 [(16, fork 7 [(50, fork 11 [(23, fork 12 [(24, leaf)])])]), (24, fork 7 [(9, fork 8 [(16, fork 11 [(56, leaf)])])])])])])]), (26, fork 3 [(27, fork 4 [(16, fork 7 [(50, fork 10 [(37, fork 11 [(19, fork 12 [(24, fork 13 [(15, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3838 : pivots3838.Good 1 889885 := by decide +kernel

def rec3838 : Thirteen.Family 14 1 889885 := certified3838.family

end QubitSettings.Seven.Census.Deletion.Ten.Rays
