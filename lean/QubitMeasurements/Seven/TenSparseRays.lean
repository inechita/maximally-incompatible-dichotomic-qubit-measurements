import QubitMeasurements.Seven.TenRaysBase

/-! Exact native ten-deletion families for the selected comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.NewRays

open Thirteen Rays

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh472 : Thirteen.Fits 28381302120701880801986559820606273211330058261696218397172257296833778433 62057564731127734381794647 ∧ Thirteen.Supports 28381302120701880801986559820606273211330058261696218397172257296833778433 3117127371515548925 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed472 : Seed := ⟨_, _, _, fresh472.1, fresh472.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh473 : Thirteen.Fits 28381302120701881220460008748951548311656171409803762704292908612349727489 62057564730846327856186712 ∧ Thirteen.Supports 28381302120701881220460008748951548311656171409803762704292908612349727489 3117335179432026077 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed473 : Seed := ⟨_, _, _, fresh473.1, fresh473.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh474 : Thirteen.Fits 28381302120701881220460008748951548311744095655456064154288726241583497729 62057564730847358649320792 ∧ Thirteen.Supports 28381302120701881220460008748951548311744095655456064154288726241583497729 3117335180037584885 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed474 : Seed := ⟨_, _, _, fresh474.1, fresh474.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh535 : Thirteen.Fits 58417702228927808775146019524943626586735403653687550556030111902787113729 61982006867401884483929432 ∧ Thirteen.Supports 58417702228927808775146019524943626586735403653687550556030111902787113729 4283612590016626685 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed535 : Seed := ⟨_, _, _, fresh535.1, fresh535.2⟩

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

-- (12,443) K331031314955 · 21 rays · 60 pivot leaves
def part443_0 : Thirteen.Plan 21 9 :=
  fork 2 [(16, fork 1 [(47, fork 5 [(43, fork 7 [(42, fork 10 [(24, fork 11 [(0, fork 14 [(26, fork 15 [(28, fork 16 [(40, leaf)])])])])])])])]), (24, fork 5 [(9, fork 1 [(13, fork 6 [(28, fork 7 [(29, fork 4 [(47, fork 11 [(15, fork 14 [(26, fork 16 [(40, leaf)])])]), (40, fork 9 [(47, fork 11 [(56, fork 14 [(60, leaf)])])])])])]), (15, fork 4 [(47, fork 6 [(0, fork 7 [(34, fork 14 [(26, fork 15 [(13, fork 16 [(56, leaf)])])])])])]), (47, fork 6 [(16, fork 7 [(42, fork 11 [(15, fork 14 [(26, fork 15 [(13, fork 16 [(40, leaf)])])])])])])])]), (26, fork 5 [(11, fork 10 [(24, fork 1 [(13, fork 4 [(47, fork 6 [(28, fork 7 [(53, fork 11 [(15, fork 16 [(60, leaf)])])])])]), (15, fork 4 [(47, fork 6 [(0, fork 7 [(10, fork 15 [(13, fork 16 [(3, leaf)])])])])]), (47, fork 6 [(16, fork 7 [(42, fork 11 [(15, fork 15 [(13, fork 16 [(40, leaf)])])])])])])])]), (47, fork 7 [(42, fork 11 [(15, fork 15 [(13, fork 16 [(40, fork 6 [(16, fork 5 [(43, fork 10 [(24, fork 14 [(26, leaf)])])]), (43, fork 10 [(9, fork 14 [(11, fork 19 [(16, leaf)])])])])])])])])]

def part443_1 : Thirteen.Plan 21 9 :=
  fork 8 [(0, fork 14 [(26, fork 16 [(23, fork 1 [(5, fork 3 [(47, fork 5 [(20, fork 7 [(21, fork 10 [(39, fork 17 [(28, leaf)])])])])]), (39, fork 3 [(47, fork 5 [(54, fork 7 [(17, fork 15 [(5, fork 17 [(24, leaf)])])])])]), (47, fork 5 [(43, fork 7 [(42, fork 10 [(39, fork 15 [(5, fork 17 [(8, leaf)])])])])])])])]), (8, fork 1 [(47, fork 5 [(43, fork 7 [(42, fork 10 [(24, fork 11 [(0, fork 14 [(26, fork 15 [(28, fork 16 [(40, leaf)])])])])])])])]), (26, fork 16 [(19, fork 5 [(43, fork 1 [(47, fork 7 [(42, fork 10 [(27, fork 11 [(0, fork 15 [(52, fork 17 [(8, leaf)])])])])])]), (27, fork 7 [(17, fork 17 [(24, fork 3 [(43, fork 1 [(47, fork 11 [(0, fork 15 [(52, leaf)])])]), (47, fork 11 [(39, fork 15 [(37, fork 20 [(43, leaf)])])])])])]), (52, fork 1 [(37, fork 3 [(43, fork 7 [(21, fork 10 [(27, fork 11 [(0, fork 17 [(28, leaf)])])])])])])])]), (42, fork 1 [(47, fork 5 [(43, fork 10 [(17, fork 15 [(21, fork 11 [(0, fork 14 [(26, fork 16 [(23, fork 17 [(8, leaf)])])]), (23, fork 14 [(19, fork 17 [(40, fork 18 [(0, leaf)])])])])])])])])]

def part443_2 : Thirteen.Plan 21 9 :=
  fork 5 [(9, fork 8 [(8, fork 1 [(13, fork 6 [(28, fork 7 [(29, fork 4 [(47, fork 11 [(39, fork 14 [(27, fork 16 [(40, leaf)])])]), (40, fork 9 [(47, fork 11 [(56, fork 14 [(60, leaf)])])])])])]), (39, fork 4 [(47, fork 6 [(54, fork 7 [(25, fork 14 [(27, fork 15 [(13, fork 16 [(56, leaf)])])])])])]), (47, fork 6 [(16, fork 7 [(17, fork 11 [(39, fork 14 [(27, fork 15 [(13, fork 16 [(40, leaf)])])])])])])])]), (25, fork 1 [(39, fork 3 [(9, fork 4 [(17, fork 6 [(54, fork 8 [(34, fork 14 [(27, fork 15 [(29, fork 16 [(56, leaf)])])])])])])])]), (27, fork 8 [(26, fork 6 [(54, fork 1 [(39, fork 3 [(9, fork 4 [(16, fork 7 [(25, fork 15 [(28, fork 16 [(56, leaf)])])])])])]), (16, fork 7 [(17, fork 16 [(19, fork 3 [(9, fork 1 [(47, fork 11 [(54, fork 15 [(28, leaf)])])]), (47, fork 11 [(39, fork 15 [(37, fork 20 [(9, leaf)])])])])])]), (28, fork 1 [(37, fork 3 [(9, fork 4 [(16, fork 7 [(29, fork 11 [(54, fork 16 [(60, leaf)])])])])])])])]), (54, fork 1 [(39, fork 3 [(9, fork 4 [(16, fork 7 [(25, fork 8 [(0, fork 14 [(27, fork 15 [(28, fork 16 [(56, leaf)])])])])])])])])]

def part443_3 : Thirteen.Plan 21 9 :=
  fork 6 [(0, fork 4 [(16, fork 16 [(3, fork 1 [(37, fork 3 [(15, fork 5 [(52, fork 7 [(53, fork 10 [(39, fork 17 [(28, leaf)])])])])]), (39, fork 3 [(15, fork 5 [(27, fork 7 [(34, fork 15 [(37, fork 17 [(24, leaf)])])])])]), (15, fork 5 [(11, fork 7 [(10, fork 10 [(39, fork 15 [(37, fork 17 [(8, leaf)])])])])])])])]), (16, fork 16 [(19, fork 5 [(11, fork 1 [(47, fork 7 [(42, fork 10 [(27, fork 11 [(0, fork 15 [(52, fork 17 [(8, leaf)])])])])])]), (27, fork 7 [(17, fork 17 [(24, fork 3 [(11, fork 1 [(47, fork 11 [(0, fork 15 [(52, leaf)])])]), (47, fork 11 [(39, fork 15 [(37, fork 20 [(11, leaf)])])])])])]), (52, fork 1 [(37, fork 3 [(11, fork 7 [(53, fork 10 [(27, fork 11 [(0, fork 17 [(28, leaf)])])])])])])])]), (28, fork 1 [(37, fork 3 [(8, fork 4 [(16, fork 5 [(52, fork 7 [(53, fork 10 [(24, fork 11 [(0, fork 16 [(60, leaf)])])])])])])])]), (52, fork 1 [(37, fork 3 [(11, fork 7 [(53, fork 10 [(27, fork 4 [(16, fork 11 [(0, fork 16 [(19, fork 17 [(28, leaf)])])]), (19, fork 11 [(3, fork 13 [(16, fork 17 [(60, leaf)])])])])])])])])]

def part443_4 : Thirteen.Plan 21 9 :=
  fork 2 [(16, fork 7 [(21, fork 10 [(24, fork 1 [(5, fork 3 [(13, fork 5 [(20, fork 8 [(0, fork 14 [(37, fork 16 [(23, leaf)])])])])]), (13, fork 5 [(43, fork 8 [(8, fork 11 [(5, fork 14 [(37, fork 16 [(40, leaf)])])])])]), (37, fork 3 [(13, fork 5 [(52, fork 8 [(26, fork 11 [(5, fork 16 [(60, leaf)])])])])])])])]), (24, fork 7 [(29, fork 1 [(5, fork 3 [(13, fork 4 [(16, fork 5 [(54, fork 8 [(0, fork 14 [(37, fork 16 [(56, leaf)])])])])])]), (13, fork 5 [(9, fork 8 [(8, fork 4 [(16, fork 11 [(5, fork 14 [(37, fork 16 [(40, leaf)])])]), (40, fork 9 [(16, fork 11 [(56, fork 14 [(60, leaf)])])])])])]), (37, fork 3 [(13, fork 4 [(16, fork 5 [(52, fork 8 [(26, fork 11 [(5, fork 16 [(60, leaf)])])])])])])])]), (26, fork 1 [(37, fork 3 [(8, fork 4 [(16, fork 5 [(52, fork 7 [(53, fork 10 [(24, fork 11 [(0, fork 16 [(60, leaf)])])])])])])])]), (37, fork 3 [(13, fork 5 [(52, fork 11 [(5, fork 16 [(60, fork 4 [(16, fork 7 [(21, fork 8 [(26, fork 10 [(24, leaf)])])]), (21, fork 8 [(53, fork 10 [(29, fork 12 [(16, leaf)])])])])])])])])]

def pivots443 : Pivots 21 where
  seeds := ![seed157, seed053, seed007, seed023, seed009, seed035, seed169, seed063, seed212, seed218, seed079, seed472, seed473, seed474, seed090, seed040, seed095, seed016, seed535, seed536, seed537]
  tree := fork 0 [(0, fork 1 [(5, fork 3 [(15, fork 17 [(28, fork 2 [(16, fork 5 [(20, fork 7 [(21, fork 10 [(39, fork 14 [(26, fork 16 [(23, leaf)])])])])]), (39, fork 4 [(16, fork 5 [(54, fork 7 [(34, fork 14 [(26, fork 16 [(7, leaf)])])])])]), (26, fork 4 [(16, fork 5 [(52, fork 7 [(53, fork 10 [(39, fork 16 [(3, leaf)])])])])])])])]), (7, fork 2 [(39, fork 3 [(15, fork 4 [(23, fork 5 [(54, fork 7 [(34, fork 14 [(3, fork 15 [(5, fork 17 [(56, leaf)])])])])])])])]), (15, fork 15 [(5, fork 17 [(8, fork 2 [(16, fork 5 [(43, fork 7 [(42, fork 10 [(39, fork 14 [(26, fork 16 [(23, leaf)])])])])]), (39, fork 4 [(16, fork 5 [(54, fork 7 [(34, fork 14 [(26, fork 16 [(7, leaf)])])])])]), (26, fork 4 [(16, fork 5 [(11, fork 7 [(10, fork 10 [(39, fork 16 [(3, leaf)])])])])])])])]), (39, fork 3 [(15, fork 4 [(16, fork 5 [(54, fork 7 [(34, fork 14 [(26, fork 15 [(5, fork 16 [(7, fork 17 [(24, leaf)])])])])])])])])]), (8, part443_0), (10, fork 1 [(15, fork 2 [(26, fork 4 [(42, fork 5 [(11, fork 6 [(0, fork 10 [(34, fork 15 [(53, fork 16 [(3, fork 17 [(8, leaf)])])])])])])])])]), (16, part443_1), (20, fork 1 [(5, fork 2 [(16, fork 3 [(43, fork 7 [(21, fork 8 [(0, fork 10 [(54, fork 14 [(52, fork 16 [(23, fork 17 [(28, leaf)])])])])])])])])]), (24, part443_2), (26, part443_3), (28, part443_4)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 37900000 in
theorem certified443 : pivots443.Good 2 857629 := by decide +kernel

def rec443 : Thirteen.Family 21 2 857629 := certified443.family

end QubitSettings.Seven.Census.Deletion.Ten.NewRays
