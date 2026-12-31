import QubitMeasurements.Seven.TenRays

/-! Exact native ten-deletion families for the weighted comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Rays

open Thirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh684 : Thirteen.Fits 7719354827814063488683514080289576085321228379497192936086521152516627890176 82529335956862284620579653 ∧ Thirteen.Supports 7719354827814063488683514080289576085321228379497192936086521152516627890176 17361376567555522560 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed684 : Seed := ⟨_, _, _, fresh684.1, fresh684.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh687 : Thirteen.Fits 7779428084545312939086378807301656811391730057476550439871845199042964361472 82453501320199145593713478 ∧ Thirteen.Supports 7779428084545312939086378807301656811391730057476550439871845199042964361472 17523558982276362252 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed687 : Seed := ⟨_, _, _, fresh687.1, fresh687.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh689 : Thirteen.Fits 7779428086349608792899810734098531137011025846021249988162218291810533380352 82453778021077745736565558 ∧ Thirteen.Supports 7779428086349608792899810734098531137011025846021249988162218291810533380352 17578446754082196492 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed689 : Seed := ⟨_, _, _, fresh689.1, fresh689.2⟩

-- (12,1956) K11544911016956929 · 16 rays · 27 pivot leaves
def pivots1956 : Pivots 16 where
  seeds := ![seed010, seed022, seed063, seed089, seed044, seed090, seed040, seed046, seed016, seed005, seed031, seed057, seed069, seed684, seed687, seed689]
  tree := fork 3 [(2, fork 0 [(18, fork 4 [(34, fork 10 [(6, fork 11 [(3, fork 13 [(63, fork 1 [(8, fork 6 [(45, fork 7 [(10, fork 9 [(57, leaf)])])]), (10, fork 6 [(37, fork 8 [(8, fork 9 [(49, leaf)])])])])])])])])]), (3, fork 0 [(18, fork 4 [(35, fork 1 [(8, fork 7 [(11, fork 9 [(56, fork 2 [(2, fork 6 [(45, fork 10 [(6, fork 13 [(63, leaf)])])]), (6, fork 6 [(44, fork 12 [(2, fork 13 [(62, leaf)])])])])])]), (11, fork 8 [(8, fork 9 [(48, fork 2 [(2, fork 6 [(37, fork 10 [(6, fork 13 [(63, leaf)])])]), (6, fork 6 [(36, fork 12 [(2, fork 13 [(62, leaf)])])])])])])])])]), (10, fork 0 [(18, fork 4 [(42, fork 6 [(37, fork 8 [(8, fork 9 [(49, fork 10 [(6, fork 11 [(11, fork 13 [(55, fork 14 [(2, leaf)])])])])])])])])]), (11, fork 0 [(18, fork 4 [(43, fork 8 [(8, fork 9 [(48, fork 14 [(3, fork 2 [(10, fork 6 [(37, fork 10 [(6, fork 13 [(55, leaf)])])]), (6, fork 6 [(36, fork 12 [(10, fork 13 [(54, leaf)])])])])])])])])]), (34, fork 10 [(6, fork 11 [(35, fork 1 [(8, fork 6 [(13, fork 7 [(42, fork 5 [(2, fork 0 [(18, fork 9 [(57, fork 13 [(63, leaf)])])]), (18, fork 9 [(25, fork 13 [(31, fork 15 [(2, leaf)])])])])])]), (42, fork 6 [(5, fork 8 [(8, fork 5 [(2, fork 0 [(18, fork 9 [(49, fork 13 [(63, leaf)])])]), (18, fork 9 [(17, fork 13 [(31, fork 15 [(2, leaf)])])])])])])])])]), (35, fork 1 [(8, fork 7 [(43, fork 2 [(6, fork 6 [(12, fork 12 [(34, fork 5 [(3, fork 0 [(18, fork 9 [(56, fork 13 [(62, leaf)])])]), (18, fork 9 [(24, fork 13 [(30, fork 15 [(3, leaf)])])])])])]), (34, fork 6 [(13, fork 10 [(6, fork 5 [(3, fork 0 [(18, fork 9 [(56, fork 13 [(63, leaf)])])]), (18, fork 9 [(24, fork 13 [(31, fork 15 [(3, leaf)])])])])])])])]), (43, fork 8 [(8, fork 2 [(6, fork 6 [(4, fork 12 [(34, fork 5 [(3, fork 0 [(18, fork 9 [(48, fork 13 [(62, leaf)])])]), (18, fork 9 [(16, fork 13 [(30, fork 15 [(3, leaf)])])])])])]), (34, fork 6 [(5, fork 10 [(6, fork 5 [(3, fork 0 [(18, fork 9 [(48, fork 13 [(63, leaf)])])]), (18, fork 9 [(16, fork 13 [(31, fork 15 [(3, leaf)])])])])])])])])]), (42, fork 6 [(5, fork 8 [(8, fork 10 [(6, fork 11 [(43, fork 14 [(34, fork 5 [(10, fork 0 [(18, fork 9 [(49, fork 13 [(55, leaf)])])]), (18, fork 9 [(17, fork 13 [(23, fork 15 [(10, leaf)])])])])])])])])]), (43, fork 8 [(8, fork 14 [(35, fork 2 [(6, fork 6 [(4, fork 12 [(42, fork 5 [(11, fork 0 [(18, fork 9 [(48, fork 13 [(54, leaf)])])]), (18, fork 9 [(16, fork 13 [(22, fork 15 [(11, leaf)])])])])])]), (42, fork 6 [(5, fork 10 [(6, fork 5 [(11, fork 0 [(18, fork 9 [(48, fork 13 [(55, leaf)])])]), (18, fork 9 [(16, fork 13 [(23, fork 15 [(11, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1956 : pivots1956.Good 2 3774756 := by decide +kernel

def rec1956 : Thirteen.Family 16 2 3774756 := certified1956.family

end QubitSettings.Seven.Census.Deletion.Ten.Rays
