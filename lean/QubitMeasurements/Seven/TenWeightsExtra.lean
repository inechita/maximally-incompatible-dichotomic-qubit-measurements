import QubitMeasurements.Seven.TenWeightsMore

/-! Exact native ten-deletion families for the weighted comparison. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Rays

open Thirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh319 : Thirteen.Fits 110859300721134897787290428228348792175965426099165215124300882286674177 81320411281179484549760342 ∧ Thirteen.Supports 110859300721134897787290428228348792175965426099165215124300882286674177 723478996021474805 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed319 : Seed := ⟨_, _, _, fresh319.1, fresh319.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh672 : Thirteen.Fits 7323692374179820558229326913840880353899111059926736412333310692763764850944 63115687336513064320316728 ∧ Thirteen.Supports 7323692374179820558229326913840880353899111059926736412333310692763764850944 13417067655517437556 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed672 : Seed := ⟨_, _, _, fresh672.1, fresh672.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh674 : Thirteen.Fits 7323692832491920504584647809692657928905755821573400829170393701118510104832 63190950057118805444015158 ∧ Thirteen.Supports 7323692832491920504584647809692657928905755821573400829170393701118510104832 13484545989578859076 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed674 : Seed := ⟨_, _, _, fresh674.1, fresh674.2⟩

-- (12,440) K318129705287 · 13 rays · 7 pivot leaves
def pivots440 : Pivots 13 where
  seeds := ![seed157, seed053, seed007, seed023, seed009, seed035, seed169, seed062, seed063, seed064, seed066, seed040, seed083]
  tree := fork 0 [(0, fork 1 [(7, fork 5 [(59, fork 2 [(17, fork 3 [(42, fork 7 [(49, fork 9 [(34, fork 10 [(23, fork 11 [(21, fork 12 [(24, leaf)])])])])])]), (24, fork 3 [(8, fork 11 [(60, fork 4 [(23, fork 7 [(33, fork 8 [(17, fork 9 [(50, leaf)])])]), (17, fork 7 [(49, fork 9 [(34, fork 10 [(23, leaf)])])])])])])])])]), (8, fork 1 [(15, fork 2 [(24, fork 5 [(11, fork 6 [(0, fork 11 [(60, fork 4 [(40, fork 7 [(33, fork 8 [(42, fork 9 [(50, leaf)])])]), (42, fork 7 [(49, fork 9 [(34, fork 10 [(40, leaf)])])])])])])])])]), (24, fork 1 [(39, fork 3 [(8, fork 5 [(27, fork 6 [(0, fork 11 [(60, fork 4 [(19, fork 7 [(33, fork 8 [(17, fork 9 [(50, leaf)])])]), (17, fork 7 [(49, fork 9 [(34, fork 10 [(19, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified440 : pivots440.Good 1 857753 := by decide +kernel

def rec440 : Thirteen.Family 13 1 857753 := certified440.family

-- (12,1109) K140749299813895 · 14 rays · 8 pivot leaves
def pivots1109 : Pivots 14 where
  seeds := ![seed157, seed156, seed007, seed023, seed009, seed035, seed062, seed063, seed064, seed066, seed040, seed043, seed165, seed083]
  tree := fork 10 [(5, fork 0 [(28, fork 1 [(32, fork 2 [(39, fork 3 [(15, fork 5 [(59, fork 4 [(23, fork 6 [(33, fork 7 [(21, fork 8 [(50, leaf)])])]), (21, fork 6 [(49, fork 8 [(29, fork 9 [(23, leaf)])])])])])])])])]), (21, fork 2 [(17, fork 5 [(59, fork 6 [(49, fork 9 [(23, fork 0 [(0, fork 3 [(42, fork 8 [(34, fork 11 [(32, fork 13 [(28, leaf)])])])]), (28, fork 1 [(0, fork 3 [(15, fork 8 [(29, fork 11 [(5, leaf)])])])])])])])])]), (28, fork 1 [(0, fork 2 [(24, fork 3 [(15, fork 5 [(59, fork 11 [(5, fork 4 [(23, fork 6 [(30, fork 7 [(21, fork 8 [(50, leaf)])])]), (21, fork 6 [(49, fork 8 [(29, fork 9 [(23, leaf)])])])])])])])])]), (29, fork 1 [(34, fork 3 [(15, fork 6 [(49, fork 9 [(50, fork 0 [(28, fork 2 [(24, fork 4 [(21, fork 5 [(59, fork 11 [(5, leaf)])])])]), (24, fork 4 [(17, fork 5 [(25, fork 11 [(39, fork 12 [(28, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1109 : pivots1109.Good 1 857809 := by decide +kernel

def rec1109 : Thirteen.Family 14 1 857809 := certified1109.family

-- (12,1139) K140950139642401 · 12 rays · 3 pivot leaves
def pivots1139 : Pivots 12 where
  seeds := ![seed157, seed010, seed009, seed035, seed063, seed064, seed089, seed044, seed090, seed040, seed016, seed166]
  tree := fork 4 [(49, fork 5 [(50, fork 10 [(56, fork 0 [(0, fork 2 [(47, fork 3 [(59, fork 1 [(31, fork 6 [(35, fork 8 [(26, fork 9 [(5, leaf)])])]), (26, fork 6 [(3, fork 7 [(31, fork 9 [(37, leaf)])])])])])]), (26, fork 2 [(19, fork 3 [(27, fork 6 [(3, fork 7 [(31, fork 9 [(37, fork 11 [(0, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1139 : pivots1139.Good 1 890149 := by decide +kernel

def rec1139 : Thirteen.Family 12 1 890149 := certified1139.family

-- (12,1230) K175933671869959 · 15 rays · 10 pivot leaves
def pivots1230 : Pivots 15 where
  seeds := ![seed157, seed007, seed023, seed009, seed035, seed062, seed063, seed064, seed066, seed040, seed083, seed153, seed073, seed177, seed672]
  tree := fork 1 [(17, fork 2 [(42, fork 5 [(49, fork 7 [(34, fork 8 [(23, fork 9 [(21, fork 0 [(0, fork 4 [(59, fork 10 [(24, fork 12 [(63, leaf)])])]), (24, fork 4 [(27, fork 11 [(0, fork 12 [(39, leaf)])])])])])])])])]), (24, fork 2 [(8, fork 9 [(28, fork 11 [(0, fork 3 [(17, fork 4 [(27, fork 5 [(49, fork 7 [(34, fork 8 [(23, fork 12 [(39, leaf)])])])])]), (23, fork 5 [(30, fork 4 [(27, fork 6 [(17, fork 7 [(54, fork 12 [(39, leaf)])])]), (54, fork 6 [(34, fork 12 [(50, fork 14 [(27, leaf)])])])])])])])])]), (27, fork 2 [(11, fork 9 [(52, fork 11 [(59, fork 0 [(24, fork 12 [(39, fork 3 [(23, fork 5 [(30, fork 6 [(17, fork 7 [(54, leaf)])])]), (17, fork 5 [(49, fork 7 [(34, fork 8 [(23, leaf)])])])])]), (30, fork 3 [(23, fork 6 [(49, fork 7 [(54, fork 12 [(33, fork 13 [(24, leaf)])])])])])])])])]), (39, fork 0 [(24, fork 2 [(15, fork 4 [(27, fork 9 [(5, fork 11 [(63, fork 3 [(23, fork 5 [(33, fork 6 [(17, fork 7 [(50, leaf)])])]), (17, fork 5 [(49, fork 7 [(34, fork 8 [(23, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1230 : pivots1230.Good 1 2954897 := by decide +kernel

def rec1230 : Thirteen.Family 15 1 2954897 := certified1230.family

-- (12,1607) K1125960053174567 · 15 rays · 11 pivot leaves
def pivots1607 : Pivots 15 where
  seeds := ![seed157, seed006, seed007, seed023, seed009, seed032, seed035, seed136, seed063, seed064, seed050, seed040, seed167, seed164, seed166]
  tree := fork 0 [(0, fork 1 [(35, fork 2 [(26, fork 4 [(23, fork 3 [(15, fork 5 [(51, fork 6 [(11, fork 8 [(10, fork 9 [(50, fork 11 [(5, leaf)])])])])]), (10, fork 5 [(49, fork 6 [(11, fork 9 [(2, fork 10 [(15, fork 11 [(53, leaf)])])])])]), (11, fork 5 [(59, fork 8 [(10, fork 9 [(54, fork 10 [(15, fork 11 [(52, leaf)])])])])])])])])]), (2, fork 1 [(34, fork 2 [(26, fork 3 [(10, fork 4 [(23, fork 5 [(49, fork 6 [(54, fork 7 [(0, fork 10 [(50, fork 11 [(53, leaf)])])])])])])])])]), (10, fork 5 [(49, fork 6 [(11, fork 10 [(15, fork 11 [(53, fork 2 [(26, fork 1 [(39, fork 4 [(23, fork 7 [(0, fork 9 [(2, leaf)])])])]), (39, fork 4 [(42, fork 7 [(35, fork 9 [(34, fork 13 [(26, leaf)])])])])])])])])]), (26, fork 1 [(39, fork 3 [(10, fork 4 [(23, fork 5 [(49, fork 6 [(11, fork 7 [(0, fork 9 [(2, fork 10 [(15, fork 11 [(53, leaf)])])])])])])]), (11, fork 4 [(23, fork 5 [(27, fork 9 [(54, fork 7 [(0, fork 8 [(10, fork 10 [(15, fork 11 [(52, leaf)])])]), (52, fork 8 [(53, fork 10 [(37, fork 12 [(0, leaf)])])])])])])]), (15, fork 9 [(50, fork 11 [(37, fork 4 [(23, fork 5 [(19, fork 6 [(11, fork 7 [(0, fork 8 [(10, leaf)])])])]), (19, fork 6 [(27, fork 7 [(51, fork 8 [(49, fork 14 [(23, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1607 : pivots1607.Good 1 866065 := by decide +kernel

def rec1607 : Thirteen.Family 15 1 866065 := certified1607.family

-- (12,1866) K5348033148504647 · 12 rays · 4 pivot leaves
def pivots1866 : Pivots 12 where
  seeds := ![seed228, seed157, seed053, seed007, seed023, seed009, seed035, seed169, seed063, seed064, seed244, seed040]
  tree := fork 9 [(50, fork 11 [(60, fork 0 [(1, fork 8 [(49, fork 1 [(30, fork 2 [(7, fork 3 [(26, fork 4 [(8, fork 5 [(23, fork 6 [(59, leaf)])])])])]), (8, fork 2 [(15, fork 3 [(26, fork 5 [(40, fork 6 [(11, fork 7 [(30, leaf)])])])])]), (26, fork 2 [(39, fork 4 [(8, fork 5 [(19, fork 6 [(27, fork 7 [(30, leaf)])])])])])])]), (8, fork 2 [(15, fork 3 [(26, fork 5 [(40, fork 6 [(11, fork 7 [(30, fork 8 [(10, fork 10 [(1, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified1866 : pivots1866.Good 1 857627 := by decide +kernel

def rec1866 : Thirteen.Family 12 1 857627 := certified1866.family

-- (12,2090) K36028808830141671 · 13 rays · 5 pivot leaves
def pivots2090 : Pivots 13 where
  seeds := ![seed157, seed009, seed155, seed035, seed063, seed064, seed090, seed040, seed016, seed005, seed163, seed031, seed098]
  tree := fork 3 [(9, fork 0 [(8, fork 1 [(40, fork 2 [(50, fork 4 [(34, fork 6 [(3, fork 7 [(13, fork 9 [(56, fork 10 [(59, fork 11 [(62, leaf)])])])])])])])])]), (59, fork 7 [(5, fork 6 [(3, fork 11 [(62, fork 0 [(0, fork 1 [(23, fork 4 [(10, fork 5 [(50, fork 8 [(8, fork 9 [(48, leaf)])])])])]), (8, fork 1 [(40, fork 2 [(0, fork 4 [(10, fork 5 [(9, fork 9 [(56, leaf)])])])])]), (10, fork 1 [(42, fork 2 [(0, fork 5 [(34, fork 8 [(8, fork 9 [(49, leaf)])])])])])])]), (10, fork 1 [(42, fork 2 [(0, fork 5 [(34, fork 8 [(8, fork 9 [(49, fork 11 [(14, fork 12 [(3, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2090 : pivots2090.Good 1 1940485 := by decide +kernel

def rec2090 : Thirteen.Family 13 1 1940485 := certified2090.family

-- (12,2430) K144115325531914983 · 12 rays · 4 pivot leaves
def pivots2430 : Pivots 12 where
  seeds := ![seed157, seed007, seed009, seed032, seed035, seed063, seed064, seed088, seed090, seed040, seed016, seed164]
  tree := fork 1 [(39, fork 10 [(56, fork 0 [(0, fork 9 [(5, fork 2 [(23, fork 3 [(51, fork 4 [(43, fork 5 [(42, fork 6 [(50, fork 8 [(3, leaf)])])])])]), (43, fork 3 [(59, fork 5 [(42, fork 6 [(54, fork 7 [(23, fork 8 [(11, leaf)])])])])]), (42, fork 3 [(49, fork 4 [(43, fork 6 [(34, fork 7 [(23, fork 8 [(10, leaf)])])])])])])]), (10, fork 2 [(42, fork 3 [(49, fork 4 [(11, fork 6 [(34, fork 7 [(3, fork 9 [(53, fork 11 [(0, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2430 : pivots2430.Good 1 898565 := by decide +kernel

def rec2430 : Thirteen.Family 12 1 898565 := certified2430.family

-- (12,2551) K288441499564212455 · 14 rays · 9 pivot leaves
def pivots2551 : Pivots 14 where
  seeds := ![seed157, seed007, seed023, seed009, seed032, seed035, seed063, seed064, seed088, seed050, seed090, seed040, seed164, seed207]
  tree := fork 1 [(39, fork 4 [(49, fork 7 [(34, fork 0 [(0, fork 5 [(59, fork 2 [(15, fork 3 [(42, fork 8 [(51, fork 10 [(10, fork 11 [(5, leaf)])])])]), (10, fork 3 [(42, fork 8 [(3, fork 9 [(15, fork 11 [(53, leaf)])])])]), (42, fork 8 [(23, fork 9 [(15, fork 10 [(10, fork 11 [(21, leaf)])])])])])]), (10, fork 3 [(42, fork 5 [(11, fork 8 [(3, fork 9 [(15, fork 11 [(53, fork 12 [(0, leaf)])])])])])])])]), (51, fork 0 [(0, fork 2 [(15, fork 3 [(23, fork 5 [(59, fork 6 [(49, fork 7 [(50, fork 10 [(3, fork 11 [(5, leaf)])])])])])])])]), (59, fork 7 [(54, fork 0 [(0, fork 6 [(49, fork 2 [(15, fork 3 [(43, fork 8 [(51, fork 10 [(11, fork 11 [(5, leaf)])])])]), (11, fork 3 [(43, fork 8 [(3, fork 9 [(15, fork 11 [(52, leaf)])])])]), (43, fork 8 [(23, fork 9 [(15, fork 10 [(11, fork 11 [(20, leaf)])])])])])]), (20, fork 2 [(43, fork 6 [(21, fork 8 [(23, fork 9 [(5, fork 10 [(52, fork 13 [(0, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2551 : pivots2551.Good 1 865813 := by decide +kernel

def rec2551 : Thirteen.Family 14 1 865813 := certified2551.family

-- (12,2697) K576531121115632663 · 13 rays · 6 pivot leaves
def pivots2697 : Pivots 13 where
  seeds := ![seed157, seed156, seed007, seed023, seed009, seed032, seed035, seed135, seed063, seed064, seed050, seed040, seed164]
  tree := fork 2 [(39, fork 0 [(10, fork 4 [(42, fork 5 [(49, fork 6 [(11, fork 7 [(32, fork 9 [(34, fork 10 [(15, fork 11 [(53, fork 12 [(30, leaf)])])])])])])])]), (30, fork 4 [(23, fork 3 [(10, fork 5 [(49, fork 6 [(11, fork 7 [(32, fork 9 [(34, fork 10 [(15, fork 11 [(53, leaf)])])])])])]), (11, fork 9 [(54, fork 10 [(15, fork 1 [(32, fork 5 [(59, fork 8 [(10, fork 11 [(52, leaf)])])]), (10, fork 5 [(49, fork 7 [(32, fork 11 [(53, leaf)])])])])])]), (15, fork 6 [(11, fork 9 [(50, fork 1 [(32, fork 5 [(51, fork 8 [(10, fork 11 [(5, leaf)])])]), (10, fork 5 [(49, fork 7 [(32, fork 11 [(53, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified2697 : pivots2697.Good 1 865873 := by decide +kernel

def rec2697 : Thirteen.Family 13 1 865873 := certified2697.family

-- (12,3001) K1153207399375503403 · 13 rays · 7 pivot leaves
def pivots3001 : Pivots 13 where
  seeds := ![seed157, seed053, seed007, seed023, seed009, seed035, seed169, seed063, seed064, seed040, seed078, seed031, seed191]
  tree := fork 0 [(0, fork 2 [(24, fork 3 [(8, fork 4 [(23, fork 5 [(59, fork 8 [(50, fork 1 [(5, fork 7 [(53, fork 10 [(7, fork 11 [(60, leaf)])])]), (7, fork 7 [(49, fork 9 [(5, fork 11 [(62, leaf)])])])])])])])])]), (8, fork 4 [(40, fork 5 [(11, fork 2 [(24, fork 6 [(0, fork 8 [(50, fork 1 [(37, fork 7 [(53, fork 10 [(15, fork 11 [(60, leaf)])])]), (15, fork 7 [(49, fork 9 [(37, fork 11 [(62, leaf)])])])])])]), (37, fork 6 [(5, fork 7 [(53, fork 8 [(13, fork 10 [(15, fork 11 [(60, fork 12 [(24, leaf)])])])])])])])])]), (24, fork 3 [(8, fork 4 [(19, fork 5 [(27, fork 6 [(0, fork 8 [(50, fork 1 [(37, fork 7 [(53, fork 10 [(39, fork 11 [(60, leaf)])])]), (39, fork 7 [(49, fork 9 [(37, fork 11 [(62, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3001 : pivots3001.Good 1 1906201 := by decide +kernel

def rec3001 : Thirteen.Family 13 1 1906201 := certified3001.family

-- (12,3097) K2305851805341453847 · 14 rays · 13 pivot leaves
def pivots3097 : Pivots 14 where
  seeds := ![seed157, seed053, seed007, seed023, seed009, seed032, seed319, seed035, seed169, seed063, seed064, seed050, seed040, seed164]
  tree := fork 10 [(34, fork 12 [(53, fork 11 [(15, fork 0 [(10, fork 2 [(39, fork 4 [(42, fork 5 [(49, fork 7 [(11, fork 8 [(7, fork 13 [(50, leaf)])])])])])])]), (50, fork 4 [(17, fork 0 [(24, fork 1 [(39, fork 3 [(42, fork 6 [(49, fork 7 [(27, fork 8 [(23, leaf)])])])])])]), (23, fork 3 [(42, fork 7 [(54, fork 0 [(0, fork 1 [(7, fork 2 [(24, fork 5 [(49, leaf)])])]), (24, fork 1 [(39, fork 5 [(17, fork 6 [(0, leaf)])])])])])]), (42, fork 7 [(11, fork 8 [(23, fork 0 [(10, fork 1 [(15, fork 2 [(24, fork 5 [(49, leaf)])])]), (24, fork 1 [(39, fork 5 [(17, fork 6 [(10, leaf)])])])])])])])])]), (50, fork 9 [(34, fork 12 [(60, fork 4 [(19, fork 0 [(24, fork 1 [(39, fork 3 [(40, fork 6 [(51, fork 7 [(27, fork 8 [(23, leaf)])])])])])]), (23, fork 3 [(40, fork 7 [(54, fork 0 [(0, fork 1 [(7, fork 2 [(24, fork 5 [(51, leaf)])])]), (24, fork 1 [(39, fork 5 [(19, fork 6 [(0, leaf)])])])])])]), (40, fork 7 [(11, fork 8 [(23, fork 0 [(8, fork 1 [(15, fork 2 [(24, fork 5 [(51, leaf)])])]), (24, fork 1 [(39, fork 5 [(19, fork 6 [(8, leaf)])])])])])])])])]), (54, fork 3 [(11, fork 4 [(23, fork 9 [(34, fork 11 [(50, fork 12 [(52, fork 0 [(0, fork 1 [(7, fork 2 [(24, fork 5 [(59, leaf)])])]), (24, fork 1 [(39, fork 5 [(27, fork 6 [(0, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3097 : pivots3097.Good 1 865817 := by decide +kernel

def rec3097 : Thirteen.Family 14 1 865817 := certified3097.family

-- (12,3207) K2342471048668512263 · 14 rays · 10 pivot leaves
def pivots3207 : Pivots 14 where
  seeds := ![seed157, seed009, seed035, seed062, seed063, seed064, seed066, seed090, seed040, seed016, seed153, seed195, seed674, seed103]
  tree := fork 8 [(4, fork 7 [(11, fork 9 [(8, fork 11 [(0, fork 12 [(59, fork 13 [(5, fork 1 [(23, fork 3 [(30, fork 4 [(17, fork 5 [(54, leaf)])])]), (17, fork 3 [(14, fork 5 [(38, fork 6 [(23, leaf)])])])])])])])])]), (5, fork 1 [(17, fork 6 [(23, fork 3 [(14, fork 9 [(8, fork 12 [(49, fork 5 [(38, fork 7 [(11, fork 10 [(4, fork 11 [(34, leaf)])])]), (34, fork 2 [(38, fork 7 [(3, fork 10 [(0, leaf)])])])])])]), (49, fork 0 [(14, fork 9 [(56, fork 5 [(38, fork 7 [(11, fork 10 [(59, fork 11 [(34, leaf)])])]), (34, fork 2 [(38, fork 7 [(3, fork 10 [(63, leaf)])])])])])])])]), (23, fork 4 [(17, fork 3 [(30, fork 9 [(8, fork 12 [(33, fork 5 [(54, fork 7 [(11, fork 10 [(4, fork 11 [(50, leaf)])])]), (50, fork 2 [(54, fork 7 [(3, fork 10 [(0, leaf)])])])])])]), (33, fork 0 [(30, fork 9 [(56, fork 5 [(54, fork 7 [(11, fork 10 [(59, fork 11 [(50, leaf)])])]), (50, fork 2 [(54, fork 7 [(3, fork 10 [(63, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3207 : pivots3207.Good 1 2987141 := by decide +kernel

def rec3207 : Thirteen.Family 14 1 2987141 := certified3207.family

-- (12,3520) K4648841325255590147 · 13 rays · 6 pivot leaves
def pivots3520 : Pivots 13 where
  seeds := ![seed157, seed010, seed009, seed035, seed169, seed063, seed064, seed210, seed090, seed040, seed095, seed016, seed085]
  tree := fork 2 [(47, fork 1 [(26, fork 3 [(11, fork 4 [(0, fork 5 [(10, fork 6 [(50, fork 9 [(37, fork 10 [(3, fork 11 [(8, fork 12 [(31, leaf)])])])])])])])]), (31, fork 5 [(49, fork 3 [(9, fork 0 [(8, fork 4 [(59, fork 7 [(50, fork 8 [(11, fork 9 [(13, fork 10 [(56, leaf)])])])])])]), (11, fork 4 [(59, fork 9 [(37, fork 0 [(26, fork 6 [(50, fork 10 [(3, fork 11 [(8, leaf)])])]), (8, fork 6 [(9, fork 7 [(26, fork 10 [(56, leaf)])])])])])]), (59, fork 8 [(11, fork 9 [(5, fork 0 [(0, fork 6 [(50, fork 10 [(7, fork 11 [(8, leaf)])])]), (8, fork 6 [(9, fork 7 [(0, fork 10 [(56, leaf)])])])])])])])])])]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem certified3520 : pivots3520.Good 1 889901 := by decide +kernel

def rec3520 : Thirteen.Family 13 1 889901 := certified3520.family

end QubitSettings.Seven.Census.Deletion.Ten.Rays
