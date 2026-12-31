import QubitMeasurements.Seven.ThirteenNext0769
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,789) K55171934425710853
def recipe0789 : Recipe 9 where
  seeds := ![seed010, seed016, seed031, seed035, seed040, seed044, seed064, seed157, seed228]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(62, fork 3 [(59, fork 4 [(37, fork 5 [(42, fork 6 [(50, fork 7 [(10, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0789 : recipe0789.Good 1 1933603 := by decide +kernel

-- (13,790) K56717259346872845
def recipe0790 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed035, seed040, seed064, seed066, seed090, seed157]
  tree := fork 0 [(46, fork 1 [(56, fork 2 [(55, fork 3 [(59, fork 4 [(5, fork 5 [(34, fork 6 [(33, fork 7 [(3, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0790 : recipe0790.Good 1 902277 := by decide +kernel

-- (13,791) K72057603718497447
def recipe0791 : Recipe 12 where
  seeds := ![seed007, seed009, seed035, seed040, seed043, seed064, seed066, seed156, seed157, seed165, seed168, seed169]
  tree := fork 4 [(32, fork 0 [(39, fork 1 [(42, fork 2 [(11, fork 3 [(60, fork 5 [(34, fork 6 [(33, fork 8 [(10, fork 11 [(7, leaf)])])])])])])])]), (33, fork 2 [(11, fork 3 [(60, fork 5 [(50, fork 0 [(17, fork 7 [(42, fork 8 [(24, fork 10 [(39, fork 11 [(23, leaf)])])])]), (24, fork 1 [(17, fork 7 [(10, fork 10 [(39, fork 11 [(30, leaf)])])])]), (39, fork 1 [(17, fork 7 [(32, fork 8 [(24, fork 11 [(7, leaf)])])])])])])])]), (39, fork 1 [(17, fork 8 [(24, fork 11 [(7, fork 2 [(11, fork 3 [(60, fork 5 [(25, fork 6 [(33, fork 7 [(32, leaf)])])])]), (25, fork 3 [(29, fork 6 [(50, fork 7 [(34, fork 9 [(11, leaf)])])])])])])])]), (60, fork 2 [(11, fork 5 [(29, fork 6 [(33, fork 0 [(17, fork 7 [(42, fork 8 [(24, fork 10 [(39, fork 11 [(21, leaf)])])])]), (24, fork 1 [(17, fork 7 [(10, fork 10 [(39, fork 11 [(28, leaf)])])])]), (39, fork 1 [(17, fork 7 [(32, fork 8 [(24, fork 11 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0791 : recipe0791.Good 1 853705 := by decide +kernel

-- (13,792) K72057611270358483
def recipe0792 : Recipe 9 where
  seeds := ![seed009, seed023, seed035, seed040, seed134, seed157, seed166, seed169, seed228]
  tree := fork 0 [(19, fork 1 [(15, fork 2 [(27, fork 3 [(37, fork 4 [(48, fork 5 [(26, fork 6 [(34, fork 7 [(7, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0792 : recipe0792.Good 2 789787 := by decide +kernel

-- (13,793) K72057613918941653
def recipe0793 : Recipe 10 where
  seeds := ![seed009, seed018, seed022, seed042, seed045, seed135, seed156, seed157, seed228, seed246]
  tree := fork 0 [(47, fork 5 [(60, fork 6 [(34, fork 7 [(30, fork 8 [(29, fork 9 [(3, fork 1 [(50, fork 2 [(55, fork 4 [(58, leaf)])]), (55, fork 3 [(50, fork 4 [(53, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0793 : recipe0793.Good 0 418887 := by decide +kernel

-- (13,794) K72057662908402651
def recipe0794 : Recipe 14 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed051, seed053, seed068, seed071, seed120, seed157, seed228, seed238, seed243]
  tree := fork 7 [(34, fork 8 [(19, fork 11 [(17, fork 2 [(27, fork 9 [(33, fork 10 [(30, fork 3 [(23, fork 4 [(43, fork 6 [(38, leaf)])]), (43, fork 5 [(23, fork 6 [(46, leaf)])])])])]), (38, fork 3 [(23, fork 4 [(46, fork 9 [(7, fork 10 [(6, fork 12 [(27, leaf)])])])])])])]), (27, fork 11 [(25, fork 1 [(19, fork 9 [(33, fork 10 [(30, fork 3 [(11, fork 5 [(55, fork 6 [(46, leaf)])]), (55, fork 4 [(11, fork 6 [(38, leaf)])])])])]), (46, fork 3 [(11, fork 5 [(38, fork 9 [(15, fork 10 [(14, fork 13 [(19, leaf)])])])])])])]), (30, fork 9 [(33, fork 11 [(28, fork 0 [(19, fork 2 [(27, fork 3 [(23, fork 4 [(43, fork 6 [(6, leaf)])]), (43, fork 5 [(23, fork 6 [(14, leaf)])])])]), (27, fork 1 [(19, fork 3 [(11, fork 5 [(55, fork 6 [(14, leaf)])]), (55, fork 4 [(11, fork 6 [(6, leaf)])])])])])])]), (33, fork 10 [(30, fork 11 [(1, fork 0 [(19, fork 2 [(27, fork 3 [(23, fork 4 [(43, fork 6 [(7, leaf)])]), (43, fork 5 [(23, fork 6 [(15, leaf)])])])]), (27, fork 1 [(19, fork 3 [(11, fork 5 [(55, fork 6 [(15, leaf)])]), (55, fork 4 [(11, fork 6 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0794 : recipe0794.Good 0 542363 := by decide +kernel

-- (13,795) K72057662908729533
def recipe0795 : Recipe 12 where
  seeds := ![seed009, seed032, seed035, seed040, seed063, seed064, seed088, seed090, seed157, seed164, seed169, seed210]
  tree := fork 8 [(10, fork 0 [(42, fork 1 [(49, fork 2 [(11, fork 3 [(53, fork 5 [(34, fork 6 [(3, fork 9 [(24, fork 10 [(7, leaf)])])])])])])])]), (24, fork 0 [(42, fork 1 [(49, fork 6 [(47, fork 2 [(9, fork 3 [(29, fork 7 [(11, fork 10 [(43, fork 11 [(34, leaf)])])])]), (11, fork 3 [(53, fork 5 [(9, fork 10 [(43, fork 11 [(10, leaf)])])])]), (43, fork 3 [(5, fork 5 [(9, fork 7 [(11, fork 11 [(7, leaf)])])])])])])]), (43, fork 1 [(59, fork 3 [(5, fork 4 [(42, fork 5 [(9, fork 6 [(47, fork 7 [(11, fork 11 [(7, leaf)])])])])])])]), (47, fork 1 [(51, fork 4 [(42, fork 2 [(9, fork 3 [(13, fork 7 [(11, fork 10 [(43, fork 11 [(50, leaf)])])])]), (11, fork 3 [(60, fork 5 [(9, fork 10 [(43, fork 11 [(3, leaf)])])])]), (43, fork 3 [(5, fork 5 [(9, fork 7 [(11, fork 11 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0795 : recipe0795.Good 1 865293 := by decide +kernel

-- (13,796) K72057667203500251
def recipe0796 : Recipe 11 where
  seeds := ![seed009, seed023, seed035, seed040, seed050, seed064, seed136, seed157, seed164, seed166, seed169]
  tree := fork 10 [(7, fork 3 [(37, fork 0 [(19, fork 1 [(15, fork 2 [(27, fork 5 [(50, fork 6 [(51, fork 7 [(26, fork 9 [(53, leaf)])])])])])])]), (53, fork 5 [(34, fork 6 [(35, fork 0 [(17, fork 1 [(42, fork 2 [(27, fork 4 [(37, fork 7 [(26, leaf)])])])]), (42, fork 2 [(11, fork 4 [(15, fork 7 [(10, fork 8 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0796 : recipe0796.Good 1 861465 := by decide +kernel

-- (13,797) K72057886112555949
def recipe0797 : Recipe 10 where
  seeds := ![seed007, seed009, seed023, seed031, seed035, seed040, seed053, seed064, seed066, seed083]
  tree := fork 3 [(62, fork 4 [(59, fork 6 [(7, fork 7 [(34, fork 0 [(17, fork 2 [(42, fork 5 [(21, fork 8 [(23, fork 9 [(24, leaf)])])])]), (24, fork 1 [(17, fork 2 [(10, fork 5 [(53, fork 8 [(33, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0797 : recipe0797.Good 1 1902232 := by decide +kernel

-- (13,798) K72058703230337255
def recipe0798 : Recipe 12 where
  seeds := ![seed009, seed023, seed035, seed040, seed050, seed064, seed066, seed135, seed156, seed157, seed164, seed165]
  tree := fork 0 [(17, fork 9 [(24, fork 3 [(29, fork 1 [(15, fork 2 [(25, fork 6 [(50, fork 7 [(51, fork 8 [(34, fork 11 [(53, leaf)])])])])])]), (53, fork 6 [(33, fork 1 [(11, fork 4 [(15, fork 5 [(25, fork 7 [(59, fork 8 [(42, leaf)])])])]), (15, fork 2 [(11, fork 5 [(29, fork 7 [(51, fork 8 [(42, leaf)])])])]), (42, fork 2 [(11, fork 4 [(15, fork 5 [(34, fork 7 [(32, leaf)])])])])])])])]), (42, fork 2 [(11, fork 3 [(53, fork 4 [(15, fork 5 [(34, fork 6 [(33, fork 7 [(32, fork 9 [(10, fork 10 [(17, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0798 : recipe0798.Good 1 861393 := by decide +kernel

-- (13,799) K72058707512394983
def recipe0799 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed023, seed035, seed040, seed053, seed064, seed157, seed166, seed169]
  tree := fork 7 [(50, fork 0 [(35, fork 5 [(60, fork 2 [(19, fork 3 [(40, fork 4 [(27, fork 6 [(39, fork 8 [(26, fork 10 [(23, leaf)])])])])]), (23, fork 1 [(19, fork 3 [(40, fork 4 [(59, fork 6 [(7, fork 8 [(30, leaf)])])])])]), (40, fork 1 [(19, fork 4 [(11, fork 6 [(15, fork 8 [(10, fork 10 [(23, leaf)])])])])])])]), (39, fork 2 [(19, fork 3 [(15, fork 4 [(27, fork 5 [(37, fork 8 [(26, fork 9 [(35, fork 10 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0799 : recipe0799.Good 1 853785 := by decide +kernel

def packetsFrom0789To0799 : List Packet :=
  [⟨55171934425710853, 1, 1933603, _, recipe0789, checked0789⟩,
   ⟨56717259346872845, 1, 902277, _, recipe0790, checked0790⟩,
   ⟨72057603718497447, 1, 853705, _, recipe0791, checked0791⟩,
   ⟨72057611270358483, 2, 789787, _, recipe0792, checked0792⟩,
   ⟨72057613918941653, 0, 418887, _, recipe0793, checked0793⟩,
   ⟨72057662908402651, 0, 542363, _, recipe0794, checked0794⟩,
   ⟨72057662908729533, 1, 865293, _, recipe0795, checked0795⟩,
   ⟨72057667203500251, 1, 861465, _, recipe0796, checked0796⟩,
   ⟨72057886112555949, 1, 1902232, _, recipe0797, checked0797⟩,
   ⟨72058703230337255, 1, 861393, _, recipe0798, checked0798⟩,
   ⟨72058707512394983, 1, 853785, _, recipe0799, checked0799⟩]

end QubitSettings.Seven.Census.Thirteen
