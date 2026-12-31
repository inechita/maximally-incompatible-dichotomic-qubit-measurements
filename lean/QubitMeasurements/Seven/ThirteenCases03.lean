import QubitMeasurements.Seven.ThirteenCases02

/-!
# Thirteen contacts, local IDs 51 through 91
-/

namespace QubitSettings.Seven.Census.Thirteen

-- (13,51) K73232551101
def recipe0051 : Recipe 12 where
  seeds := ![seed002, seed003, seed009, seed010, seed045, seed148, seed154, seed155, seed156, seed157, seed227, seed228]
  tree := fork 4 [(59, fork 5 [(56, fork 2 [(46, fork 6 [(38, fork 7 [(47, fork 9 [(14, fork 0 [(31, fork 10 [(33, fork 11 [(29, leaf)])]), (33, fork 3 [(31, fork 11 [(13, leaf)])])])])])]), (47, fork 6 [(54, fork 8 [(14, fork 1 [(46, fork 0 [(30, fork 10 [(33, fork 11 [(28, leaf)])]), (33, fork 3 [(30, fork 11 [(13, leaf)])])])]), (46, fork 9 [(14, fork 0 [(31, fork 10 [(33, fork 11 [(29, leaf)])]), (33, fork 3 [(31, fork 11 [(13, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0051 : recipe0051.Good 0 167139 := by decide +kernel

-- (13,52) K73752914725
def recipe0052 : Recipe 9 where
  seeds := ![seed009, seed018, seed022, seed023, seed064, seed068, seed156, seed157, seed199]
  tree := fork 0 [(17, fork 1 [(51, fork 2 [(52, fork 3 [(15, fork 4 [(57, fork 5 [(5, fork 6 [(36, fork 7 [(28, fork 8 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0052 : recipe0052.Good 0 615509 := by decide +kernel

-- (13,53) K73786597415
def recipe0053 : Recipe 13 where
  seeds := ![seed004, seed006, seed007, seed009, seed023, seed035, seed037, seed040, seed064, seed066, seed083, seed157, seed166]
  tree := fork 4 [(15, fork 7 [(37, fork 1 [(39, fork 3 [(19, fork 5 [(27, fork 6 [(33, fork 8 [(50, fork 11 [(26, fork 12 [(60, leaf)])])])])])])]), (60, fork 11 [(0, fork 5 [(27, fork 6 [(59, fork 0 [(37, fork 1 [(39, fork 3 [(19, fork 8 [(50, leaf)])])]), (39, fork 3 [(17, fork 8 [(34, fork 9 [(37, leaf)])])])])]), (59, fork 2 [(27, fork 0 [(33, fork 1 [(35, fork 3 [(23, fork 8 [(50, leaf)])])]), (35, fork 3 [(42, fork 8 [(34, fork 9 [(33, leaf)])])])])])])])]), (42, fork 0 [(35, fork 2 [(17, fork 5 [(59, fork 7 [(21, fork 8 [(34, fork 9 [(23, fork 10 [(15, fork 11 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0053 : recipe0053.Good 1 853905 := by decide +kernel

-- (13,54) K75164069415
def recipe0054 : Recipe 14 where
  seeds := ![seed006, seed007, seed009, seed010, seed013, seed023, seed024, seed045, seed047, seed093, seed094, seed155, seed157, seed187]
  tree := fork 4 [(13, fork 12 [(12, fork 0 [(29, fork 7 [(5, fork 10 [(31, fork 1 [(39, fork 2 [(44, fork 9 [(35, fork 11 [(54, leaf)])])]), (44, fork 9 [(40, fork 11 [(23, fork 13 [(39, leaf)])])])])])]), (35, fork 1 [(39, fork 2 [(40, fork 3 [(29, fork 7 [(5, fork 10 [(3, fork 11 [(54, leaf)])])])])])]), (39, fork 2 [(44, fork 11 [(54, fork 3 [(29, fork 7 [(5, fork 9 [(35, fork 10 [(31, leaf)])])]), (31, fork 7 [(37, fork 8 [(29, fork 9 [(3, leaf)])])])])])])])]), (54, fork 12 [(6, fork 7 [(5, fork 0 [(29, fork 1 [(39, fork 2 [(23, fork 5 [(13, fork 9 [(35, fork 10 [(31, leaf)])])])])]), (35, fork 1 [(39, fork 10 [(3, fork 2 [(23, fork 5 [(40, fork 6 [(29, leaf)])]), (40, fork 3 [(23, fork 6 [(13, leaf)])])])])]), (39, fork 9 [(35, fork 10 [(37, fork 2 [(23, fork 5 [(44, fork 6 [(29, leaf)])]), (44, fork 3 [(23, fork 6 [(13, leaf)])])])])])]), (37, fork 0 [(39, fork 8 [(5, fork 9 [(3, fork 2 [(19, fork 5 [(44, fork 6 [(31, leaf)])]), (44, fork 3 [(19, fork 6 [(13, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0054 : recipe0054.Good 0 134965 := by decide +kernel

-- (13,55) K75212295621
def recipe0055 : Recipe 12 where
  seeds := ![seed003, seed010, seed022, seed024, seed040, seed044, seed052, seed054, seed064, seed082, seed156, seed157]
  tree := fork 4 [(37, fork 2 [(11, fork 5 [(35, fork 6 [(55, fork 7 [(15, fork 8 [(57, fork 0 [(27, fork 10 [(46, fork 11 [(26, leaf)])]), (46, fork 1 [(27, fork 11 [(0, leaf)])])])])])])]), (55, fork 7 [(7, fork 3 [(11, fork 5 [(35, fork 8 [(57, fork 0 [(19, fork 10 [(46, fork 11 [(26, leaf)])]), (46, fork 1 [(19, fork 11 [(0, leaf)])])])])]), (26, fork 0 [(19, fork 5 [(16, fork 8 [(18, fork 9 [(11, fork 10 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0055 : recipe0055.Good 1 606585 := by decide +kernel

-- (13,56) K75238343719
def recipe0056 : Recipe 11 where
  seeds := ![seed004, seed006, seed007, seed009, seed021, seed022, seed068, seed071, seed155, seed157, seed199]
  tree := fork 8 [(48, fork 9 [(12, fork 10 [(3, fork 0 [(33, fork 1 [(35, fork 6 [(13, fork 2 [(36, fork 3 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(36, fork 5 [(40, leaf)])])])])]), (35, fork 6 [(29, fork 7 [(33, fork 2 [(38, fork 3 [(46, fork 5 [(55, leaf)])]), (46, fork 4 [(38, fork 5 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0056 : recipe0056.Good 0 544645 := by decide +kernel

-- (13,57) K75298254375
def recipe0057 : Recipe 12 where
  seeds := ![seed003, seed010, seed022, seed068, seed070, seed154, seed156, seed157, seed198, seed199, seed228, seed246]
  tree := fork 2 [(55, fork 5 [(48, fork 3 [(13, fork 8 [(35, fork 9 [(45, fork 11 [(1, fork 0 [(31, fork 6 [(44, fork 7 [(28, leaf)])]), (44, fork 1 [(31, fork 7 [(12, leaf)])])])])])]), (45, fork 4 [(13, fork 8 [(35, fork 11 [(1, fork 0 [(31, fork 6 [(44, fork 7 [(30, leaf)])]), (44, fork 1 [(31, fork 7 [(12, leaf)])])])])]), (31, fork 6 [(44, fork 7 [(30, fork 8 [(35, fork 10 [(13, fork 11 [(27, leaf)])])])])]), (35, fork 10 [(13, fork 11 [(3, fork 0 [(31, fork 6 [(44, fork 7 [(30, leaf)])]), (44, fork 1 [(31, fork 7 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0057 : recipe0057.Good 0 543079 := by decide +kernel

-- (13,58) K75307418663
def recipe0058 : Recipe 12 where
  seeds := ![seed007, seed009, seed021, seed022, seed028, seed051, seed068, seed149, seed152, seed155, seed157, seed228]
  tree := fork 6 [(61, fork 11 [(1, fork 10 [(6, fork 4 [(7, fork 7 [(48, fork 8 [(14, fork 0 [(38, fork 1 [(46, fork 3 [(54, leaf)])]), (46, fork 2 [(38, fork 3 [(43, leaf)])])])])])]), (14, fork 4 [(7, fork 7 [(56, fork 9 [(6, fork 0 [(38, fork 1 [(46, fork 3 [(11, leaf)])]), (46, fork 2 [(38, fork 3 [(40, leaf)])])])])]), (40, fork 0 [(46, fork 2 [(11, fork 5 [(7, fork 7 [(56, fork 9 [(43, leaf)])])])])]), (56, fork 5 [(7, fork 9 [(48, fork 0 [(27, fork 1 [(46, fork 3 [(11, leaf)])]), (46, fork 2 [(27, fork 3 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0058 : recipe0058.Good 0 577035 := by decide +kernel

-- (13,59) K77544310611
def recipe0059 : Recipe 10 where
  seeds := ![seed002, seed003, seed010, seed022, seed024, seed040, seed064, seed090, seed156, seed157]
  tree := fork 0 [(33, fork 3 [(55, fork 4 [(15, fork 5 [(5, fork 6 [(57, fork 7 [(3, fork 1 [(17, fork 8 [(46, fork 9 [(16, leaf)])]), (46, fork 2 [(17, fork 9 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0059 : recipe0059.Good 1 606453 := by decide +kernel

-- (13,60) K78550928983
def recipe0060 : Recipe 11 where
  seeds := ![seed002, seed003, seed010, seed021, seed022, seed051, seed052, seed068, seed154, seed156, seed157]
  tree := fork 0 [(33, fork 7 [(61, fork 8 [(48, fork 4 [(11, fork 5 [(39, fork 6 [(43, fork 1 [(25, fork 9 [(46, fork 10 [(24, leaf)])]), (46, fork 2 [(25, fork 10 [(14, leaf)])])])])]), (43, fork 3 [(11, fork 5 [(7, fork 1 [(17, fork 9 [(46, fork 10 [(28, leaf)])]), (46, fork 2 [(17, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0060 : recipe0060.Good 0 543465 := by decide +kernel

-- (13,61) K78550943559
def recipe0061 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed064, seed154, seed155, seed156, seed157, seed228]
  tree := fork 0 [(35, fork 5 [(61, fork 10 [(5, fork 6 [(32, fork 7 [(48, fork 9 [(14, fork 1 [(37, fork 2 [(44, fork 4 [(55, leaf)])]), (44, fork 3 [(37, fork 4 [(40, leaf)])])])])]), (48, fork 8 [(32, fork 9 [(30, fork 1 [(19, fork 3 [(37, fork 4 [(23, leaf)])]), (37, fork 2 [(19, fork 4 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0061 : recipe0061.Good 1 85827 := by decide +kernel

-- (13,62) K80564211271
def recipe0062 : Recipe 10 where
  seeds := ![seed003, seed010, seed022, seed040, seed044, seed052, seed064, seed156, seed157, seed228]
  tree := fork 2 [(11, fork 3 [(37, fork 4 [(35, fork 5 [(7, fork 6 [(57, fork 9 [(1, fork 0 [(27, fork 7 [(46, fork 8 [(26, leaf)])]), (46, fork 1 [(27, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0062 : recipe0062.Good 1 606571 := by decide +kernel

-- (13,63) K81705066003
def recipe0063 : Recipe 11 where
  seeds := ![seed002, seed003, seed010, seed018, seed022, seed150, seed156, seed157, seed227, seed228, seed270]
  tree := fork 3 [(50, fork 4 [(52, fork 5 [(58, fork 10 [(63, fork 6 [(6, fork 1 [(38, fork 0 [(30, fork 8 [(37, fork 9 [(28, leaf)])]), (37, fork 2 [(30, fork 9 [(5, leaf)])])])]), (38, fork 7 [(6, fork 0 [(27, fork 8 [(37, fork 9 [(29, leaf)])]), (37, fork 2 [(27, fork 9 [(5, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0063 : recipe0063.Good 0 2154723 := by decide +kernel

-- (13,64) K82778787413
def recipe0064 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed051, seed064, seed147, seed155, seed157]
  tree := fork 0 [(35, fork 5 [(7, fork 6 [(57, fork 7 [(63, fork 8 [(48, fork 9 [(14, fork 1 [(27, fork 2 [(44, fork 4 [(11, leaf)])]), (44, fork 3 [(27, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0064 : recipe0064.Good 1 2182921 := by decide +kernel

-- (13,65) K82913460293
def recipe0065 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed023, seed035, seed040, seed064, seed157, seed166]
  tree := fork 5 [(15, fork 8 [(50, fork 0 [(35, fork 6 [(59, fork 7 [(60, fork 9 [(30, fork 1 [(19, fork 3 [(39, fork 4 [(23, leaf)])]), (39, fork 2 [(19, fork 4 [(55, leaf)])])])])])]), (39, fork 2 [(19, fork 4 [(55, fork 6 [(27, fork 7 [(37, fork 9 [(26, fork 10 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0065 : recipe0065.Good 1 870161 := by decide +kernel

-- (13,66) K85933830679
def recipe0066 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed040, seed063, seed064, seed089, seed090, seed157, seed166]
  tree := fork 1 [(56, fork 4 [(49, fork 5 [(50, fork 0 [(19, fork 2 [(27, fork 3 [(37, fork 6 [(3, fork 8 [(26, fork 9 [(47, leaf)])])])])]), (47, fork 2 [(59, fork 3 [(5, fork 6 [(35, fork 7 [(19, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0066 : recipe0066.Good 1 890117 := by decide +kernel

-- (13,67) K86069218871
def recipe0067 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed024, seed040, seed064, seed090, seed156, seed157]
  tree := fork 2 [(39, fork 3 [(43, fork 4 [(15, fork 5 [(5, fork 6 [(57, fork 7 [(3, fork 0 [(17, fork 8 [(46, fork 9 [(16, leaf)])]), (46, fork 1 [(17, fork 9 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0067 : recipe0067.Good 1 606837 := by decide +kernel

-- (13,68) K90362884615
def recipe0068 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed040, seed064, seed089, seed090, seed156, seed157]
  tree := fork 0 [(47, fork 1 [(56, fork 2 [(55, fork 3 [(5, fork 4 [(50, fork 5 [(35, fork 6 [(27, fork 7 [(32, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0068 : recipe0068.Good 1 640325 := by decide +kernel

-- (13,69) K90915739915
def recipe0069 : Recipe 11 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed040, seed134, seed147, seed155, seed157, seed161]
  tree := fork 6 [(59, fork 7 [(63, fork 9 [(14, fork 0 [(34, fork 5 [(13, fork 8 [(50, fork 1 [(27, fork 2 [(46, fork 4 [(9, leaf)])]), (46, fork 3 [(27, fork 4 [(40, leaf)])])])])]), (46, fork 3 [(27, fork 4 [(40, fork 5 [(44, fork 8 [(19, fork 10 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0069 : recipe0069.Good 1 2903809 := by decide +kernel

-- (13,70) K104052428831
def recipe0070 : Recipe 13 where
  seeds := ![seed003, seed010, seed021, seed022, seed064, seed065, seed068, seed070, seed150, seed152, seed156, seed157, seed172]
  tree := fork 5 [(35, fork 4 [(57, fork 6 [(5, fork 2 [(36, fork 1 [(19, fork 3 [(52, fork 8 [(44, fork 9 [(39, fork 11 [(4, leaf)])])])])]), (39, fork 3 [(52, fork 8 [(56, fork 0 [(19, fork 10 [(36, fork 11 [(30, leaf)])]), (36, fork 1 [(19, fork 11 [(4, leaf)])])])])]), (52, fork 8 [(43, fork 9 [(39, fork 0 [(19, fork 10 [(36, fork 11 [(20, leaf)])]), (36, fork 1 [(19, fork 11 [(4, leaf)])])])])])])])]), (36, fork 1 [(19, fork 3 [(52, fork 8 [(44, fork 11 [(4, fork 4 [(45, fork 7 [(5, fork 9 [(37, fork 12 [(57, leaf)])])]), (57, fork 6 [(45, fork 7 [(35, fork 9 [(39, leaf)])])])])])])])]), (39, fork 3 [(52, fork 4 [(57, fork 6 [(37, fork 7 [(35, fork 8 [(56, fork 0 [(19, fork 10 [(36, fork 11 [(30, leaf)])]), (36, fork 1 [(19, fork 11 [(4, leaf)])])])])])])])]), (57, fork 6 [(45, fork 7 [(35, fork 2 [(36, fork 1 [(19, fork 3 [(52, fork 8 [(44, fork 9 [(39, fork 11 [(4, leaf)])])])])]), (39, fork 3 [(52, fork 8 [(56, fork 0 [(19, fork 10 [(36, fork 11 [(30, leaf)])]), (36, fork 1 [(19, fork 11 [(4, leaf)])])])])]), (52, fork 8 [(41, fork 9 [(39, fork 0 [(19, fork 10 [(36, fork 11 [(22, leaf)])]), (36, fork 1 [(19, fork 11 [(4, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0070 : recipe0070.Good 0 639841 := by decide +kernel

-- (13,71) K110059600395
def recipe0071 : Recipe 9 where
  seeds := ![seed009, seed010, seed022, seed040, seed064, seed066, seed090, seed155, seed157]
  tree := fork 0 [(46, fork 1 [(31, fork 2 [(55, fork 3 [(5, fork 4 [(38, fork 5 [(33, fork 6 [(3, fork 7 [(48, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0071 : recipe0071.Good 1 609445 := by decide +kernel

-- (13,72) K110226313995
def recipe0072 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed068, seed146, seed154, seed156, seed157, seed228]
  tree := fork 2 [(39, fork 3 [(43, fork 4 [(58, fork 5 [(63, fork 6 [(48, fork 9 [(1, fork 0 [(19, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 1 [(19, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0072 : recipe0072.Good 0 2640483 := by decide +kernel

-- (13,73) K110360662283
def recipe0073 : Recipe 11 where
  seeds := ![seed007, seed009, seed035, seed063, seed064, seed155, seed157, seed221, seed226, seed228, seed233]
  tree := fork 0 [(37, fork 1 [(23, fork 2 [(52, fork 3 [(53, fork 4 [(50, fork 6 [(30, fork 7 [(48, fork 9 [(5, fork 10 [(40, leaf)])])])])])])]), (40, fork 2 [(59, fork 7 [(56, fork 3 [(14, fork 4 [(61, fork 5 [(30, fork 8 [(53, fork 9 [(12, leaf)])])])]), (53, fork 4 [(61, fork 5 [(23, fork 6 [(14, fork 9 [(5, leaf)])])])]), (61, fork 5 [(50, fork 6 [(14, fork 8 [(53, fork 9 [(13, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0073 : recipe0073.Good 1 368131 := by decide +kernel

-- (13,74) K112811314199
def recipe0074 : Recipe 10 where
  seeds := ![seed009, seed010, seed016, seed022, seed035, seed040, seed044, seed064, seed157, seed166]
  tree := fork 2 [(56, fork 3 [(55, fork 5 [(37, fork 7 [(50, fork 0 [(19, fork 4 [(27, fork 6 [(31, fork 8 [(26, fork 9 [(47, leaf)])])])]), (47, fork 1 [(19, fork 4 [(59, fork 6 [(35, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0074 : recipe0074.Good 1 902433 := by decide +kernel

-- (13,75) K112895003395
def recipe0075 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed035, seed040, seed064, seed157, seed166, seed228]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(55, fork 3 [(27, fork 4 [(37, fork 5 [(50, fork 6 [(26, fork 7 [(35, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0075 : recipe0075.Good 1 902403 := by decide +kernel

-- (13,76) K113028107547
def recipe0076 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed090, seed155, seed157, seed228, seed246]
  tree := fork 0 [(46, fork 1 [(56, fork 2 [(59, fork 4 [(34, fork 6 [(48, fork 7 [(14, fork 3 [(5, fork 5 [(53, fork 9 [(1, leaf)])]), (53, fork 8 [(5, fork 9 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0076 : recipe0076.Good 1 887815 := by decide +kernel

-- (13,77) K113028173067
def recipe0077 : Recipe 9 where
  seeds := ![seed009, seed016, seed031, seed035, seed040, seed064, seed090, seed098, seed123]
  tree := fork 0 [(42, fork 1 [(8, fork 2 [(14, fork 3 [(59, fork 4 [(5, fork 5 [(34, fork 6 [(10, fork 7 [(48, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0077 : recipe0077.Good 1 1936390 := by decide +kernel

-- (13,78) K116316445203
def recipe0078 : Recipe 10 where
  seeds := ![seed003, seed010, seed018, seed022, seed068, seed146, seed150, seed156, seed157, seed228]
  tree := fork 2 [(51, fork 3 [(52, fork 4 [(37, fork 5 [(63, fork 6 [(56, fork 9 [(1, fork 0 [(27, fork 7 [(38, fork 8 [(30, leaf)])]), (38, fork 1 [(27, fork 8 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0078 : recipe0078.Good 0 2678883 := by decide +kernel

-- (13,79) K116450657549
def recipe0079 : Recipe 13 where
  seeds := ![seed007, seed009, seed013, seed021, seed022, seed023, seed051, seed053, seed068, seed155, seed157, seed228, seed239]
  tree := fork 8 [(10, fork 0 [(27, fork 1 [(40, fork 2 [(11, fork 6 [(55, fork 7 [(14, fork 9 [(30, fork 11 [(8, fork 12 [(61, leaf)])])])])])])])]), (61, fork 11 [(1, fork 2 [(11, fork 0 [(27, fork 1 [(40, fork 6 [(55, fork 7 [(15, fork 9 [(48, fork 10 [(10, leaf)])])])])])]), (15, fork 6 [(7, fork 9 [(48, fork 10 [(14, fork 0 [(27, fork 1 [(46, fork 4 [(11, leaf)])]), (46, fork 3 [(27, fork 4 [(40, leaf)])])])])])]), (48, fork 10 [(30, fork 0 [(19, fork 3 [(27, fork 4 [(23, fork 5 [(40, fork 7 [(7, leaf)])]), (40, fork 6 [(23, fork 7 [(15, leaf)])])])]), (27, fork 1 [(19, fork 4 [(11, fork 6 [(55, fork 7 [(15, leaf)])]), (55, fork 5 [(11, fork 7 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0079 : recipe0079.Good 0 544283 := by decide +kernel

-- (13,80) K120712076309
def recipe0080 : Recipe 12 where
  seeds := ![seed003, seed010, seed018, seed021, seed022, seed068, seed150, seed152, seed156, seed157, seed228, seed256]
  tree := fork 5 [(61, fork 2 [(22, fork 0 [(31, fork 3 [(52, fork 6 [(43, fork 7 [(30, fork 8 [(6, fork 10 [(20, fork 11 [(51, leaf)])])])])])])]), (51, fork 10 [(1, fork 3 [(38, fork 1 [(31, fork 4 [(52, fork 6 [(46, fork 7 [(39, fork 9 [(6, leaf)])])])])]), (39, fork 4 [(52, fork 6 [(56, fork 0 [(31, fork 8 [(38, fork 9 [(30, leaf)])]), (38, fork 1 [(31, fork 9 [(6, leaf)])])])])]), (52, fork 6 [(43, fork 7 [(39, fork 0 [(31, fork 8 [(38, fork 9 [(22, leaf)])]), (38, fork 1 [(31, fork 9 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0080 : recipe0080.Good 0 582243 := by decide +kernel

-- (13,81) K120712859669
def recipe0081 : Recipe 9 where
  seeds := ![seed007, seed009, seed023, seed035, seed040, seed063, seed064, seed157, seed228]
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(15, fork 3 [(59, fork 4 [(60, fork 5 [(49, fork 6 [(50, fork 7 [(30, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0081 : recipe0081.Good 1 857619 := by decide +kernel

-- (13,82) K120965365787
def recipe0082 : Recipe 10 where
  seeds := ![seed007, seed009, seed018, seed021, seed022, seed064, seed156, seed157, seed223, seed228]
  tree := fork 2 [(51, fork 5 [(61, fork 6 [(32, fork 7 [(30, fork 8 [(56, fork 9 [(5, fork 0 [(37, fork 1 [(47, fork 4 [(53, leaf)])]), (47, fork 3 [(37, fork 4 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0082 : recipe0082.Good 1 124483 := by decide +kernel

-- (13,83) K122675018269
def recipe0083 : Recipe 10 where
  seeds := ![seed003, seed009, seed010, seed022, seed052, seed064, seed068, seed070, seed156, seed157]
  tree := fork 1 [(47, fork 3 [(11, fork 4 [(7, fork 5 [(57, fork 6 [(37, fork 7 [(35, fork 0 [(27, fork 8 [(36, fork 9 [(24, leaf)])]), (36, fork 2 [(27, fork 9 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0083 : recipe0083.Good 0 607593 := by decide +kernel

-- (13,84) K151215149349
def recipe0084 : Recipe 11 where
  seeds := ![seed007, seed009, seed010, seed035, seed063, seed064, seed113, seed157, seed169, seed228, seed244]
  tree := fork 1 [(40, fork 3 [(11, fork 5 [(50, fork 0 [(26, fork 4 [(10, fork 6 [(31, fork 8 [(30, fork 9 [(8, fork 10 [(39, leaf)])])])])]), (39, fork 8 [(7, fork 2 [(26, fork 4 [(10, fork 6 [(31, fork 9 [(8, leaf)])])]), (31, fork 4 [(53, fork 7 [(26, fork 9 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0084 : recipe0084.Good 1 333355 := by decide +kernel

-- (13,85) K152555260943
def recipe0085 : Recipe 11 where
  seeds := ![seed010, seed015, seed017, seed018, seed021, seed022, seed063, seed064, seed068, seed076, seed157]
  tree := fork 0 [(31, fork 2 [(35, fork 4 [(36, fork 10 [(4, fork 5 [(41, fork 1 [(44, fork 6 [(57, fork 8 [(45, fork 9 [(43, leaf)])])])]), (43, fork 8 [(58, fork 1 [(44, fork 6 [(49, fork 7 [(41, leaf)])]), (49, fork 3 [(44, fork 7 [(57, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0085 : recipe0085.Good 0 619297 := by decide +kernel

-- (13,86) K152555261195
def recipe0086 : Recipe 12 where
  seeds := ![seed009, seed022, seed040, seed064, seed066, seed090, seed156, seed157, seed227, seed228, seed246, seed259]
  tree := fork 3 [(25, fork 0 [(17, fork 1 [(55, fork 2 [(29, fork 4 [(57, fork 5 [(27, fork 6 [(38, fork 7 [(24, fork 8 [(1, leaf)])])])])])])])]), (29, fork 5 [(60, fork 7 [(28, fork 8 [(5, fork 1 [(21, fork 4 [(47, fork 6 [(46, fork 10 [(17, fork 11 [(55, leaf)])])])]), (55, fork 0 [(21, fork 4 [(57, fork 6 [(38, fork 10 [(25, leaf)])])])])])])])]), (38, fork 0 [(46, fork 1 [(55, fork 4 [(57, fork 7 [(14, fork 8 [(32, fork 2 [(29, fork 5 [(60, fork 10 [(25, leaf)])]), (60, fork 9 [(29, fork 10 [(27, leaf)])])])])])])])]), (57, fork 0 [(47, fork 1 [(55, fork 6 [(38, fork 7 [(30, fork 8 [(33, fork 2 [(29, fork 5 [(60, fork 10 [(25, leaf)])]), (60, fork 9 [(29, fork 10 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0086 : recipe0086.Good 1 607431 := by decide +kernel

-- (13,87) K152623186061
def recipe0087 : Recipe 11 where
  seeds := ![seed007, seed009, seed018, seed021, seed022, seed068, seed152, seed157, seed199, seed228, seed246]
  tree := fork 2 [(51, fork 6 [(56, fork 5 [(29, fork 7 [(4, fork 8 [(61, fork 10 [(1, fork 0 [(38, fork 1 [(47, fork 4 [(52, leaf)])]), (47, fork 3 [(38, fork 4 [(43, leaf)])])])])])]), (61, fork 7 [(6, fork 9 [(29, fork 10 [(3, fork 0 [(38, fork 1 [(47, fork 4 [(52, leaf)])]), (47, fork 3 [(38, fork 4 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0087 : recipe0087.Good 0 583175 := by decide +kernel

-- (13,88) K155209237841
def recipe0088 : Recipe 9 where
  seeds := ![seed009, seed016, seed031, seed035, seed040, seed064, seed066, seed155, seed157]
  tree := fork 0 [(42, fork 1 [(56, fork 2 [(62, fork 3 [(59, fork 4 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(48, fork 8 [(10, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0088 : recipe0088.Good 1 1936513 := by decide +kernel

-- (13,89) K157504506677
def recipe0089 : Recipe 11 where
  seeds := ![seed003, seed010, seed022, seed052, seed068, seed076, seed146, seed156, seed157, seed199, seed213]
  tree := fork 2 [(9, fork 4 [(13, fork 5 [(49, fork 6 [(63, fork 3 [(7, fork 9 [(3, fork 0 [(25, fork 7 [(44, fork 8 [(28, leaf)])]), (44, fork 1 [(25, fork 8 [(12, leaf)])])])]), (28, fork 0 [(25, fork 7 [(12, fork 9 [(24, fork 10 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0089 : recipe0089.Good 0 2642029 := by decide +kernel

-- (13,90) K160273019171
def recipe0090 : Recipe 9 where
  seeds := ![seed010, seed016, seed022, seed035, seed040, seed044, seed063, seed064, seed113]
  tree := fork 0 [(26, fork 1 [(56, fork 2 [(55, fork 3 [(59, fork 4 [(37, fork 5 [(35, fork 6 [(14, fork 7 [(50, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0090 : recipe0090.Good 1 905506 := by decide +kernel

-- (13,91) K161128418855
def recipe0091 : Recipe 12 where
  seeds := ![seed006, seed007, seed009, seed021, seed022, seed068, seed154, seed155, seed156, seed157, seed198, seed199]
  tree := fork 5 [(13, fork 6 [(32, fork 0 [(35, fork 7 [(48, fork 9 [(12, fork 11 [(3, fork 1 [(36, fork 2 [(44, fork 4 [(55, leaf)])]), (44, fork 3 [(36, fork 4 [(40, leaf)])])])])])])]), (36, fork 0 [(39, fork 2 [(44, fork 4 [(55, fork 7 [(48, fork 9 [(12, fork 10 [(32, fork 11 [(27, leaf)])])])])])])]), (48, fork 9 [(12, fork 0 [(28, fork 10 [(32, fork 11 [(30, fork 1 [(36, fork 2 [(44, fork 4 [(55, leaf)])]), (44, fork 3 [(36, fork 4 [(41, leaf)])])])])])]), (28, fork 8 [(12, fork 10 [(35, fork 11 [(30, fork 1 [(39, fork 2 [(47, fork 4 [(55, leaf)])]), (47, fork 3 [(39, fork 4 [(41, leaf)])])])])])]), (30, fork 0 [(28, fork 8 [(12, fork 10 [(3, fork 1 [(19, fork 3 [(27, fork 4 [(41, leaf)])]), (27, fork 2 [(19, fork 4 [(55, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0091 : recipe0091.Good 0 544581 := by decide +kernel

def packets03 : List Packet :=
  [⟨73232551101, 0, 167139, _, recipe0051, checked0051⟩,
   ⟨73752914725, 0, 615509, _, recipe0052, checked0052⟩,
   ⟨73786597415, 1, 853905, _, recipe0053, checked0053⟩,
   ⟨75164069415, 0, 134965, _, recipe0054, checked0054⟩,
   ⟨75212295621, 1, 606585, _, recipe0055, checked0055⟩,
   ⟨75238343719, 0, 544645, _, recipe0056, checked0056⟩,
   ⟨75298254375, 0, 543079, _, recipe0057, checked0057⟩,
   ⟨75307418663, 0, 577035, _, recipe0058, checked0058⟩,
   ⟨77544310611, 1, 606453, _, recipe0059, checked0059⟩,
   ⟨78550928983, 0, 543465, _, recipe0060, checked0060⟩,
   ⟨78550943559, 1, 85827, _, recipe0061, checked0061⟩,
   ⟨80564211271, 1, 606571, _, recipe0062, checked0062⟩,
   ⟨81705066003, 0, 2154723, _, recipe0063, checked0063⟩,
   ⟨82778787413, 1, 2182921, _, recipe0064, checked0064⟩,
   ⟨82913460293, 1, 870161, _, recipe0065, checked0065⟩,
   ⟨85933830679, 1, 890117, _, recipe0066, checked0066⟩,
   ⟨86069218871, 1, 606837, _, recipe0067, checked0067⟩,
   ⟨90362884615, 1, 640325, _, recipe0068, checked0068⟩,
   ⟨90915739915, 1, 2903809, _, recipe0069, checked0069⟩,
   ⟨104052428831, 0, 639841, _, recipe0070, checked0070⟩,
   ⟨110059600395, 1, 609445, _, recipe0071, checked0071⟩,
   ⟨110226313995, 0, 2640483, _, recipe0072, checked0072⟩,
   ⟨110360662283, 1, 368131, _, recipe0073, checked0073⟩,
   ⟨112811314199, 1, 902433, _, recipe0074, checked0074⟩,
   ⟨112895003395, 1, 902403, _, recipe0075, checked0075⟩,
   ⟨113028107547, 1, 887815, _, recipe0076, checked0076⟩,
   ⟨113028173067, 1, 1936390, _, recipe0077, checked0077⟩,
   ⟨116316445203, 0, 2678883, _, recipe0078, checked0078⟩,
   ⟨116450657549, 0, 544283, _, recipe0079, checked0079⟩,
   ⟨120712076309, 0, 582243, _, recipe0080, checked0080⟩,
   ⟨120712859669, 1, 857619, _, recipe0081, checked0081⟩,
   ⟨120965365787, 1, 124483, _, recipe0082, checked0082⟩,
   ⟨122675018269, 0, 607593, _, recipe0083, checked0083⟩,
   ⟨151215149349, 1, 333355, _, recipe0084, checked0084⟩,
   ⟨152555260943, 0, 619297, _, recipe0085, checked0085⟩,
   ⟨152555261195, 1, 607431, _, recipe0086, checked0086⟩,
   ⟨152623186061, 0, 583175, _, recipe0087, checked0087⟩,
   ⟨155209237841, 1, 1936513, _, recipe0088, checked0088⟩,
   ⟨157504506677, 0, 2642029, _, recipe0089, checked0089⟩,
   ⟨160273019171, 1, 905506, _, recipe0090, checked0090⟩,
   ⟨161128418855, 0, 544581, _, recipe0091, checked0091⟩]

end QubitSettings.Seven.Census.Thirteen
