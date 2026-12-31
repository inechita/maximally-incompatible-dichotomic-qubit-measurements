import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,920) K585468157717253223
def recipe0920 : Recipe 10 where
  seeds := ![seed003, seed010, seed012, seed024, seed040, seed044, seed064, seed072, seed082, seed115]
  tree := fork 2 [(48, fork 4 [(37, fork 7 [(63, fork 9 [(1, fork 0 [(19, fork 3 [(26, fork 5 [(16, fork 6 [(18, fork 8 [(46, leaf)])])])]), (46, fork 1 [(19, fork 3 [(14, fork 5 [(43, fork 6 [(6, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0920 : recipe0920.Good 1 2689394 := by decide +kernel

-- (13,921) K594475151955070487
def recipe0921 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed066, seed088, seed090, seed157, seed164]
  tree := fork 0 [(42, fork 1 [(56, fork 4 [(34, fork 5 [(33, fork 2 [(11, fork 3 [(53, fork 6 [(3, fork 8 [(10, fork 9 [(59, leaf)])])])]), (59, fork 3 [(5, fork 6 [(51, fork 7 [(11, fork 8 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0921 : recipe0921.Good 1 894085 := by decide +kernel

-- (13,922) K594475154168366679
def recipe0922 : Recipe 11 where
  seeds := ![seed002, seed003, seed010, seed022, seed052, seed068, seed146, seed156, seed157, seed199, seed213]
  tree := fork 0 [(33, fork 3 [(9, fork 5 [(13, fork 6 [(63, fork 4 [(7, fork 9 [(3, fork 1 [(25, fork 7 [(46, fork 8 [(28, leaf)])]), (46, fork 2 [(25, fork 8 [(12, leaf)])])])]), (28, fork 1 [(25, fork 7 [(12, fork 9 [(24, fork 10 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0922 : recipe0922.Good 0 2638061 := by decide +kernel

-- (13,923) K612489549459620919
def recipe0923 : Recipe 10 where
  seeds := ![seed010, seed022, seed035, seed040, seed044, seed063, seed064, seed089, seed090, seed113]
  tree := fork 1 [(55, fork 2 [(59, fork 5 [(14, fork 6 [(50, fork 9 [(1, fork 0 [(26, fork 3 [(44, fork 4 [(30, fork 7 [(3, leaf)])])]), (30, fork 3 [(12, fork 7 [(35, fork 8 [(26, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0923 : recipe0923.Good 1 872742 := by decide +kernel

-- (13,924) K612492409921602067
def recipe0924 : Recipe 9 where
  seeds := ![seed009, seed010, seed016, seed022, seed040, seed044, seed064, seed157, seed228]
  tree := fork 0 [(47, fork 1 [(27, fork 2 [(56, fork 3 [(55, fork 4 [(37, fork 5 [(35, fork 6 [(50, fork 7 [(14, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0924 : recipe0924.Good 1 640291 := by decide +kernel

-- (13,925) K612499496476868629
def recipe0925 : Recipe 10 where
  seeds := ![seed009, seed010, seed035, seed040, seed062, seed063, seed064, seed066, seed157, seed169]
  tree := fork 1 [(31, fork 2 [(11, fork 3 [(60, fork 8 [(8, fork 9 [(7, fork 0 [(46, fork 4 [(49, fork 6 [(34, fork 7 [(47, leaf)])])]), (47, fork 4 [(33, fork 5 [(46, fork 6 [(50, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0925 : recipe0925.Good 1 857257 := by decide +kernel

-- (13,926) K613616119395385365
def recipe0926 : Recipe 11 where
  seeds := ![seed007, seed009, seed023, seed031, seed033, seed038, seed039, seed040, seed063, seed156, seed157]
  tree := fork 2 [(11, fork 7 [(5, fork 8 [(57, fork 0 [(26, fork 9 [(0, fork 1 [(22, fork 4 [(54, fork 5 [(30, fork 6 [(23, leaf)])])]), (23, fork 3 [(22, fork 4 [(39, fork 5 [(51, leaf)])])])])]), (39, fork 1 [(23, fork 3 [(54, fork 5 [(51, fork 9 [(32, fork 10 [(26, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0926 : recipe0926.Good 2 1594961 := by decide +kernel

-- (13,927) K613616119395385605
def recipe0927 : Recipe 10 where
  seeds := ![seed009, seed016, seed035, seed040, seed064, seed066, seed090, seed153, seed157, seed195]
  tree := fork 0 [(46, fork 1 [(56, fork 3 [(5, fork 5 [(33, fork 8 [(14, fork 4 [(34, fork 2 [(38, fork 6 [(3, fork 7 [(63, leaf)])])]), (38, fork 6 [(27, fork 7 [(59, fork 9 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0927 : recipe0927.Good 1 2983045 := by decide +kernel

-- (13,928) K613896930658099345
def recipe0928 : Recipe 10 where
  seeds := ![seed003, seed009, seed010, seed015, seed022, seed052, seed063, seed076, seed113, seed119]
  tree := fork 0 [(36, fork 1 [(47, fork 3 [(51, fork 2 [(24, fork 4 [(9, fork 5 [(30, fork 6 [(57, fork 7 [(26, fork 9 [(13, leaf)])])])])]), (26, fork 4 [(11, fork 5 [(30, fork 6 [(2, fork 8 [(24, fork 9 [(58, leaf)])])])])]), (30, fork 4 [(54, fork 6 [(6, fork 7 [(26, fork 8 [(24, fork 9 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0928 : recipe0928.Good 2 185450 := by decide +kernel

-- (13,929) K621496860380498967
def recipe0929 : Recipe 9 where
  seeds := ![seed009, seed016, seed035, seed040, seed063, seed064, seed153, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(27, fork 3 [(37, fork 4 [(49, fork 5 [(50, fork 6 [(63, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0929 : recipe0929.Good 1 2987265 := by decide +kernel

-- (13,930) K622341182098311939
def recipe0930 : Recipe 10 where
  seeds := ![seed009, seed022, seed040, seed064, seed089, seed090, seed155, seed157, seed210, seed216]
  tree := fork 0 [(46, fork 3 [(25, fork 4 [(35, fork 5 [(27, fork 1 [(8, fork 2 [(12, fork 6 [(24, fork 8 [(14, fork 9 [(55, leaf)])])])]), (55, fork 2 [(5, fork 6 [(48, fork 7 [(8, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0930 : recipe0930.Good 1 609549 := by decide +kernel

-- (13,931) K630512743926860307
def recipe0931 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed064, seed157, seed166, seed228]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(50, fork 6 [(26, fork 7 [(35, fork 8 [(1, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0931 : recipe0931.Good 1 886035 := by decide +kernel

-- (13,932) K631629933689176325
def recipe0932 : Recipe 9 where
  seeds := ![seed009, seed010, seed035, seed040, seed064, seed066, seed155, seed157, seed169]
  tree := fork 0 [(46, fork 1 [(31, fork 2 [(11, fork 3 [(60, fork 4 [(34, fork 5 [(33, fork 6 [(48, fork 7 [(10, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0932 : recipe0932.Good 1 855209 := by decide +kernel

-- (13,933) K648527709386835381
def recipe0933 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed064, seed155, seed157, seed223, seed228, seed246]
  tree := fork 4 [(61, fork 5 [(48, fork 6 [(14, fork 7 [(56, fork 8 [(5, fork 9 [(3, fork 0 [(37, fork 1 [(46, fork 3 [(53, leaf)])]), (46, fork 2 [(37, fork 3 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0933 : recipe0933.Good 1 118279 := by decide +kernel

-- (13,934) K648799821469091285
def recipe0934 : Recipe 11 where
  seeds := ![seed002, seed003, seed010, seed021, seed022, seed051, seed052, seed068, seed146, seed156, seed157]
  tree := fork 0 [(33, fork 7 [(58, fork 8 [(63, fork 4 [(11, fork 5 [(39, fork 6 [(43, fork 1 [(25, fork 9 [(46, fork 10 [(24, leaf)])]), (46, fork 2 [(25, fork 10 [(14, leaf)])])])])]), (43, fork 3 [(11, fork 5 [(7, fork 1 [(17, fork 9 [(46, fork 10 [(28, leaf)])]), (46, fork 2 [(17, fork 10 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0934 : recipe0934.Good 0 2638569 := by decide +kernel

-- (13,935) K720575940530930139
def recipe0935 : Recipe 12 where
  seeds := ![seed003, seed010, seed012, seed022, seed024, seed052, seed054, seed068, seed070, seed154, seed156, seed157]
  tree := fork 7 [(45, fork 8 [(35, fork 3 [(8, fork 0 [(44, fork 1 [(24, fork 2 [(11, fork 5 [(55, fork 6 [(14, fork 9 [(0, leaf)])])])])])]), (11, fork 5 [(55, fork 6 [(15, fork 9 [(48, fork 0 [(27, fork 10 [(44, fork 11 [(24, leaf)])]), (44, fork 1 [(27, fork 11 [(8, leaf)])])])])])]), (55, fork 6 [(7, fork 0 [(19, fork 10 [(44, fork 2 [(11, fork 9 [(48, fork 11 [(24, leaf)])]), (48, fork 4 [(11, fork 11 [(16, leaf)])])])]), (44, fork 1 [(19, fork 2 [(11, fork 9 [(48, fork 11 [(8, leaf)])]), (48, fork 4 [(11, fork 11 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0935 : recipe0935.Good 0 543097 := by decide +kernel

-- (13,936) K720575983329751143
def recipe0936 : Recipe 9 where
  seeds := ![seed009, seed016, seed031, seed040, seed059, seed087, seed090, seed095, seed100]
  tree := fork 0 [(16, fork 1 [(24, fork 2 [(30, fork 3 [(5, fork 4 [(51, fork 5 [(63, fork 6 [(26, fork 7 [(7, fork 8 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0936 : recipe0936.Good 2 3753036 := by decide +kernel

-- (13,937) K720576086525744147
def recipe0937 : Recipe 10 where
  seeds := ![seed009, seed010, seed040, seed044, seed064, seed089, seed090, seed155, seed157, seed195]
  tree := fork 0 [(46, fork 4 [(38, fork 7 [(48, fork 8 [(14, fork 9 [(63, fork 1 [(27, fork 2 [(36, fork 3 [(31, fork 5 [(11, leaf)])])]), (31, fork 2 [(5, fork 5 [(35, fork 6 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0937 : recipe0937.Good 1 2690341 := by decide +kernel

-- (13,938) K720577044328483527
def recipe0938 : Recipe 11 where
  seeds := ![seed003, seed009, seed010, seed016, seed031, seed040, seed059, seed063, seed090, seed099, seed100]
  tree := fork 5 [(5, fork 1 [(16, fork 0 [(31, fork 3 [(24, fork 4 [(30, fork 6 [(51, fork 7 [(49, fork 8 [(26, fork 10 [(43, leaf)])])])])])])]), (43, fork 3 [(9, fork 4 [(54, fork 8 [(11, fork 2 [(16, fork 0 [(31, fork 6 [(51, fork 7 [(49, leaf)])])]), (31, fork 6 [(32, fork 7 [(34, fork 9 [(16, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0938 : recipe0938.Good 2 1660004 := by decide +kernel

-- (13,939) K720616772633363509
def recipe0939 : Recipe 12 where
  seeds := ![seed004, seed006, seed007, seed009, seed023, seed040, seed064, seed066, seed073, seed083, seed157, seed177]
  tree := fork 6 [(34, fork 0 [(35, fork 8 [(63, fork 10 [(0, fork 2 [(17, fork 4 [(42, fork 5 [(21, fork 7 [(23, fork 9 [(27, leaf)])])])]), (27, fork 3 [(17, fork 4 [(11, fork 5 [(52, fork 7 [(54, leaf)])])])])])])])]), (54, fork 2 [(27, fork 3 [(23, fork 4 [(11, fork 5 [(52, fork 1 [(34, fork 0 [(35, fork 8 [(63, fork 10 [(0, leaf)])])]), (35, fork 8 [(33, fork 10 [(30, fork 11 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0939 : recipe0939.Good 1 2688913 := by decide +kernel

def packetsFrom0920To0939 : List Packet :=
  [⟨585468157717253223, 1, 2689394, _, recipe0920, checked0920⟩,
   ⟨594475151955070487, 1, 894085, _, recipe0921, checked0921⟩,
   ⟨594475154168366679, 0, 2638061, _, recipe0922, checked0922⟩,
   ⟨612489549459620919, 1, 872742, _, recipe0923, checked0923⟩,
   ⟨612492409921602067, 1, 640291, _, recipe0924, checked0924⟩,
   ⟨612499496476868629, 1, 857257, _, recipe0925, checked0925⟩,
   ⟨613616119395385365, 2, 1594961, _, recipe0926, checked0926⟩,
   ⟨613616119395385605, 1, 2983045, _, recipe0927, checked0927⟩,
   ⟨613896930658099345, 2, 185450, _, recipe0928, checked0928⟩,
   ⟨621496860380498967, 1, 2987265, _, recipe0929, checked0929⟩,
   ⟨622341182098311939, 1, 609549, _, recipe0930, checked0930⟩,
   ⟨630512743926860307, 1, 886035, _, recipe0931, checked0931⟩,
   ⟨631629933689176325, 1, 855209, _, recipe0932, checked0932⟩,
   ⟨648527709386835381, 1, 118279, _, recipe0933, checked0933⟩,
   ⟨648799821469091285, 0, 2638569, _, recipe0934, checked0934⟩,
   ⟨720575940530930139, 0, 543097, _, recipe0935, checked0935⟩,
   ⟨720575983329751143, 2, 3753036, _, recipe0936, checked0936⟩,
   ⟨720576086525744147, 1, 2690341, _, recipe0937, checked0937⟩,
   ⟨720577044328483527, 2, 1660004, _, recipe0938, checked0938⟩,
   ⟨720616772633363509, 1, 2688913, _, recipe0939, checked0939⟩]

end QubitSettings.Seven.Census.Thirteen
