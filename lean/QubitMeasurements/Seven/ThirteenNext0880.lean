import QubitMeasurements.Seven.ThirteenNext0860
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,880) K360289091180298983
def recipe0880 : Recipe 10 where
  seeds := ![seed003, seed010, seed016, seed022, seed031, seed040, seed063, seed090, seed113, seed123]
  tree := fork 0 [(32, fork 2 [(56, fork 3 [(55, fork 1 [(16, fork 4 [(30, fork 5 [(5, fork 6 [(49, fork 7 [(26, fork 9 [(1, leaf)])])])])]), (26, fork 4 [(30, fork 5 [(37, fork 6 [(2, fork 8 [(16, fork 9 [(3, leaf)])])])])]), (30, fork 5 [(4, fork 6 [(14, fork 7 [(26, fork 8 [(16, fork 9 [(62, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0880 : recipe0880.Good 2 1675366 := by decide +kernel

-- (13,881) K432346685247598949
def recipe0881 : Recipe 10 where
  seeds := ![seed009, seed016, seed023, seed035, seed040, seed064, seed066, seed067, seed153, seed157]
  tree := fork 0 [(17, fork 3 [(27, fork 4 [(53, fork 5 [(34, fork 1 [(24, fork 2 [(14, fork 6 [(30, fork 7 [(56, fork 8 [(0, leaf)])])])]), (56, fork 2 [(15, fork 6 [(33, fork 8 [(63, fork 9 [(24, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0881 : recipe0881.Good 1 2983057 := by decide +kernel

-- (13,882) K432629238248571761
def recipe0882 : Recipe 10 where
  seeds := ![seed009, seed045, seed154, seed155, seed156, seed157, seed227, seed228, seed246, seed272]
  tree := fork 1 [(58, fork 6 [(33, fork 7 [(29, fork 8 [(3, fork 9 [(63, fork 0 [(23, fork 2 [(54, fork 4 [(46, fork 5 [(30, leaf)])])]), (46, fork 2 [(38, fork 3 [(23, fork 5 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0882 : recipe0882.Good 0 2231495 := by decide +kernel

-- (13,883) K576460762186842139
def recipe0883 : Recipe 12 where
  seeds := ![seed003, seed010, seed021, seed022, seed064, seed065, seed068, seed070, seed156, seed157, seed198, seed199]
  tree := fork 2 [(37, fork 3 [(55, fork 4 [(45, fork 5 [(39, fork 7 [(5, fork 10 [(3, fork 0 [(19, fork 8 [(44, fork 9 [(30, leaf)])]), (44, fork 1 [(19, fork 9 [(12, leaf)])])])])])])])]), (39, fork 3 [(55, fork 4 [(57, fork 6 [(5, fork 10 [(35, fork 11 [(37, fork 0 [(31, fork 8 [(44, fork 9 [(28, leaf)])]), (44, fork 1 [(31, fork 9 [(12, leaf)])])])])]), (37, fork 7 [(5, fork 10 [(3, fork 0 [(19, fork 8 [(44, fork 9 [(30, leaf)])]), (44, fork 1 [(19, fork 9 [(12, leaf)])])])])])])])]), (55, fork 4 [(41, fork 5 [(39, fork 6 [(5, fork 10 [(43, fork 11 [(37, fork 0 [(23, fork 8 [(44, fork 9 [(20, leaf)])]), (44, fork 1 [(23, fork 9 [(12, leaf)])])])])]), (37, fork 7 [(5, fork 10 [(3, fork 0 [(19, fork 8 [(44, fork 9 [(30, leaf)])]), (44, fork 1 [(19, fork 9 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0883 : recipe0883.Good 0 607077 := by decide +kernel

-- (13,884) K576460764534865931
def recipe0884 : Recipe 11 where
  seeds := ![seed007, seed009, seed010, seed021, seed022, seed051, seed052, seed068, seed076, seed157, seed199]
  tree := fork 7 [(13, fork 8 [(49, fork 9 [(12, fork 10 [(3, fork 2 [(25, fork 1 [(47, fork 4 [(9, fork 5 [(39, fork 6 [(31, leaf)])])])]), (31, fork 5 [(7, fork 0 [(25, fork 1 [(47, fork 4 [(9, leaf)])]), (47, fork 3 [(25, fork 4 [(41, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0884 : recipe0884.Good 0 546349 := by decide +kernel

-- (13,885) K576460770439596829
def recipe0885 : Recipe 12 where
  seeds := ![seed003, seed010, seed021, seed022, seed051, seed052, seed068, seed076, seed156, seed157, seed199, seed213]
  tree := fork 6 [(13, fork 7 [(49, fork 3 [(9, fork 4 [(39, fork 5 [(28, fork 0 [(25, fork 8 [(12, fork 10 [(24, fork 11 [(41, leaf)])])])]), (41, fork 10 [(3, fork 0 [(25, fork 8 [(44, fork 9 [(28, leaf)])]), (44, fork 1 [(25, fork 9 [(12, leaf)])])])])])]), (41, fork 2 [(9, fork 4 [(7, fork 10 [(3, fork 0 [(31, fork 8 [(44, fork 9 [(28, leaf)])]), (44, fork 1 [(31, fork 9 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0885 : recipe0885.Good 0 545389 := by decide +kernel

-- (13,886) K576460775937146919
def recipe0886 : Recipe 10 where
  seeds := ![seed009, seed016, seed022, seed040, seed064, seed089, seed090, seed095, seed157, seed210]
  tree := fork 0 [(47, fork 2 [(55, fork 3 [(5, fork 5 [(35, fork 6 [(27, fork 4 [(25, fork 7 [(56, fork 8 [(24, fork 9 [(50, leaf)])])]), (50, fork 1 [(25, fork 7 [(7, fork 8 [(30, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0886 : recipe0886.Good 1 640269 := by decide +kernel

-- (13,887) K576461448239123739
def recipe0887 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed051, seed068, seed076, seed156, seed157, seed199]
  tree := fork 4 [(7, fork 5 [(13, fork 6 [(49, fork 7 [(32, fork 8 [(28, fork 9 [(3, fork 0 [(25, fork 1 [(47, fork 3 [(9, leaf)])]), (47, fork 2 [(25, fork 3 [(41, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0887 : recipe0887.Good 0 546381 := by decide +kernel

-- (13,888) K576462957773357787
def recipe0888 : Recipe 12 where
  seeds := ![seed006, seed007, seed009, seed016, seed035, seed040, seed064, seed130, seed134, seed155, seed157, seed166]
  tree := fork 10 [(14, fork 4 [(27, fork 5 [(37, fork 8 [(59, fork 0 [(34, fork 2 [(46, fork 3 [(57, fork 7 [(39, fork 9 [(50, leaf)])])])]), (39, fork 2 [(46, fork 3 [(56, fork 6 [(34, fork 9 [(26, leaf)])])])]), (46, fork 3 [(40, fork 6 [(34, fork 7 [(39, fork 9 [(19, leaf)])])])])])])]), (57, fork 0 [(34, fork 1 [(27, fork 2 [(40, fork 5 [(61, fork 7 [(56, fork 8 [(59, fork 9 [(50, leaf)])])])])])])]), (59, fork 1 [(27, fork 5 [(53, fork 0 [(34, fork 2 [(42, fork 3 [(57, fork 7 [(35, fork 9 [(50, leaf)])])])]), (35, fork 2 [(42, fork 3 [(56, fork 6 [(34, fork 9 [(48, leaf)])])])]), (42, fork 3 [(40, fork 6 [(34, fork 7 [(35, fork 9 [(23, leaf)])])])])])])])]), (26, fork 0 [(39, fork 2 [(19, fork 3 [(56, fork 4 [(27, fork 5 [(37, fork 6 [(50, fork 8 [(48, fork 11 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0888 : recipe0888.Good 1 888577 := by decide +kernel

-- (13,889) K576465236419543063
def recipe0889 : Recipe 11 where
  seeds := ![seed009, seed010, seed016, seed035, seed040, seed044, seed064, seed136, seed157, seed164, seed166]
  tree := fork 2 [(56, fork 4 [(37, fork 6 [(50, fork 7 [(51, fork 0 [(19, fork 3 [(27, fork 5 [(31, fork 8 [(26, fork 10 [(47, leaf)])])])]), (47, fork 1 [(19, fork 3 [(11, fork 5 [(53, fork 8 [(10, leaf)])])])])])])]), (53, fork 0 [(42, fork 1 [(31, fork 3 [(11, fork 6 [(34, fork 7 [(35, fork 8 [(10, fork 9 [(37, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0889 : recipe0889.Good 1 894241 := by decide +kernel

-- (13,890) K576470373063918237
def recipe0890 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed023, seed031, seed040, seed059, seed090, seed100]
  tree := fork 0 [(16, fork 1 [(24, fork 2 [(55, fork 3 [(15, fork 4 [(30, fork 5 [(5, fork 6 [(51, fork 7 [(26, fork 8 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0890 : recipe0890.Good 2 1688660 := by decide +kernel

-- (13,891) K576470648085611281
def recipe0891 : Recipe 11 where
  seeds := ![seed007, seed009, seed010, seed021, seed022, seed068, seed149, seed152, seed155, seed157, seed228]
  tree := fork 2 [(31, fork 5 [(61, fork 10 [(1, fork 6 [(48, fork 7 [(56, fork 9 [(6, fork 0 [(38, fork 1 [(46, fork 4 [(54, leaf)])]), (46, fork 3 [(38, fork 4 [(43, leaf)])])])])]), (56, fork 8 [(48, fork 9 [(14, fork 0 [(38, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(38, fork 4 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0891 : recipe0891.Good 0 577059 := by decide +kernel

-- (13,892) K576470652205171901
def recipe0892 : Recipe 11 where
  seeds := ![seed009, seed035, seed040, seed064, seed134, seed136, seed155, seed157, seed164, seed166, seed169]
  tree := fork 10 [(7, fork 1 [(11, fork 0 [(42, fork 2 [(53, fork 3 [(34, fork 5 [(35, fork 6 [(48, fork 7 [(10, fork 8 [(27, leaf)])])])])])])]), (27, fork 2 [(37, fork 5 [(51, fork 0 [(19, fork 3 [(50, fork 4 [(48, fork 7 [(26, fork 9 [(46, leaf)])])])]), (46, fork 3 [(34, fork 4 [(11, fork 6 [(19, fork 7 [(10, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0892 : recipe0892.Good 1 863497 := by decide +kernel

-- (13,893) K576470661933844817
def recipe0893 : Recipe 9 where
  seeds := ![seed009, seed040, seed063, seed064, seed088, seed090, seed157, seed195, seed210]
  tree := fork 0 [(43, fork 1 [(5, fork 2 [(49, fork 3 [(9, fork 4 [(51, fork 5 [(11, fork 6 [(24, fork 7 [(63, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0893 : recipe0893.Good 1 2700301 := by decide +kernel

-- (13,894) K576504870326370323
def recipe0894 : Recipe 10 where
  seeds := ![seed009, seed016, seed040, seed062, seed063, seed064, seed066, seed090, seed095, seed103]
  tree := fork 1 [(24, fork 2 [(4, fork 7 [(27, fork 8 [(7, fork 9 [(63, fork 0 [(43, fork 3 [(30, fork 4 [(46, fork 5 [(54, leaf)])])]), (46, fork 3 [(14, fork 5 [(38, fork 6 [(43, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0894 : recipe0894.Good 1 2725004 := by decide +kernel

-- (13,895) K576546531390390871
def recipe0895 : Recipe 14 where
  seeds := ![seed003, seed010, seed018, seed022, seed029, seed042, seed045, seed052, seed092, seed096, seed150, seed156, seed157, seed188]
  tree := fork 4 [(5, fork 2 [(13, fork 3 [(52, fork 8 [(59, fork 9 [(7, fork 10 [(56, fork 0 [(29, fork 11 [(38, fork 12 [(28, leaf)])]), (38, fork 1 [(29, fork 12 [(4, leaf)])])])])])])])]), (7, fork 8 [(3, fork 10 [(56, fork 0 [(29, fork 11 [(38, fork 12 [(28, fork 2 [(13, fork 3 [(54, fork 6 [(5, leaf)])]), (54, fork 5 [(13, fork 6 [(52, leaf)])])])])]), (38, fork 1 [(29, fork 12 [(6, fork 2 [(13, fork 3 [(54, fork 6 [(5, leaf)])]), (54, fork 5 [(13, fork 6 [(52, leaf)])])])])])])])]), (29, fork 8 [(25, fork 11 [(38, fork 12 [(28, fork 9 [(7, fork 10 [(56, fork 2 [(13, fork 3 [(54, fork 6 [(5, leaf)])]), (54, fork 5 [(13, fork 6 [(52, leaf)])])])]), (54, fork 5 [(13, fork 6 [(52, fork 10 [(9, fork 13 [(7, leaf)])])])])])])])]), (56, fork 2 [(9, fork 5 [(13, fork 6 [(11, fork 7 [(52, fork 9 [(3, fork 0 [(25, fork 11 [(38, fork 12 [(24, leaf)])]), (38, fork 1 [(25, fork 12 [(14, leaf)])])])])]), (52, fork 8 [(11, fork 9 [(7, fork 0 [(29, fork 11 [(38, fork 12 [(28, leaf)])]), (38, fork 1 [(29, fork 12 [(14, leaf)])])])])])])]), (13, fork 3 [(9, fork 6 [(5, fork 8 [(59, fork 9 [(7, fork 0 [(29, fork 11 [(38, fork 12 [(28, leaf)])]), (38, fork 1 [(29, fork 12 [(14, leaf)])])])])]), (59, fork 7 [(5, fork 9 [(3, fork 0 [(25, fork 11 [(38, fork 12 [(24, leaf)])]), (38, fork 1 [(25, fork 12 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0895 : recipe0895.Good 0 188525 := by decide +kernel

-- (13,896) K576601489842211555
def recipe0896 : Recipe 9 where
  seeds := ![seed009, seed022, seed023, seed035, seed040, seed063, seed064, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(55, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(49, fork 6 [(50, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0896 : recipe0896.Good 1 873745 := by decide +kernel

def packetsFrom0880To0896 : List Packet :=
  [⟨360289091180298983, 2, 1675366, _, recipe0880, checked0880⟩,
   ⟨432346685247598949, 1, 2983057, _, recipe0881, checked0881⟩,
   ⟨432629238248571761, 0, 2231495, _, recipe0882, checked0882⟩,
   ⟨576460762186842139, 0, 607077, _, recipe0883, checked0883⟩,
   ⟨576460764534865931, 0, 546349, _, recipe0884, checked0884⟩,
   ⟨576460770439596829, 0, 545389, _, recipe0885, checked0885⟩,
   ⟨576460775937146919, 1, 640269, _, recipe0886, checked0886⟩,
   ⟨576461448239123739, 0, 546381, _, recipe0887, checked0887⟩,
   ⟨576462957773357787, 1, 888577, _, recipe0888, checked0888⟩,
   ⟨576465236419543063, 1, 894241, _, recipe0889, checked0889⟩,
   ⟨576470373063918237, 2, 1688660, _, recipe0890, checked0890⟩,
   ⟨576470648085611281, 0, 577059, _, recipe0891, checked0891⟩,
   ⟨576470652205171901, 1, 863497, _, recipe0892, checked0892⟩,
   ⟨576470661933844817, 1, 2700301, _, recipe0893, checked0893⟩,
   ⟨576504870326370323, 1, 2725004, _, recipe0894, checked0894⟩,
   ⟨576546531390390871, 0, 188525, _, recipe0895, checked0895⟩,
   ⟨576601489842211555, 1, 873745, _, recipe0896, checked0896⟩]

end QubitSettings.Seven.Census.Thirteen
