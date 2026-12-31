import QubitMeasurements.Seven.ThirteenNext0500
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenCheck

namespace QubitSettings.Seven.Census.Thirteen

-- (13,520) K598623968886855
def recipe0520 : Recipe 9 where
  seeds := ![seed009, seed022, seed064, seed066, seed068, seed156, seed157, seed198, seed199]
  tree := fork 0 [(17, fork 1 [(55, fork 2 [(25, fork 3 [(33, fork 4 [(5, fork 5 [(36, fork 6 [(28, fork 7 [(35, fork 8 [(27, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0520 : recipe0520.Good 0 607685 := by decide +kernel

-- (13,521) K599581730406471
def recipe0521 : Recipe 9 where
  seeds := ![seed009, seed022, seed023, seed035, seed040, seed134, seed136, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(55, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(48, fork 6 [(51, fork 7 [(26, fork 8 [(34, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0521 : recipe0521.Good 2 838929 := by decide +kernel

-- (13,522) K634156501569809
def recipe0522 : Recipe 9 where
  seeds := ![seed003, seed009, seed010, seed015, seed016, seed022, seed040, seed063, seed090]
  tree := fork 0 [(32, fork 1 [(47, fork 2 [(30, fork 3 [(51, fork 4 [(56, fork 5 [(54, fork 6 [(5, fork 7 [(6, fork 8 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0522 : recipe0522.Good 2 644196 := by decide +kernel

-- (13,523) K668580379509783
def recipe0523 : Recipe 12 where
  seeds := ![seed009, seed022, seed068, seed154, seed155, seed156, seed157, seed199, seed228, seed246, seed284, seed286]
  tree := fork 2 [(29, fork 7 [(58, fork 9 [(25, fork 6 [(12, fork 0 [(46, fork 1 [(55, fork 3 [(38, fork 4 [(28, fork 10 [(63, leaf)])])])])]), (28, fork 0 [(43, fork 3 [(54, fork 5 [(46, fork 10 [(47, fork 11 [(55, leaf)])])])]), (46, fork 1 [(43, fork 3 [(38, fork 10 [(47, fork 11 [(12, leaf)])])])]), (47, fork 1 [(43, fork 3 [(48, fork 5 [(46, fork 11 [(63, leaf)])])])])])])])]), (58, fork 8 [(29, fork 9 [(27, fork 6 [(14, fork 0 [(46, fork 1 [(55, fork 3 [(38, fork 4 [(30, fork 10 [(63, leaf)])])])])]), (30, fork 0 [(43, fork 3 [(54, fork 5 [(46, fork 10 [(47, fork 11 [(55, leaf)])])])]), (46, fork 1 [(43, fork 3 [(38, fork 10 [(47, fork 11 [(14, leaf)])])])]), (47, fork 1 [(43, fork 3 [(48, fork 5 [(46, fork 11 [(63, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0523 : recipe0523.Good 0 2640967 := by decide +kernel

-- (13,524) K704245787870411
def recipe0524 : Recipe 11 where
  seeds := ![seed003, seed010, seed012, seed024, seed040, seed044, seed064, seed072, seed082, seed089, seed090]
  tree := fork 2 [(48, fork 7 [(63, fork 0 [(19, fork 3 [(26, fork 4 [(37, fork 5 [(16, fork 6 [(18, fork 8 [(46, fork 9 [(3, leaf)])])])])])]), (46, fork 3 [(14, fork 6 [(41, fork 1 [(16, fork 4 [(4, fork 9 [(43, fork 10 [(19, leaf)])])]), (19, fork 4 [(37, fork 5 [(16, fork 9 [(3, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0524 : recipe0524.Good 1 2689396 := by decide +kernel

-- (13,525) K844429225767353
def recipe0525 : Recipe 9 where
  seeds := ![seed006, seed007, seed009, seed011, seed023, seed053, seed063, seed078, seed157]
  tree := fork 0 [(35, fork 1 [(27, fork 2 [(23, fork 3 [(52, fork 4 [(9, fork 5 [(5, fork 6 [(61, fork 7 [(62, fork 8 [(0, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0525 : recipe0525.Good 2 1056537 := by decide +kernel

-- (13,526) K844431373152555
def recipe0526 : Recipe 11 where
  seeds := ![seed009, seed023, seed035, seed040, seed050, seed064, seed136, seed153, seed157, seed164, seed166]
  tree := fork 7 [(63, fork 3 [(37, fork 0 [(19, fork 1 [(15, fork 2 [(27, fork 5 [(50, fork 6 [(51, fork 8 [(26, fork 10 [(53, leaf)])])])])])])]), (53, fork 5 [(34, fork 6 [(35, fork 0 [(23, fork 1 [(42, fork 2 [(27, fork 4 [(37, fork 8 [(26, leaf)])])])]), (42, fork 2 [(11, fork 4 [(15, fork 8 [(10, fork 9 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0526 : recipe0526.Good 1 2958609 := by decide +kernel

-- (13,527) K844442110191367
def recipe0527 : Recipe 11 where
  seeds := ![seed007, seed009, seed021, seed022, seed023, seed051, seed053, seed064, seed156, seed157, seed228]
  tree := fork 7 [(61, fork 8 [(32, fork 9 [(30, fork 10 [(1, fork 0 [(19, fork 2 [(27, fork 3 [(23, fork 4 [(43, fork 6 [(7, leaf)])]), (43, fork 5 [(23, fork 6 [(15, leaf)])])])]), (27, fork 1 [(19, fork 3 [(11, fork 5 [(55, fork 6 [(15, leaf)])]), (55, fork 4 [(11, fork 6 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0527 : recipe0527.Good 1 83547 := by decide +kernel

-- (13,528) K844442113242373
def recipe0528 : Recipe 10 where
  seeds := ![seed006, seed007, seed009, seed035, seed040, seed063, seed064, seed157, seed166, seed228]
  tree := fork 5 [(49, fork 6 [(50, fork 9 [(1, fork 0 [(35, fork 1 [(39, fork 2 [(40, fork 3 [(59, fork 4 [(60, fork 7 [(30, leaf)])])])])]), (39, fork 2 [(19, fork 3 [(27, fork 4 [(37, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0528 : recipe0528.Good 1 857859 := by decide +kernel

-- (13,529) K844446407094375
def recipe0529 : Recipe 11 where
  seeds := ![seed003, seed009, seed010, seed022, seed064, seed068, seed154, seed155, seed156, seed157, seed199]
  tree := fork 3 [(55, fork 4 [(57, fork 5 [(5, fork 10 [(3, fork 1 [(46, fork 2 [(31, fork 6 [(36, fork 7 [(47, fork 9 [(12, leaf)])])])]), (47, fork 6 [(48, fork 0 [(31, fork 8 [(46, fork 9 [(28, leaf)])]), (46, fork 2 [(31, fork 9 [(12, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0529 : recipe0529.Good 0 609381 := by decide +kernel

-- (13,530) K844459306734051
def recipe0530 : Recipe 9 where
  seeds := ![seed009, seed016, seed023, seed031, seed035, seed040, seed064, seed157, seed166]
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(62, fork 4 [(27, fork 5 [(37, fork 6 [(50, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0530 : recipe0530.Good 1 1934609 := by decide +kernel

-- (13,531) K844463585901337
def recipe0531 : Recipe 9 where
  seeds := ![seed009, seed016, seed022, seed023, seed035, seed037, seed040, seed064, seed066]
  tree := fork 0 [(17, fork 1 [(56, fork 2 [(55, fork 3 [(15, fork 4 [(27, fork 5 [(35, fork 6 [(5, fork 7 [(34, fork 8 [(26, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0531 : recipe0531.Good 1 902544 := by decide +kernel

-- (13,532) K844493650283607
def recipe0532 : Recipe 10 where
  seeds := ![seed002, seed003, seed010, seed018, seed022, seed064, seed068, seed156, seed157, seed199]
  tree := fork 0 [(33, fork 3 [(51, fork 4 [(52, fork 5 [(57, fork 6 [(5, fork 9 [(3, fork 1 [(17, fork 7 [(46, fork 8 [(28, leaf)])]), (46, fork 2 [(17, fork 8 [(4, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0532 : recipe0532.Good 0 614629 := by decide +kernel

-- (13,533) K844562373636195
def recipe0533 : Recipe 9 where
  seeds := ![seed009, seed022, seed023, seed035, seed040, seed064, seed066, seed157, seed169]
  tree := fork 0 [(17, fork 1 [(55, fork 2 [(15, fork 3 [(27, fork 4 [(60, fork 5 [(34, fork 6 [(33, fork 7 [(24, fork 8 [(7, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0533 : recipe0533.Good 1 869529 := by decide +kernel

-- (13,534) K845528745775303
def recipe0534 : Recipe 9 where
  seeds := ![seed022, seed035, seed040, seed063, seed064, seed089, seed090, seed157, seed208]
  tree := fork 0 [(23, fork 1 [(59, fork 2 [(5, fork 3 [(17, fork 4 [(50, fork 5 [(35, fork 6 [(19, fork 7 [(16, fork 8 [(15, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0534 : recipe0534.Good 1 872725 := by decide +kernel

-- (13,535) K848844485178883
def recipe0535 : Recipe 10 where
  seeds := ![seed009, seed013, seed022, seed023, seed035, seed040, seed064, seed066, seed155, seed157]
  tree := fork 2 [(55, fork 4 [(59, fork 5 [(60, fork 6 [(34, fork 7 [(33, fork 0 [(17, fork 1 [(48, fork 3 [(46, fork 9 [(24, leaf)])])]), (46, fork 1 [(15, fork 8 [(17, fork 9 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0535 : recipe0535.Good 1 871569 := by decide +kernel

-- (13,536) K1125906550630973
def recipe0536 : Recipe 11 where
  seeds := ![seed009, seed022, seed023, seed063, seed064, seed068, seed076, seed156, seed157, seed199, seed202]
  tree := fork 7 [(36, fork 8 [(28, fork 2 [(13, fork 0 [(47, fork 1 [(54, fork 3 [(57, fork 6 [(5, fork 9 [(50, fork 10 [(15, leaf)])])])])])]), (15, fork 0 [(47, fork 9 [(27, fork 1 [(54, fork 3 [(57, fork 5 [(13, fork 6 [(55, leaf)])])]), (55, fork 3 [(49, fork 4 [(54, fork 5 [(5, leaf)])])])])])]), (47, fork 9 [(19, fork 10 [(15, fork 1 [(23, fork 3 [(17, fork 4 [(54, fork 5 [(5, leaf)])])]), (54, fork 3 [(57, fork 5 [(13, fork 6 [(23, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0536 : recipe0536.Good 0 611413 := by decide +kernel

-- (13,537) K1125917103829433
def recipe0537 : Recipe 11 where
  seeds := ![seed004, seed006, seed007, seed009, seed021, seed022, seed064, seed066, seed155, seed157, seed228]
  tree := fork 8 [(48, fork 9 [(14, fork 10 [(5, fork 0 [(33, fork 1 [(35, fork 6 [(61, fork 2 [(36, fork 3 [(44, fork 5 [(55, leaf)])]), (44, fork 4 [(36, fork 5 [(40, leaf)])])])])]), (35, fork 6 [(34, fork 7 [(33, fork 2 [(36, fork 3 [(46, fork 5 [(55, leaf)])]), (46, fork 4 [(36, fork 5 [(42, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0537 : recipe0537.Good 1 85891 := by decide +kernel

-- (13,538) K1125927020142647
def recipe0538 : Recipe 10 where
  seeds := ![seed003, seed010, seed021, seed022, seed040, seed064, seed090, seed154, seed156, seed157]
  tree := fork 2 [(39, fork 3 [(43, fork 4 [(5, fork 5 [(57, fork 6 [(3, fork 7 [(48, fork 0 [(31, fork 8 [(46, fork 9 [(30, leaf)])]), (46, fork 1 [(31, fork 9 [(14, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0538 : recipe0538.Good 1 608869 := by decide +kernel

-- (13,539) K1125928901287959
def recipe0539 : Recipe 10 where
  seeds := ![seed007, seed009, seed021, seed022, seed068, seed071, seed147, seed155, seed157, seed199]
  tree := fork 4 [(29, fork 5 [(33, fork 6 [(63, fork 7 [(48, fork 8 [(12, fork 9 [(3, fork 0 [(38, fork 1 [(46, fork 3 [(9, leaf)])]), (46, fork 2 [(38, fork 3 [(40, leaf)])])])])])])])])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem checked0539 : recipe0539.Good 0 2641541 := by decide +kernel

def packetsFrom0520To0539 : List Packet :=
  [⟨598623968886855, 0, 607685, _, recipe0520, checked0520⟩,
   ⟨599581730406471, 2, 838929, _, recipe0521, checked0521⟩,
   ⟨634156501569809, 2, 644196, _, recipe0522, checked0522⟩,
   ⟨668580379509783, 0, 2640967, _, recipe0523, checked0523⟩,
   ⟨704245787870411, 1, 2689396, _, recipe0524, checked0524⟩,
   ⟨844429225767353, 2, 1056537, _, recipe0525, checked0525⟩,
   ⟨844431373152555, 1, 2958609, _, recipe0526, checked0526⟩,
   ⟨844442110191367, 1, 83547, _, recipe0527, checked0527⟩,
   ⟨844442113242373, 1, 857859, _, recipe0528, checked0528⟩,
   ⟨844446407094375, 0, 609381, _, recipe0529, checked0529⟩,
   ⟨844459306734051, 1, 1934609, _, recipe0530, checked0530⟩,
   ⟨844463585901337, 1, 902544, _, recipe0531, checked0531⟩,
   ⟨844493650283607, 0, 614629, _, recipe0532, checked0532⟩,
   ⟨844562373636195, 1, 869529, _, recipe0533, checked0533⟩,
   ⟨845528745775303, 1, 872725, _, recipe0534, checked0534⟩,
   ⟨848844485178883, 1, 871569, _, recipe0535, checked0535⟩,
   ⟨1125906550630973, 0, 611413, _, recipe0536, checked0536⟩,
   ⟨1125917103829433, 1, 85891, _, recipe0537, checked0537⟩,
   ⟨1125927020142647, 1, 608869, _, recipe0538, checked0538⟩,
   ⟨1125928901287959, 0, 2641541, _, recipe0539, checked0539⟩]

end QubitSettings.Seven.Census.Thirteen
