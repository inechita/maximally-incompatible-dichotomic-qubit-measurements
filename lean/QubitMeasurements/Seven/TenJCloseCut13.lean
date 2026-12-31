import QubitMeasurements.Seven.TenJLastBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness283 : List (Row 7) := [(1,![-4859,2372,-2095,6325,6999,-3245,883]), (1,![-551,-7212,6655,5194,-4191,-1174,1216]), (1,![-1083,4334,-6001,-1003,-5378,-9383,7404]), (1,![-8653,-4851,-3909,-5655,-2119,-153,-6549])]

theorem check283_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,16,17,23,36,40,43,44,76,94,99]) witness283 := by
  decide +kernel

def rows283_0 : PaidTree.Certified ledger witness283 :=
  PaidTree.certify check283_0

def face283 : Ticket ledger :=
  PaidTree.finishCover rows283_0 653632416300544538617579770224 (by decide +kernel)

def witness273 : List (Row 7) := [(1,![3438,-313,5473,5130,1566,3366,1698]), (1,![2068,-486,3898,6187,-4792,-8023,8521]), (1,![8177,8233,3435,5947,5758,4829,4457]), (1,![-4123,5643,-6559,8,6435,-974,-2148])]

theorem check273_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,25,30,35,39,41,43,88,93,97,102,104,154,322,456]) witness273 := by
  decide +kernel

def rows273_0 : PaidTree.Certified ledger witness273 :=
  PaidTree.certify check273_0

theorem check273_1 :
    Thirteen.Loss.Test (select ledger ![464]) witness273 := by
  decide +kernel

def rows273_1 : PaidTree.Certified ledger witness273 :=
  PaidTree.certify check273_1

def face273 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows273_0 rows273_1) 47820173348856568543021111968567594324194780946288173505680132764579444721765134582294851035193848256623414494016981411593721628349696054640 (by decide +kernel)

def witness287 : List (Row 7) := [(1,![-7026,-2287,-4140,-793,-4594,-7141,1429]), (1,![-4364,1334,-348,6512,8576,-61,-1510]), (1,![-1318,8325,-9004,-4072,2019,-3900,2142]), (1,![-5460,-4863,-1278,-6352,1112,5810,-9542])]

theorem check287_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,23,36,40,43,44,47]) witness287 := by
  decide +kernel

def rows287_0 : PaidTree.Certified ledger witness287 :=
  PaidTree.certify check287_0

def face287 : Ticket ledger :=
  PaidTree.finishCover rows287_0 168294006927728 (by decide +kernel)

def witness452 : List (Row 7) := [(1,![4065,-921,-1563,-7384,-4138,2806,-2736]), (1,![-1741,-2434,-1445,-3571,3199,6263,-8399]), (1,![8927,-6480,6940,-3598,-7494,3609,1674]), (1,![850,7155,-6875,-4442,-4054,-6312,4373])]

theorem check452_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,8,10,12,13,17,19,23,24,25,29,32,36,39,40,42,49,58]) witness452 := by
  decide +kernel

def rows452_0 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_0

theorem check452_1 :
    Thirteen.Loss.Test (select ledger ![66,75,93,103,106,115,117,118,119,120,121,123,124,125,126,127,129,135,136,138]) witness452 := by
  decide +kernel

def rows452_1 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_1

theorem check452_2 :
    Thirteen.Loss.Test (select ledger ![139,140,142,143,144,145,146,147,148,149,150,151,152,157,158,159,162,163,168,169]) witness452 := by
  decide +kernel

def rows452_2 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_2

theorem check452_3 :
    Thirteen.Loss.Test (select ledger ![171,172,174,175,176,177,178,189,190,192,194,195,196,197,198,199,200,201,202,203]) witness452 := by
  decide +kernel

def rows452_3 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_3


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check452_4 :
    Thirteen.Loss.Test (select ledger ![204,205,208,209,210,211,214,215,216,217,219,220,221,222,223,224,229,230,231,233]) witness452 := by
  decide +kernel

def rows452_4 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_4

theorem check452_5 :
    Thirteen.Loss.Test (select ledger ![234,239,240,242,244,245,248,255,256,257,258,261,263,264,269,273,274,277,278,280]) witness452 := by
  decide +kernel

def rows452_5 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_5

theorem check452_6 :
    Thirteen.Loss.Test (select ledger ![283,284,286,287,291,292,293,294,299,300,301,302,303,305,310,312,313,314,318,319]) witness452 := by
  decide +kernel

def rows452_6 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_6

theorem check452_7 :
    Thirteen.Loss.Test (select ledger ![320,324,327,328,331,332,341,343,347,355,363,364,367,368,369,370,373,378,379,380]) witness452 := by
  decide +kernel

def rows452_7 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_7

theorem check452_8 :
    Thirteen.Loss.Test (select ledger ![381,382,385,386,387,388,389,390,391,411,412,422,423,424,425,427,428,429,430,431]) witness452 := by
  decide +kernel

def rows452_8 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_8

theorem check452_9 :
    Thirteen.Loss.Test (select ledger ![432,433,434,435,436,437,441,442,443,444,445,446,447,448,449,455,467,468,469,470]) witness452 := by
  decide +kernel

def rows452_9 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_9

theorem check452_10 :
    Thirteen.Loss.Test (select ledger ![471,472,473,474,475,476,477,478,479,480,488,489,490,491,492,494,495,496,497,500]) witness452 := by
  decide +kernel

def rows452_10 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_10


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check452_11 :
    Thirteen.Loss.Test (select ledger ![501,507,509,512,515,516,517,519,520,521,522,523,524,526,527,529,532,536,537,539]) witness452 := by
  decide +kernel

def rows452_11 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_11

theorem check452_12 :
    Thirteen.Loss.Test (select ledger ![540,541,542,543,544,545,547,550,551,552,553,554,555,556,557,559,560,563,564,565]) witness452 := by
  decide +kernel

def rows452_12 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_12

theorem check452_13 :
    Thirteen.Loss.Test (select ledger ![566,567,572,574,575,576,577,578]) witness452 := by
  decide +kernel

def rows452_13 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_13

def face452 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union (PaidTree.union rows452_0 (PaidTree.union rows452_1 rows452_2)) (PaidTree.union (PaidTree.union rows452_3 rows452_4) (PaidTree.union rows452_5 rows452_6))) (PaidTree.union (PaidTree.union rows452_7 (PaidTree.union rows452_8 rows452_9)) (PaidTree.union (PaidTree.union rows452_10 rows452_11) (PaidTree.union rows452_12 rows452_13)))) 1933211305628643186605109056897585985476966208300216758536973913766284255762811161232106776087729373738351521534730390767196219317100350822016697072066843854181768511932216632 (by decide +kernel)

def witness290 : List (Row 7) := [(1,![-9047,-5019,-2553,-2136,-702,-635,-4716]), (1,![1653,-1762,-1596,-8836,-3597,4872,-5025]), (1,![932,4557,-6805,-3821,-7536,-7982,7061]), (1,![-3810,7135,-6678,1652,5453,-3481,1616])]

theorem check290_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,32,36,40,58,117,119,120,121,135,369,469,475,476,478]) witness290 := by
  decide +kernel

def rows290_0 : PaidTree.Certified ledger witness290 :=
  PaidTree.certify check290_0

theorem check290_1 :
    Thirteen.Loss.Test (select ledger ![479]) witness290 := by
  decide +kernel

def rows290_1 : PaidTree.Certified ledger witness290 :=
  PaidTree.certify check290_1

def face290 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows290_0 rows290_1) 2635499630613452425809951958160345217414410870763030218396234688558657497022987871717981444807185245846211277018338880653150421952133504086061424 (by decide +kernel)

def witness299 : List (Row 7) := [(1,![1570,-8426,7341,-669,-4729,3422,-2387]), (1,![-8484,-2215,-5999,-4742,-2180,-2944,-2902]), (1,![3426,-2296,-60,-8771,-5703,3390,-2383]), (1,![3712,4334,-3175,-311,-6350,-8252,8953])]

theorem check299_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,23,36,40,66,117,118,120,121,126,127,128,129,144,146]) witness299 := by
  decide +kernel

def rows299_0 : PaidTree.Certified ledger witness299 :=
  PaidTree.certify check299_0

theorem check299_1 :
    Thirteen.Loss.Test (select ledger ![152,159,273,300]) witness299 := by
  decide +kernel

def rows299_1 : PaidTree.Certified ledger witness299 :=
  PaidTree.certify check299_1

def face299 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows299_0 rows299_1) 2037035991511586806781954054967674308110210588381054123543952640210733710643362776030916976 (by decide +kernel)

def witness448 : List (Row 7) := [(1,![609,5177,-4263,-2250,327,-2638,1540]), (1,![5523,-61,7956,7084,2259,5258,2522]), (1,![-7680,-2728,-1480,1926,7820,5974,-8782]), (1,![-3177,8106,-4037,6404,5796,-5446,3755])]

theorem check448_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,8,10,12,13,23,24,29,30,32,36,39,42,45,54,55,57,66]) witness448 := by
  decide +kernel

def rows448_0 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_0

theorem check448_1 :
    Thirteen.Loss.Test (select ledger ![75,83,93,101,103,107,109,112,114,115,116,119,122,124,125,126,129,134,135,136]) witness448 := by
  decide +kernel

def rows448_1 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_1


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check448_2 :
    Thirteen.Loss.Test (select ledger ![137,138,139,140,141,142,143,144,145,146,149,150,151,152,154,155,156,157,158,159]) witness448 := by
  decide +kernel

def rows448_2 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_2

theorem check448_3 :
    Thirteen.Loss.Test (select ledger ![160,161,162,166,169,170,173,174,176,178,180,181,182,183,185,187,188,193,194,204]) witness448 := by
  decide +kernel

def rows448_3 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_3

theorem check448_4 :
    Thirteen.Loss.Test (select ledger ![206,208,211,218,219,220,221,226,232,233,234,236,239,243,244,245,248,252,255,259]) witness448 := by
  decide +kernel

def rows448_4 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_4

theorem check448_5 :
    Thirteen.Loss.Test (select ledger ![261,263,273,274,283,285,286,287,288,289,290,292,293,298,299,300,301,302,303,305]) witness448 := by
  decide +kernel

def rows448_5 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_5

theorem check448_6 :
    Thirteen.Loss.Test (select ledger ![310,313,314,316,318,322,324,325,328,330,331,332,333,335,336,338,340,341,350,352]) witness448 := by
  decide +kernel

def rows448_6 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_6

theorem check448_7 :
    Thirteen.Loss.Test (select ledger ![363,364,367,374,375,380,381,384,385,387,388,389,390,391,392,393,394,395,396,398]) witness448 := by
  decide +kernel

def rows448_7 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_7

theorem check448_8 :
    Thirteen.Loss.Test (select ledger ![401,402,404,407,408,409,410,411,415,416,417,418,419,420,421,422,423,424,425,426]) witness448 := by
  decide +kernel

def rows448_8 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_8


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check448_9 :
    Thirteen.Loss.Test (select ledger ![428,429,431,432,438,439,440,441,445,446,448,449,450,451,454,455,467,468,471,474]) witness448 := by
  decide +kernel

def rows448_9 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_9

theorem check448_10 :
    Thirteen.Loss.Test (select ledger ![481,482,483,484,486,507,508,509,513,514,515,517,522,525,526,527,529,531,532,533]) witness448 := by
  decide +kernel

def rows448_10 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_10

theorem check448_11 :
    Thirteen.Loss.Test (select ledger ![535,545,546,548,549,550,553,555,556,558,559,561,563,568,569,570,571,573]) witness448 := by
  decide +kernel

def rows448_11 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_11

def face448 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union (PaidTree.union rows448_0 (PaidTree.union rows448_1 rows448_2)) (PaidTree.union rows448_3 (PaidTree.union rows448_4 rows448_5))) (PaidTree.union (PaidTree.union rows448_6 (PaidTree.union rows448_7 rows448_8)) (PaidTree.union rows448_9 (PaidTree.union rows448_10 rows448_11)))) 45449276079902003644862152561257557128049969488847464261956354126597172306605967061999316671288038381269464140469125498507369789722146933522087824990193180904864825447822680 (by decide +kernel)

def witness300 : List (Row 7) := [(1,![-7821,-5589,1042,1086,3392,2988,-6575]), (1,![1721,-6064,4522,-5471,-865,8775,-7349]), (1,![-369,-4001,-1648,-7257,-9205,-2681,763]), (1,![5974,-3993,8701,4023,-1725,2617,1461])]

theorem check300_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,23,36,117,118,119,126,127,128,129,130,144,146,152,159]) witness300 := by
  decide +kernel

def rows300_0 : PaidTree.Certified ledger witness300 :=
  PaidTree.certify check300_0

theorem check300_1 :
    Thirteen.Loss.Test (select ledger ![273,277,278,279,301]) witness300 := by
  decide +kernel

def rows300_1 : PaidTree.Certified ledger witness300 :=
  PaidTree.certify check300_1

def face300 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows300_0 rows300_1) 4074073667681353590563336797906220939740722294152975902608571879192537629399883718793900400 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![-6618,-8893,5783,3687,5106,7995,-7071]), (1,![3580,80,1656,-293,-3392,-1786,3247]), (1,![6416,-4332,3587,-3736,-7483,3074,523]), (1,![1473,1447,-7135,-8505,-2527,4838,-6257])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,10,12,13,17,19,21,24,25,29,32,36,39,40,42,49]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

theorem check147_1 :
    Thirteen.Loss.Test (select ledger ![54,55,58,66,75,93,103,107,119,123,124,125,129,131,136,138,140,142,143,144]) witness147 := by
  decide +kernel

def rows147_1 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_1


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check147_2 :
    Thirteen.Loss.Test (select ledger ![146,149,158,178,188,189,190,192,194,195,196,197,198,199,200,201,202,203,204,205]) witness147 := by
  decide +kernel

def rows147_2 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_2

theorem check147_3 :
    Thirteen.Loss.Test (select ledger ![206,207,208,209,210,211,212,214,215,216,217,219,220,221,222,223,228,229,230,233]) witness147 := by
  decide +kernel

def rows147_3 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_3

theorem check147_4 :
    Thirteen.Loss.Test (select ledger ![234,239,240,244,245,248,255,256,257,258,261,263,264,281,310,319,322,324,325,327]) witness147 := by
  decide +kernel

def rows147_4 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_4

theorem check147_5 :
    Thirteen.Loss.Test (select ledger ![328,331,332,333,335,341,343,350,351,353,363,370,374,377,380,381,385,387,388,389]) witness147 := by
  decide +kernel

def rows147_5 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_5

theorem check147_6 :
    Thirteen.Loss.Test (select ledger ![391,393,411,422,423,424,425,427,428,429,430,431,432,438,445,446,447,455,490,491]) witness147 := by
  decide +kernel

def rows147_6 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_6

theorem check147_7 :
    Thirteen.Loss.Test (select ledger ![492,493,494,500,507,509,515,516,517,519,522,526,527,532,536,539,540,543,545,547]) witness147 := by
  decide +kernel

def rows147_7 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_7

theorem check147_8 :
    Thirteen.Loss.Test (select ledger ![550,552,553,554,555,556,557,559,563,565,566,572,574]) witness147 := by
  decide +kernel

def rows147_8 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_8

def face147 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union (PaidTree.union rows147_0 rows147_1) (PaidTree.union rows147_2 rows147_3)) (PaidTree.union (PaidTree.union rows147_4 rows147_5) (PaidTree.union rows147_6 (PaidTree.union rows147_7 rows147_8)))) 77686062578107072435893141468402005874779865196561277056798613762588896362743705163188249015544816441075722067841693095034043709166985503308123679802134560127818767738221692 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
