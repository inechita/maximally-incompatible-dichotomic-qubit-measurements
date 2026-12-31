import QubitMeasurements.Seven.TenJoint720Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness465 : List (Row 7) := [(1,![-5910,-2965,1584,-5278,-2825,-3567,-8291]), (1,![-4964,-7589,-6605,-1797,9519,9048,-1137]), (1,![-2827,-4088,-2084,-1304,-829,-1510,-5393]), (1,![-5694,4109,7035,-8197,842,1763,-929])]

theorem check465_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]) witness465 := by
  decide +kernel

def rows465_0 : PaidTree.Certified ledger witness465 :=
  PaidTree.certify check465_0

theorem check465_1 :
    Thirteen.Loss.Test (select ledger ![22,26,27,28,29,30,46,48,49,50,51,52,53,55,56,59,60,61,64,65]) witness465 := by
  decide +kernel

def rows465_1 : PaidTree.Certified ledger witness465 :=
  PaidTree.certify check465_1

theorem check465_2 :
    Thirteen.Loss.Test (select ledger ![66,73,75,76,77,79,80,81,82,83,84,85,90,91,93,94,95,96,97,98]) witness465 := by
  decide +kernel

def rows465_2 : PaidTree.Certified ledger witness465 :=
  PaidTree.certify check465_2

theorem check465_3 :
    Thirteen.Loss.Test (select ledger ![99,100,106,107,110,113,114,117,121,122,123,124,126,141,146,147,149,151,154,155]) witness465 := by
  decide +kernel

def rows465_3 : PaidTree.Certified ledger witness465 :=
  PaidTree.certify check465_3

theorem check465_4 :
    Thirteen.Loss.Test (select ledger ![156,161,162,164,166,167,168,169,171,172,173,177,178,179,180,181,182,183,188,189]) witness465 := by
  decide +kernel

def rows465_4 : PaidTree.Certified ledger witness465 :=
  PaidTree.certify check465_4

theorem check465_5 :
    Thirteen.Loss.Test (select ledger ![190]) witness465 := by
  decide +kernel

def rows465_5 : PaidTree.Certified ledger witness465 :=
  PaidTree.certify check465_5

def face465 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows465_0 (PaidTree.union rows465_1 rows465_2)) (PaidTree.union rows465_3 (PaidTree.union rows465_4 rows465_5))) 2770582763388689712051008548817122461553962137587858538478 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![-461,-3123,-8971,1239,6119,5287,-1308]), (1,![2813,-2167,-2221,4292,-3188,-3269,-892]), (1,![-576,7930,3812,-5659,6572,7668,6659]), (1,![9567,4758,-195,6929,-3031,-1590,7289])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,8,10,11,12,13,14,19,20,79]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

def face1 : Ticket ledger :=
  PaidTree.finishCover rows1_0 604462909807314588958191 (by decide +kernel)

def witness192 : List (Row 7) := [(1,![-1974,3457,1993,-6024,-5011,-1587,-6105]), (1,![-9376,-7109,-9138,-2271,4724,2116,-6944]), (1,![2689,1149,2846,1528,-5362,-4685,-1449]), (1,![-969,6014,2097,-7496,4879,8428,3519])]

theorem check192_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,30]) witness192 := by
  decide +kernel

def rows192_0 : PaidTree.Certified ledger witness192 :=
  PaidTree.certify check192_0

theorem check192_1 :
    Thirteen.Loss.Test (select ledger ![48,50,51,52,56,58,65,75,79,81,83,86,91,94,98,161]) witness192 := by
  decide +kernel

def rows192_1 : PaidTree.Certified ledger witness192 :=
  PaidTree.certify check192_1

def face192 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows192_0 rows192_1) 2923003274661805836746655338986515326357925068779 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![5890,5407,4294,1905,-8527,-4808,-599]), (1,![4739,6947,5693,-480,352,2843,8857]), (1,![6542,-2212,-6253,9051,-1954,-3295,2790]), (1,![-184,4194,-3168,-3767,4829,7610,3659])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,11,12,14,17,19,20,21,22,23,26,33]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

theorem check103_1 :
    Thirteen.Loss.Test (select ledger ![50,51,52,56,75,79,81,85,86,98]) witness103 := by
  decide +kernel

def rows103_1 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_1

def face103 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows103_0 rows103_1) 317031767029301193207105347563 (by decide +kernel)

def witness205 : List (Row 7) := [(1,![-3948,1559,-1966,-5743,8671,9292,2983]), (1,![2521,9225,7715,-5160,-1469,1978,9189]), (1,![-8543,-3446,2644,-5755,4272,1894,-2498]), (1,![2251,-752,-5441,2692,2094,2478,-635])]

theorem check205_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,8,9,10,11,12,13,14,18,19,21,22,24,48,52]) witness205 := by
  decide +kernel

def rows205_0 : PaidTree.Certified ledger witness205 :=
  PaidTree.certify check205_0

theorem check205_1 :
    Thirteen.Loss.Test (select ledger ![79,94,98]) witness205 := by
  decide +kernel

def rows205_1 : PaidTree.Certified ledger witness205 :=
  PaidTree.certify check205_1

def face205 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows205_0 rows205_1) 336720295148538027161777110895 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![4262,-2262,-7496,6511,902,61,1641]), (1,![8055,8844,5035,873,-5709,-751,7072]), (1,![-2237,3882,-575,-5818,8152,9934,6761]), (1,![3453,-1254,-4256,4794,-351,-857,1248])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,8,9,10,11,12,14,17,19,20,22,24,25,28,30]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

theorem check6_1 :
    Thirteen.Loss.Test (select ledger ![32,33,50,51,52,55,67,79,83,88,89,98,138,145,160]) witness6 := by
  decide +kernel

def rows6_1 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_1

def face6 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows6_0 rows6_1) 1461546587270443706808805871752032299138254790511 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![872,7440,1555,-5859,5159,9230,7764]), (1,![-6339,239,8161,-7434,-501,-410,-3637]), (1,![-5721,-5644,-5204,-1640,6977,3005,-4053]), (1,![-5129,-3566,-1971,-2776,4943,2365,-3169])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,8,9,10,11,12,14,21,22,24,26,28,29,50]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

theorem check9_1 :
    Thirteen.Loss.Test (select ledger ![52,65,81,94,98,149,154,161,162,164,168,177,180,181]) witness9 := by
  decide +kernel

def rows9_1 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_1

def face9 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows9_0 rows9_1) 4789454886210667603029433458412038395566475535146049519 (by decide +kernel)

def witness203 : List (Row 7) := [(1,![-4168,-6797,-6,1325,-2702,-6554,-8877]), (1,![1027,-3401,-8097,4019,4689,2602,2196]), (1,![-657,5703,5813,-5608,301,3521,2853]), (1,![-9007,-3111,-789,-7115,8402,6152,-2865])]

theorem check203_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,8,9,10,11,12,14,20,22,24,28,50,51,52]) witness203 := by
  decide +kernel

def rows203_0 : PaidTree.Certified ledger witness203 :=
  PaidTree.certify check203_0

theorem check203_1 :
    Thirteen.Loss.Test (select ledger ![85,98,161,164]) witness203 := by
  decide +kernel

def rows203_1 : PaidTree.Certified ledger witness203 :=
  PaidTree.certify check203_1

def face203 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows203_0 rows203_1) 26307029471956252527983278324576387253614190551023 (by decide +kernel)

def witness694 : List (Row 7) := [(1,![910,-3021,1110,3216,-6175,-6168,-1654]), (1,![-4621,4639,9271,-6970,-289,-527,3171]), (1,![-6176,-241,-2215,-6362,7105,7183,-2887]), (1,![6297,8323,2810,760,3359,3172,8880])]

theorem check694_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,8,10,11,12,13,14,15,17,18,19,22,27,29]) witness694 := by
  decide +kernel

def rows694_0 : PaidTree.Certified ledger witness694 :=
  PaidTree.certify check694_0

theorem check694_1 :
    Thirteen.Loss.Test (select ledger ![30,43,47,48,53,56,71,72,75,78,79,94,110]) witness694 := by
  decide +kernel

def rows694_1 : PaidTree.Certified ledger witness694 :=
  PaidTree.certify check694_1

def face694 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows694_0 rows694_1) 1298094022625892401011059579616751 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![5160,3226,-7065,3242,3800,5338,2981]), (1,![-1781,7756,1454,-6329,3232,5876,1485]), (1,![6685,468,-1939,6537,-8539,-5536,-740]), (1,![5049,5403,6647,2585,-1470,-2511,9399])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,7,8,10,11,12,13,14,15,16,17,18,19,56,61,73,75]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

theorem check13_1 :
    Thirteen.Loss.Test (select ledger ![79,93,94,95,96]) witness13 := by
  decide +kernel

def rows13_1 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_1

def face13 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows13_0 rows13_1) 148553456403198169602187066829 (by decide +kernel)

def witness209 : List (Row 7) := [(1,![3314,1429,3129,1343,-8382,-7268,-3537]), (1,![-5889,-9664,-8392,4824,2155,-1648,-5229]), (1,![-1357,-837,-1426,-256,4831,3943,2686]), (1,![-7244,1960,-4211,-8651,1323,5376,-7274])]

theorem check209_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,7,8,9,10,11,12,13,14,15,17,18,19,22,43,48,75]) witness209 := by
  decide +kernel

def rows209_0 : PaidTree.Certified ledger witness209 :=
  PaidTree.certify check209_0

theorem check209_1 :
    Thirteen.Loss.Test (select ledger ![79]) witness209 := by
  decide +kernel

def rows209_1 : PaidTree.Certified ledger witness209 :=
  PaidTree.certify check209_1

def face209 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows209_0 rows209_1) 642241841960542823972811 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![4151,1353,9234,3454,-1813,-4694,7304]), (1,![-2694,-716,-2695,-2185,9164,7278,4323]), (1,![8000,-254,33,8161,-2779,-4081,4776]), (1,![3390,9878,2728,-4085,-2236,2885,2266])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,3,6,7,8,9,10,11,12,13,14,15,16,17,19]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

def face15 : Ticket ledger :=
  PaidTree.finishCover rows15_0 786377 (by decide +kernel)

def witness515 : List (Row 7) := [(1,![-5870,6493,4211,-9084,5210,6838,455]), (1,![6806,6982,465,2444,-360,1837,7063]), (1,![2699,3008,8498,1179,-6275,-6031,3762]), (1,![3453,155,-3134,3179,5773,3670,5978])]

theorem check515_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,8,10,11,12,14,16,18,19,20,22,26,29,79]) witness515 := by
  decide +kernel

def rows515_0 : PaidTree.Certified ledger witness515 :=
  PaidTree.certify check515_0

def face515 : Ticket ledger :=
  PaidTree.finishCover rows515_0 604462909807315197451727 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![-7129,2637,2964,-9487,2547,4531,-3799]), (1,![-6881,-8862,-3091,-551,6246,976,-2748]), (1,![-1112,-2260,-8296,40,-1384,208,-7450]), (1,![759,-3063,3579,3108,-7250,-8857,-4743])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![0,3,6,7,8,9,10,11,12,14,16,17,18,19,20,26,33,58,79]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

def face19 : Ticket ledger :=
  PaidTree.finishCover rows19_0 604463198037699398164425 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-6030,1576,-1142,-7178,8858,9494,1989]), (1,![-704,7872,9148,-6451,-891,417,9163]), (1,![722,1193,3547,-7,-2791,-3105,1871]), (1,![7912,5841,-1554,2615,-3597,160,2927])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,8,9,10,11,12,13,14,15,17,18,19,22,23,25,26]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

theorem check29_1 :
    Thirteen.Loss.Test (select ledger ![27,28,29,30,31,32,33,34,38,40,43,46,47,48,50,51,52,53,55,56]) witness29 := by
  decide +kernel

def rows29_1 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_1

theorem check29_2 :
    Thirteen.Loss.Test (select ledger ![60,61,66,67,72,73,75,78,79,80,83,88,92,94,95,96,98,100,101,110]) witness29 := by
  decide +kernel

def rows29_2 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_2

theorem check29_3 :
    Thirteen.Loss.Test (select ledger ![113,114,121,137,149,155,157,158,160,161,168,169,175]) witness29 := by
  decide +kernel

def rows29_3 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_3

def face29 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows29_0 rows29_1) (PaidTree.union rows29_2 rows29_3)) 49017897863279392268699477596364864584636508801007439 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![6654,5102,2614,3487,-2305,-1373,8875]), (1,![250,7628,-2761,-5904,3685,8428,1806]), (1,![-15,3641,7310,-2771,-5337,-3953,634]), (1,![-7459,-1582,5665,-6730,7253,3380,4190])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,8,9,10,15,16,17,19,22,23,25,26,27,28,29,31,32,33]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

theorem check121_1 :
    Thirteen.Loss.Test (select ledger ![34,50,51,52,56,75,79,83,98,113,114,137]) witness121 := by
  decide +kernel

def rows121_1 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_1

def face121 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows121_0 rows121_1) 174224603017618567465919106064649273706253 (by decide +kernel)

def witness114 : List (Row 7) := [(1,![6389,5531,-3623,2854,1195,3908,7436]), (1,![4053,7778,3870,-1637,-5545,-936,2201]), (1,![-6208,1976,5267,-8374,7149,5647,4868]), (1,![2046,-2234,6643,4362,-4086,-7207,4017])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,8,9,10,16,17,19,20,22,23,25,28,30,32,33,79,83]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 10275869466724362259990285 (by decide +kernel)

def witness648 : List (Row 7) := [(1,![-2568,2387,7567,-4154,-2432,-1439,4]), (1,![-9215,-2206,938,-7722,5759,4511,-6883]), (1,![-2403,-9450,-3579,4576,1084,-5125,-6671]), (1,![1643,345,5389,1468,-7728,-7162,-2848])]

theorem check648_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,8,9,10,11,12,14,16,17,18,22,26,27,28,50]) witness648 := by
  decide +kernel

def rows648_0 : PaidTree.Certified ledger witness648 :=
  PaidTree.certify check648_0

theorem check648_1 :
    Thirteen.Loss.Test (select ledger ![52,55,65,73,75,76,83,85,98,121,122,141,154,162,166,168,178,183]) witness648 := by
  decide +kernel

def rows648_1 : PaidTree.Certified ledger witness648 :=
  PaidTree.certify check648_1

def face648 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows648_0 rows648_1) 12643561761512828978422403684371743462257448465539227599 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![-4394,-952,-1651,-3967,36,945,-7584]), (1,![-3242,-1872,6144,-1745,-3960,-5679,-5166]), (1,![6922,-2794,-3678,8771,-6744,-8167,-1478]), (1,![-4717,-9368,-6781,2065,6230,368,-3686])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,8,9,10,11,12,14,16,20,22]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 5332943 (by decide +kernel)

def witness402 : List (Row 7) := [(1,![-3668,2469,6403,-5379,8649,8024,7176]), (1,![-7716,-7590,-4553,-4623,2797,3703,-6476]), (1,![-2561,5288,6079,-6079,-2920,-2946,-1631]), (1,![4519,2882,1142,3567,-2969,-3634,1972])]

theorem check402_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,36,43]) witness402 := by
  decide +kernel

def rows402_0 : PaidTree.Certified ledger witness402 :=
  PaidTree.certify check402_0

theorem check402_1 :
    Thirteen.Loss.Test (select ledger ![48,49,50,52,53,55,56,66,68,73,75,79,98,113,114,125,126,127,139,161]) witness402 := by
  decide +kernel

def rows402_1 : PaidTree.Certified ledger witness402 :=
  PaidTree.certify check402_1

def face402 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows402_0 rows402_1) 2923003971857871515643228505032676468292931485686 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![3439,8512,6871,161,-13,606,7862]), (1,![-7317,-93,5155,-8640,-155,-463,-4543]), (1,![-2801,-4760,4610,-238,4475,-440,4017]), (1,![5173,2204,2224,5025,-8940,-9960,-1178])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,9,10,11,12,13,14,15,16,17,36,48]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 281543696449508 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![975,6334,7118,-3477,2469,4317,5912]), (1,![8341,4947,280,6379,-4759,-2694,5886]), (1,![-2146,-5870,-6016,1746,-234,-2032,-5217]), (1,![-4985,964,3610,-6645,8437,8364,1778])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,9,10,11,12,13,14,17,25,31,52,74,94]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

theorem check33_1 :
    Thirteen.Loss.Test (select ledger ![155]) witness33 := by
  decide +kernel

def rows33_1 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_1

def face33 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows33_0 rows33_1) 45671926166590716213672210540420363843023306743 (by decide +kernel)

def witness443 : List (Row 7) := [(1,![995,4155,2817,-1659,169,2069,2389]), (1,![-8818,-7110,-4149,-5785,4600,3439,-8011]), (1,![196,-4836,-2513,3588,-1744,-4781,-2064]), (1,![-4604,2962,8277,-7133,8703,7811,5083])]

theorem check443_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,9,10,12,13,14,17,23,25,31,33,50,51]) witness443 := by
  decide +kernel

def rows443_0 : PaidTree.Certified ledger witness443 :=
  PaidTree.certify check443_0

theorem check443_1 :
    Thirteen.Loss.Test (select ledger ![52,139,155]) witness443 := by
  decide +kernel

def rows443_1 : PaidTree.Certified ledger witness443 :=
  PaidTree.certify check443_1

def face443 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows443_0 rows443_1) 45672623064878170275838324013587745935672375287 (by decide +kernel)

def witness490 : List (Row 7) := [(1,![3533,-5118,-5750,7234,-4775,-7078,-2322]), (1,![-8156,-7679,-5393,-4730,4211,2300,-8091]), (1,![-269,3657,3853,-2529,4302,5140,4928]), (1,![4572,1203,-4795,4345,-6399,-4264,-2199])]

theorem check490_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,9,10,13,14,17,18,21,22,23,25,27,31]) witness490 := by
  decide +kernel

def rows490_0 : PaidTree.Certified ledger witness490 :=
  PaidTree.certify check490_0

theorem check490_1 :
    Thirteen.Loss.Test (select ledger ![32,33,34,36,49,50,51,52,55,58,139,145,155,156,158]) witness490 := by
  decide +kernel

def rows490_1 : PaidTree.Certified ledger witness490 :=
  PaidTree.certify check490_1

def face490 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows490_0 rows490_1) 502436486221182393460772905674296308514622433271 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![-4213,2564,555,-6573,8996,9747,3778]), (1,![-4397,-4078,-6780,-2305,424,870,-8701]), (1,![7217,7643,-2675,2226,-4295,1473,2992]), (1,![3289,-4285,-6822,6820,649,-1434,1029])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,9,10,16,17,27,31,32,33,36]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

def face34 : Ticket ledger :=
  PaidTree.finishCover rows34_0 83886278629 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![765,7482,9835,-2792,1413,-1208,7710]), (1,![-1846,-2849,175,-92,-2890,-2922,-2528]), (1,![9527,149,-1579,9512,-7015,-7196,2902]), (1,![2286,5989,856,-1306,6358,6180,5072])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,10,11,12,13,14,15,17,18,19,22,27,31]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

theorem check38_1 :
    Thirteen.Loss.Test (select ledger ![32,33,34,36,38,39,40,43,48,50,52,55,56,68,94,98,112,131,139,155]) witness38 := by
  decide +kernel

def rows38_1 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_1

theorem check38_2 :
    Thirteen.Loss.Test (select ledger ![156]) witness38 := by
  decide +kernel

def rows38_2 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_2

def face38 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows38_0 (PaidTree.union rows38_1 rows38_2)) 137016478120323730664654559573858291443307576823 (by decide +kernel)

def witness371 : List (Row 7) := [(1,![7543,5286,-5266,4830,739,3346,5026]), (1,![547,-7289,-7275,4646,-4468,-3998,-7583]), (1,![5076,3283,1233,3464,-8079,-4998,-280]), (1,![-4125,2851,-4220,-6562,3769,6915,-4141])]

theorem check371_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,10,12,14,15,16,17,27,31,34,36,38,48,49,56]) witness371 := by
  decide +kernel

def rows371_0 : PaidTree.Certified ledger witness371 :=
  PaidTree.certify check371_0

theorem check371_1 :
    Thirteen.Loss.Test (select ledger ![66,79,94,95,96]) witness371 := by
  decide +kernel

def rows371_1 : PaidTree.Certified ledger witness371 :=
  PaidTree.certify check371_1

def face371 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows371_0 rows371_1) 138649888936732276780154738149 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![8656,1811,-6424,8317,-6330,-2998,-195]), (1,![-899,1573,315,-1811,7219,5816,4622]), (1,![-4116,-9304,-4688,667,-1161,-2701,-7659]), (1,![2702,-2768,6053,5204,-2539,-7062,4464])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,10,15,16,17,32,33,34,38,39,40]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

def face42 : Ticket ledger :=
  PaidTree.finishCover rows42_0 1954210350581 (by decide +kernel)

def witness537 : List (Row 7) := [(1,![6404,3588,-3936,4039,-4204,-716,-834]), (1,![-1402,-2419,-4307,20,1846,2554,-2970]), (1,![5756,-4624,-3568,9146,-8445,-9325,-5237]), (1,![4886,7738,7295,98,-2753,-2445,7939])]

theorem check537_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,8,9,10,11,12,13,14,15,17,18,19,21,27,30]) witness537 := by
  decide +kernel

def rows537_0 : PaidTree.Certified ledger witness537 :=
  PaidTree.certify check537_0

theorem check537_1 :
    Thirteen.Loss.Test (select ledger ![31,32,33,34,35,36,41,43,48,50,51,52,55,56,68,79,92,94,132,133]) witness537 := by
  decide +kernel

def rows537_1 : PaidTree.Certified ledger witness537 :=
  PaidTree.certify check537_1

theorem check537_2 :
    Thirteen.Loss.Test (select ledger ![134,135,139,142,155,156,157,158,159]) witness537 := by
  decide +kernel

def rows537_2 : PaidTree.Certified ledger witness537 :=
  PaidTree.certify check537_2

def face537 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows537_0 (PaidTree.union rows537_1 rows537_2)) 1415836064916667349797568875368450719556651908983 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
