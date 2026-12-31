import QubitMeasurements.Seven.TenJoint3602Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness62 : List (Row 7) := [(1,![7143,-2427,9949,-1026,-5438,-2846,-1912]), (1,![278,1250,145,-1536,-1214,-369,290]), (1,![3985,-5450,964,9230,5864,2185,444]), (1,![-5745,-7926,200,-3374,5878,9326,-9800])]

theorem check62_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,10,11,12,13,14,15,22,24,26,33,42]) witness62 := by
  decide +kernel

def rows62_0 : PaidTree.Certified ledger witness62 :=
  PaidTree.certify check62_0

def face62 : Ticket ledger :=
  PaidTree.finishCover rows62_0 4406724590837 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![-1696,5562,-6801,5160,658,-5087,7367]), (1,![8511,4817,6761,2839,-6775,-6339,6707]), (1,![-2503,-2069,-2634,2778,2941,342,-439]), (1,![-4289,6447,-1035,-7588,-6708,-5815,731])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,10,11,12,13,14,15,16,18,21,22,24,33,35,37,38]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

theorem check115_1 :
    Thirteen.Loss.Test (select ledger ![39,41,42,44,45,46]) witness115 := by
  decide +kernel

def rows115_1 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_1

def face115 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows115_0 rows115_1) 130747417885940 (by decide +kernel)

def witness68 : List (Row 7) := [(1,![-2190,7522,-7973,1273,485,-2164,5688]), (1,![1368,-115,1617,-402,-1452,-1027,400]), (1,![4586,6346,2292,-3477,-9836,-8730,6504]), (1,![8502,-1766,5343,9279,938,-4245,5016])]

theorem check68_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,10,11,12,13,14,15,26,33]) witness68 := by
  decide +kernel

def rows68_0 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_0

def face68 : Ticket ledger :=
  PaidTree.finishCover rows68_0 8657108469 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![-9042,1198,-8138,-5559,1934,-2248,-4522]), (1,![3353,-9422,1009,-4366,6082,8280,-8732]), (1,![593,-2833,-4068,5936,7261,4962,-267]), (1,![2573,-1319,4024,3845,-2554,-1322,1794])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,8,9,10,11,12,13,14,15,16,21,25,30,49]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 562951062945656 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![-7356,-176,-8641,2207,4422,-2812,-517]), (1,![53,9942,-317,1924,-7880,-9169,8169]), (1,![-6595,-1039,-2748,-7872,-1847,-2798,-5324]), (1,![1540,-143,4203,-5426,-3863,407,-2155])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![4,6,7,8,9,10,11,12,13,14,15,16,21,25,36]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 68755259344 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![-223,-6716,-3146,1014,8425,8491,-4754]), (1,![685,5245,1236,-2463,-4373,-3456,2890]), (1,![-9894,372,-8815,-1840,2815,-3173,-2185]), (1,![-1250,-5218,3294,-9460,-1396,2422,-8016])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,11,12,13,14,15,16,21,25,36]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 68755258864 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![9099,-1692,7220,2017,-587,5742,1303]), (1,![2467,6574,-1956,6106,2795,2164,6778]), (1,![3059,5343,6618,-1549,-8496,-4679,3667]), (1,![-1322,5035,475,7499,-4433,-6359,6237])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,9,10,11,12,13,14,15,16,25,36]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 68753162224 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![3942,6628,3228,-1951,-7305,-3405,5624]), (1,![-1872,6669,-3765,959,-5643,-6939,5433]), (1,![-1188,2642,-4289,7262,643,-4915,5131]), (1,![-8917,2143,-7549,-6520,-3788,-4009,-3535])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,8,9,11,12,13,14,15,16,19,21,30,35,41,42,43,44]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

theorem check75_1 :
    Thirteen.Loss.Test (select ledger ![49]) witness75 := by
  decide +kernel

def rows75_1 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_1

def face75 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows75_0 rows75_1) 595970738486108 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![4384,-3817,8181,-5668,2229,8453,-5341]), (1,![3459,-6243,1134,7037,9139,5157,-484]), (1,![-936,512,343,-2607,-1758,-170,-1153]), (1,![-8241,-6795,-5626,-3398,2899,1378,-8360])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,8,9,11,12,13,14,15,16,18,19,42]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

def face76 : Ticket ledger :=
  PaidTree.finishCover rows76_0 4398047427548 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![5400,-5324,6414,6984,7659,4576,-163]), (1,![570,7105,-4026,6496,-4628,-8590,8297]), (1,![-4216,1379,-4264,-2377,-2336,-2248,-1123]), (1,![7261,4387,4944,-1831,-3802,439,5463])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,8,9,11,12,13,14,15,19,30,33,42]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 4407710776285 (by decide +kernel)

def witness78 : List (Row 7) := [(1,![-2530,1334,-2791,789,-987,-3029,-478]), (1,![6940,6633,2389,5290,-2425,-773,9784]), (1,![-5883,7349,-8054,-5841,-6973,-9386,1323]), (1,![3287,-450,4649,-6104,-6671,-1453,1507])]

theorem check78_0 :
    Thirteen.Loss.Test (select ledger ![2,3,6,7,8,9,11,12,13,14,15,16,19,30,42]) witness78 := by
  decide +kernel

def rows78_0 : PaidTree.Certified ledger witness78 :=
  PaidTree.certify check78_0

def face78 : Ticket ledger :=
  PaidTree.finishCover rows78_0 4399120907212 (by decide +kernel)

def witness79 : List (Row 7) := [(1,![5280,-5769,8153,-2510,1143,7470,-5492]), (1,![942,-5114,-3689,7127,9293,3243,1240]), (1,![1455,-5954,3409,-1234,3489,5792,-5017]), (1,![8313,2257,2878,6431,370,329,6566])]

theorem check79_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,9,11,12,13,14,15,16,18,21,30,33,42]) witness79 := by
  decide +kernel

def rows79_0 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_0

def face79 : Ticket ledger :=
  PaidTree.finishCover rows79_0 4407712676445 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![-7452,-3667,-4297,-9427,3307,5142,-8848]), (1,![-6435,6365,-6707,-3253,-5932,-5949,1102]), (1,![1246,5724,-4862,-687,5056,4240,3821]), (1,![1218,3641,-3590,-228,5320,4491,2427])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,11,12,13,14,15,16,20,30,31,35,38,41,42]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

theorem check96_1 :
    Thirteen.Loss.Test (select ledger ![43,49]) witness96 := by
  decide +kernel

def rows96_1 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_1

def face96 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows96_0 rows96_1) 578655576259065 (by decide +kernel)

def witness86 : List (Row 7) := [(1,![-1162,-3459,-1920,-6471,3666,8034,-7484]), (1,![6215,7405,-1573,261,-784,7,6520]), (1,![-2473,-2570,-9190,5873,6376,1385,1195]), (1,![7341,-5156,3059,4852,6728,5789,-175])]

theorem check86_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,11,12,13,14,16,18,20,27,34,35,37,38,40,42]) witness86 := by
  decide +kernel

def rows86_0 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_0

theorem check86_1 :
    Thirteen.Loss.Test (select ledger ![44,45,46]) witness86 := by
  decide +kernel

def rows86_1 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_1

def face86 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows86_0 rows86_1) 129106852542716 (by decide +kernel)

def witness113 : List (Row 7) := [(1,![-6581,2191,-8171,-4569,2021,1168,-2457]), (1,![5029,-5658,4029,-2832,3584,6964,-5691]), (1,![-4574,4079,710,-8329,-6492,-4022,-1832]), (1,![-3233,-6821,-4059,-1307,6395,5827,-7629])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,11,12,13,14,15,16,21,30,31,35,37,39,41,43]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

theorem check113_1 :
    Thirteen.Loss.Test (select ledger ![44,45,47]) witness113 := by
  decide +kernel

def rows113_1 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_1

def face113 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows113_0 rows113_1) 205233940724092 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![3482,7017,3844,3284,-9089,-9561,9319]), (1,![-14,4830,-1543,-6090,-3471,-684,1680]), (1,![-9221,1837,-7199,-4885,-2296,-2550,-2968]), (1,![-1681,4903,-5568,-5314,-228,1264,1226])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,11,12,13,14,15,16,31,41,47]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

def face90 : Ticket ledger :=
  PaidTree.finishCover rows90_0 142938659224052 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![-4967,32,-4531,3964,2417,-2903,-1723]), (1,![-5052,8134,-7049,-8255,-3450,-2952,938]), (1,![3480,4734,2224,1641,-6322,-6616,6362]), (1,![6138,3378,4982,3665,-6501,-6250,7460])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,11,12,13,14,15,16,30,41,47]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

def face91 : Ticket ledger :=
  PaidTree.finishCover rows91_0 142937585482228 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![6878,-3929,-420,1847,6262,7479,-1614]), (1,![-3633,-8117,-1994,347,6387,6381,-6566]), (1,![-6230,3010,-3621,-6497,-1682,852,-2513]), (1,![-817,3097,-9095,7365,4141,-1611,6924])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,11,12,13,14,16,20,21,27,37,38,40,41,42]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

def face122 : Ticket ledger :=
  PaidTree.finishCover rows122_0 8109035714685 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![-8925,-2089,-5452,-4927,1605,1682,-8153]), (1,![4032,-8160,6229,8439,6190,4999,-3451]), (1,![-853,-3107,4974,-198,-7568,-8115,-2134]), (1,![-1827,-4403,2590,2110,-1347,-2513,-4129])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,11,12,13,14,15,16,20,30,42]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 4399121430765 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![-3277,1574,-8466,-7579,3035,7894,-4804]), (1,![-9297,533,1349,-5104,-7310,-4070,-3744]), (1,![168,-4209,1975,3897,3241,371,-1280]), (1,![1664,8916,-4752,-1140,-5179,-4579,7826])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,11,12,13,14,15,20,32,38,40,45,46,48]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

def face98 : Ticket ledger :=
  PaidTree.finishCover rows98_0 388406778591485 (by decide +kernel)

def witness100 : List (Row 7) := [(1,![7663,5495,2163,4088,-1391,-1756,7761]), (1,![2680,-5705,73,8489,6039,2372,566]), (1,![-4988,5184,-5945,3294,-2673,-7382,5443]), (1,![-3032,-3220,-7743,602,7378,6064,-3131])]

theorem check100_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,11,12,13,14,15,16,20,34,40,42]) witness100 := by
  decide +kernel

def rows100_0 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_0

def face100 : Ticket ledger :=
  PaidTree.finishCover rows100_0 5514739185908 (by decide +kernel)

def witness249 : List (Row 7) := [(1,![2519,8140,-5430,-1504,-1550,-848,6573]), (1,![-5283,5169,-927,1173,-6807,-8835,5218]), (1,![3964,1135,8024,-1134,-6116,-4312,1423]), (1,![7073,-2392,2291,9750,3719,-1614,5247])]

theorem check249_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,11,12,13,14,15,20,22,29,32,41,48,71,76]) witness249 := by
  decide +kernel

def rows249_0 : PaidTree.Certified ledger witness249 :=
  PaidTree.certify check249_0

def face249 : Ticket ledger :=
  PaidTree.finishCover rows249_0 77919047251027983136893 (by decide +kernel)

def witness275 : List (Row 7) := [(1,![279,4842,6196,-5326,-9653,-6992,2144]), (1,![-7760,2682,-4971,778,-2134,-4257,1153]), (1,![5531,386,1380,8391,1275,-5426,6602]), (1,![3015,8318,-5914,770,-791,-1878,7104])]

theorem check275_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,11,12,13,14,15,20,42,46,48,51,72,73]) witness275 := by
  decide +kernel

def rows275_0 : PaidTree.Certified ledger witness275 :=
  PaidTree.certify check275_0

def face275 : Ticket ledger :=
  PaidTree.finishCover rows275_0 14167102056650517838071 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![-6348,1509,-7174,-8534,2419,6811,-5562]), (1,![2936,-8760,6573,3441,5226,2938,-4121]), (1,![-6602,-4441,870,-3888,-4690,-2172,-7140]), (1,![-2736,-1110,2133,442,-6695,-6344,-1040])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,11,12,13,14,15,20,30,32,42]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

def face111 : Ticket ledger :=
  PaidTree.finishCover rows111_0 4403416332537 (by decide +kernel)

def witness118 : List (Row 7) := [(1,![3528,-1952,-2205,7776,6939,6071,2093]), (1,![8078,-3860,7624,90,1132,6096,-750]), (1,![-140,-2930,24,5653,1191,-328,136]), (1,![4719,8525,6082,2747,-7009,-5084,9748])]

theorem check118_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,9,11,12,13,14,15,16,18,35,42,46]) witness118 := by
  decide +kernel

def rows118_0 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_0

def face118 : Ticket ledger :=
  PaidTree.finishCover rows118_0 74801150819308 (by decide +kernel)

def witness223 : List (Row 7) := [(1,![-5951,-2775,-8578,446,7411,3206,-7744]), (1,![5078,-8760,5073,-2350,651,4979,-4872]), (1,![-766,205,-724,1152,157,-637,279]), (1,![6180,-3936,373,9640,6678,8031,4024])]

theorem check223_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,8,9,10,11,12,13,14,15,16,19,30,31,35,43,49]) witness223 := by
  decide +kernel

def rows223_0 : PaidTree.Certified ledger witness223 :=
  PaidTree.certify check223_0

theorem check223_1 :
    Thirteen.Loss.Test (select ledger ![62]) witness223 := by
  decide +kernel

def rows223_1 : PaidTree.Certified ledger witness223 :=
  PaidTree.certify check223_1

def face223 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows223_0 rows223_1) 4612257802055450478 (by decide +kernel)

def witness120 : List (Row 7) := [(1,![-836,-304,6382,-333,-5873,-5229,270]), (1,![-6013,1886,-5997,8294,84,-5605,5182]), (1,![5222,7796,3866,-138,-5663,-4736,8472]), (1,![5986,-5960,2886,5573,5780,4336,-1124])]

theorem check120_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,11,12,13,14,16,35,39,41,42,44,45]) witness120 := by
  decide +kernel

def rows120_0 : PaidTree.Certified ledger witness120 :=
  PaidTree.certify check120_0

def face120 : Ticket ledger :=
  PaidTree.finishCover rows120_0 59957743548476 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![-5458,5990,838,-6881,-8042,-6766,175]), (1,![-5965,-3200,-6131,-4730,5643,5390,-6076]), (1,![-1591,-3276,3028,-4396,-1849,249,-5032]), (1,![5664,-6567,7247,-3307,207,5009,-6141])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,11,12,13,14,15,16,18,21,30,40,41,42]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

def face121 : Ticket ledger :=
  PaidTree.finishCover rows121_0 7697657624697 (by decide +kernel)

def witness123 : List (Row 7) := [(1,![8071,-4731,2866,7488,4570,7371,2185]), (1,![1318,1705,6357,-1270,-8370,-5764,1321]), (1,![-2300,8480,-4139,6126,112,-3488,9585]), (1,![5274,-1667,5851,2186,-3002,503,1260])]

theorem check123_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,9,11,12,13,14,15,16,18,21,30,42]) witness123 := by
  decide +kernel

def rows123_0 : PaidTree.Certified ledger witness123 :=
  PaidTree.certify check123_0

def face123 : Ticket ledger :=
  PaidTree.finishCover rows123_0 4399122741865 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![7573,-8195,6495,2188,2429,7427,299]), (1,![4393,3970,7458,-6245,-9632,-1749,1868]), (1,![4808,2417,1304,7139,-113,-4984,8970]), (1,![464,3348,-688,2285,-1136,-4113,3993])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,8,9,10,11,12,13,14,15,16,19,26,30]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 1141505878 (by decide +kernel)

def witness130 : List (Row 7) := [(1,![6113,-7472,8478,-3292,-370,7962,-4956]), (1,![-7505,1862,-1792,-7952,-4788,-677,-8077]), (1,![2224,-1523,4769,-3543,-3394,2052,-2338]), (1,![-1160,6193,1466,-3655,-8087,-5649,2173])]

theorem check130_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,9,11,12,13,14,15,16,18,21,30,32,50]) witness130 := by
  decide +kernel

def rows130_0 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_0

def face130 : Ticket ledger :=
  PaidTree.finishCover rows130_0 1125905278040671 (by decide +kernel)

def witness133 : List (Row 7) := [(1,![-4655,7715,-9065,5271,1209,-7489,3065]), (1,![-1945,2735,275,-7655,-9855,-5917,-199]), (1,![-7863,-2609,-4175,-2348,-1137,-2546,-7195]), (1,![3564,5116,-555,2844,310,-1551,6228])]

theorem check133_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,7,8,9,11,12,13,14,15,16,30,32,50]) witness133 := by
  decide +kernel

def rows133_0 : PaidTree.Certified ledger witness133 :=
  PaidTree.certify check133_0

def face133 : Ticket ledger :=
  PaidTree.finishCover rows133_0 1125905275681739 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![-1915,-25,-7007,7593,6554,-1931,1987]), (1,![-2404,-5735,-448,-5019,1327,6676,-9274]), (1,![36,-2641,-2686,3277,4723,1686,-559]), (1,![9515,-7753,6593,2531,5740,6989,3118])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,8,9,11,12,13,14,15,16,19,30,31,32,50,62]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

def face132 : Ticket ledger :=
  PaidTree.finishCover rows132_0 4612811925851077470 (by decide +kernel)

def witness134 : List (Row 7) := [(1,![-6143,-4383,-6063,2525,6677,2171,-7592]), (1,![1572,-4591,2549,-5254,1558,5927,-6096]), (1,![6708,-7706,5468,2074,6187,6882,-1396]), (1,![-3845,552,-5179,7855,3834,-3575,1796])]

theorem check134_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,8,9,10,11,12,13,14,15,16,18,30,31,50]) witness134 := by
  decide +kernel

def rows134_0 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_0

def face134 : Ticket ledger :=
  PaidTree.finishCover rows134_0 1125903128461078 (by decide +kernel)

def witness136 : List (Row 7) := [(1,![6666,-198,516,8761,4452,-1793,7755]), (1,![-3772,3956,-7978,4368,3114,107,743]), (1,![5703,-3224,5764,920,115,-515,2698]), (1,![2966,-8596,-1685,1816,8394,9823,-5658])]

theorem check136_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,11,12,13,14,15,16,18,19,23,30,31,33,50]) witness136 := by
  decide +kernel

def rows136_0 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_0

theorem check136_1 :
    Thirteen.Loss.Test (select ledger ![51,53,62,63]) witness136 := by
  decide +kernel

def rows136_1 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_1

def face136 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows136_0 rows136_1) 13847442966077897086 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![-2603,6478,109,937,-5375,-6861,6009]), (1,![8159,-7045,5892,2375,2519,5961,-443]), (1,![1566,407,5523,-9536,-6488,-3079,-809]), (1,![4917,2866,5895,1589,-4760,-2810,7939])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,8,9,10,11,12,13,14,15,16,18,30,31]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

def face137 : Ticket ledger :=
  PaidTree.finishCover rows137_0 3221618470 (by decide +kernel)

def witness221 : List (Row 7) := [(1,![-2548,7892,5332,-6980,-8644,-4665,-3464]), (1,![5678,-3546,5437,-1323,-1876,2977,1531]), (1,![-5950,1405,-6114,-4419,3628,1026,-7886]), (1,![5084,-4581,2147,-5475,2931,8265,-4843])]

theorem check221_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,11,12,13,14,16,19,30,62]) witness221 := by
  decide +kernel

def rows221_0 : PaidTree.Certified ledger witness221 :=
  PaidTree.certify check221_0

def face221 : Ticket ledger :=
  PaidTree.finishCover rows221_0 4611686019501752190 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![9477,3470,8775,-5839,-1526,4921,1261]), (1,![3121,-1160,-1949,7617,4720,2002,4194]), (1,![359,5490,1901,2785,-4106,-4700,6283]), (1,![548,-7514,-3946,-319,7650,7048,-6428])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,9,10,11,12,13,14,16,19,33]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

def face144 : Ticket ledger :=
  PaidTree.finishCover rows144_0 8590557118 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![3089,305,-2259,9133,3954,-1378,5426]), (1,![991,9762,5453,-1059,-8919,-8245,7666]), (1,![-453,1182,484,2509,-1454,-3040,2359]), (1,![9447,1785,8056,-3025,1638,4567,2492])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,8,11,12,13,14,16,17,19,23,33,51,53]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

def face145 : Ticket ledger :=
  PaidTree.finishCover rows145_0 11259007667501502 (by decide +kernel)

def witness149 : List (Row 7) := [(1,![-2873,1064,-1726,-5812,-4525,-2225,-1803]), (1,![6984,1677,5724,-6097,-5264,1657,4984]), (1,![-5686,6141,-7999,5151,-1391,-7964,2182]), (1,![3259,7637,-499,-1579,-7061,-5371,8193])]

theorem check149_0 :
    Thirteen.Loss.Test (select ledger ![1,2,7,8,9,10,11,12,13,14,15,16,30,31,50]) witness149 := by
  decide +kernel

def rows149_0 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_0

def face149 : Ticket ledger :=
  PaidTree.finishCover rows149_0 1125903128199046 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![-7531,-874,-7274,168,4643,4419,-6588]), (1,![4417,-8062,6616,-4005,802,5030,-4765]), (1,![280,-5719,-1554,4623,7591,7221,-4226]), (1,![-4866,1228,-944,-7908,-4490,-1732,-4002])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,8,10,11,12,13,14,15,16,30,31,50,63]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

def face150 : Ticket ledger :=
  PaidTree.finishCover rows150_0 9224497939982974246 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![6484,6884,3047,2911,-3753,-5848,9664]), (1,![-7404,5626,-9059,1031,224,-2305,-355]), (1,![1067,-2816,1322,-2504,1845,4381,-2419]), (1,![1403,-3606,-2624,9175,9080,6424,-786])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,7,8,10,11,12,13,14,15,16,31,50,63]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

def face151 : Ticket ledger :=
  PaidTree.finishCover rows151_0 9224497938909232550 (by decide +kernel)

def witness152 : List (Row 7) := [(1,![-1704,-3900,-2354,9199,9718,8996,-3773]), (1,![890,7027,-4269,2273,1477,356,5587]), (1,![-6814,5261,-7825,-284,-598,-3184,-730]), (1,![7060,2776,3871,3181,-1730,-2965,7348])]

theorem check152_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,7,8,10,11,12,13,14,15,16,30,31,63]) witness152 := by
  decide +kernel

def rows152_0 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_0

def face152 : Ticket ledger :=
  PaidTree.finishCover rows152_0 9223372040076131750 (by decide +kernel)

def witness153 : List (Row 7) := [(1,![6207,-2307,4643,5008,-122,-1392,3812]), (1,![3518,214,3957,11,-2980,-2364,2504]), (1,![4540,-9563,1839,1379,8024,9575,-8159]), (1,![-5336,1779,-7706,8544,5168,-882,3552])]

theorem check153_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,9,10,11,12,13,14,15,16,26,30,50,51,54,56,58,64]) witness153 := by
  decide +kernel

def rows153_0 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_0

theorem check153_1 :
    Thirteen.Loss.Test (select ledger ![68,69]) witness153 := by
  decide +kernel

def rows153_1 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_1

def face153 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows153_0 rows153_1) 904272139681328659991 (by decide +kernel)

def witness154 : List (Row 7) := [(1,![-5661,7137,-5354,1339,-1926,-4494,5840]), (1,![-2748,-828,-6941,7632,7721,3260,1618]), (1,![7705,-2955,4788,6320,243,-3155,4228]), (1,![1001,-6295,-462,70,6050,7694,-6736])]

theorem check154_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,10,11,12,13,14,15,16,26,30,32,51]) witness154 := by
  decide +kernel

def rows154_0 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_0

def face154 : Ticket ledger :=
  PaidTree.finishCover rows154_0 2251805249633335 (by decide +kernel)

def witness155 : List (Row 7) := [(1,![5465,1377,6799,1961,-6676,-3127,6725]), (1,![-4893,5970,-1503,-490,-4425,-7171,3820]), (1,![4810,-6304,6958,-9791,-4874,237,-5780]), (1,![4798,-4765,1757,148,3475,6223,-2598])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,9,10,11,12,13,14,15,16,26,30,51]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

def face155 : Ticket ledger :=
  PaidTree.finishCover rows155_0 2251800954666547 (by decide +kernel)

def witness156 : List (Row 7) := [(1,![-6071,1651,-7870,-1687,4779,3240,-2678]), (1,![-3720,5139,-1615,-2156,-3408,-3886,3233]), (1,![-6836,7645,-3640,3430,-4371,-8234,9036]), (1,![-1597,-3522,-4710,8985,6813,2566,837])]

theorem check156_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,9,10,11,12,13,14,16,26,30,33,51]) witness156 := by
  decide +kernel

def rows156_0 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_0

def face156 : Ticket ledger :=
  PaidTree.finishCover rows156_0 2251809544568383 (by decide +kernel)

def witness215 : List (Row 7) := [(1,![-5137,8295,-4003,-6,-6176,-8299,5250]), (1,![780,-4432,5228,-6046,-753,4428,-6250]), (1,![-3979,2932,3121,-7957,-7627,-3020,-2444]), (1,![7559,1716,6847,323,-1763,-1544,5233])]

theorem check215_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,9,11,12,13,14,15,16,30,31,32,33,37,50,51,55]) witness215 := by
  decide +kernel

def rows215_0 : PaidTree.Certified ledger witness215 :=
  PaidTree.certify check215_0

theorem check215_1 :
    Thirteen.Loss.Test (select ledger ![60,73,77,80]) witness215 := by
  decide +kernel

def rows215_1 : PaidTree.Certified ledger witness215 :=
  PaidTree.certify check215_1

def face215 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows215_0 rows215_1) 1369487472360352003521055 (by decide +kernel)

def witness189 : List (Row 7) := [(1,![-4936,4198,-5783,4579,-2163,-6908,3784]), (1,![-3990,-6759,1434,-4168,2611,5447,-8534]), (1,![7493,-1294,7511,-513,-1289,795,1503]), (1,![-1887,-5916,-2841,7834,9318,4686,-3253])]

theorem check189_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,9,10,11,12,13,14,15,16,18,37,50,54,56,57,58]) witness189 := by
  decide +kernel

def rows189_0 : PaidTree.Certified ledger witness189 :=
  PaidTree.certify check189_0

theorem check189_1 :
    Thirteen.Loss.Test (select ledger ![59,64,66,69]) witness189 := by
  decide +kernel

def rows189_1 : PaidTree.Certified ledger witness189 :=
  PaidTree.certify check189_1

def face189 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows189_0 rows189_1) 683629535073677999767 (by decide +kernel)

def witness211 : List (Row 7) := [(1,![-4948,3465,-7043,6650,629,-4496,2845]), (1,![1461,2128,337,4376,-514,-3269,4136]), (1,![-8545,-2642,-5997,-3740,627,2004,-7119]), (1,![582,-8744,-3782,4756,9946,8066,-4908])]

theorem check211_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,10,11,12,13,14,15,16,20,32,37,51,54,56,57,58]) witness211 := by
  decide +kernel

def rows211_0 : PaidTree.Certified ledger witness211 :=
  PaidTree.certify check211_0

theorem check211_1 :
    Thirteen.Loss.Test (select ledger ![59,64,66,69]) witness211 := by
  decide +kernel

def rows211_1 : PaidTree.Certified ledger witness211 :=
  PaidTree.certify check211_1

def face211 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows211_0 rows211_1) 683630660977880595638 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
