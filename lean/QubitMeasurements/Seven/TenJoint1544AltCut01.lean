import QubitMeasurements.Seven.TenJoint1544AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness56 : List (Row 7) := [(1,![8837,8500,6807,-1838,-4192,6268,-576]), (1,![-4590,-1177,-1859,-1805,-1642,-6399,-5673]), (1,![809,5026,2240,-6994,3834,-1248,-8140]), (1,![411,1044,6720,6665,-8063,4266,-1099])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,11,12,13,53,56,57,59,60,61,62,63,65,66,69]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

theorem check56_1 :
    Thirteen.Loss.Test (select ledger ![70,71,74,75,76,226]) witness56 := by
  decide +kernel

def rows56_1 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_1

def face56 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows56_0 rows56_1) 107839786668602559178668060348078522694548577826649398045020478519503 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![3572,3596,9449,7184,-3896,6981,-555]), (1,![4825,2946,591,103,-3446,683,2560]), (1,![-6925,-8749,-2483,6137,1287,-1017,4168]), (1,![3998,-1353,-2043,-3270,8442,7053,8703])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![59,60,61,62,63,65,66,69,70,71,72,74,76]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

def face57 : Ticket ledger :=
  PaidTree.finishCover rows57_0 103430317560537152487424 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![-5254,-8513,-557,5600,2456,119,1397]), (1,![1544,4725,7835,1148,-82,8955,-2603]), (1,![7121,944,-556,5429,-8132,4379,8735]), (1,![-4392,-2069,6162,6150,-5273,-771,-3865])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![59,61,62,65,66,67,69,70,71,73,74,75,76]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

def face58 : Ticket ledger :=
  PaidTree.finishCover rows58_0 146068813565412174200832 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![-6222,-4982,-3996,-1871,465,-9697,-3252]), (1,![-5153,-4317,4056,9662,-4293,1691,-2499]), (1,![3755,7146,5471,429,-8177,1468,-2475]), (1,![4541,-2336,-6135,1712,-3804,-970,8777])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![59,60,61,62,65,66,67,69,70,71,74,75,76]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

def face60 : Ticket ledger :=
  PaidTree.finishCover rows60_0 136625233521177490620416 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![1448,-4620,-9741,-5410,2265,-5367,7366]), (1,![-4715,-4980,1190,8345,-4700,-2967,-1046]), (1,![-1883,-4963,-995,735,7963,4335,3014]), (1,![-8491,-5405,-1641,-732,3058,-6602,-5962])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![59,60,61,62,65,66,67,69,70,71,72,74,76,155,156,157,160,161,162,164]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

theorem check61_1 :
    Thirteen.Loss.Test (select ledger ![165,167,169,201,203,204]) witness61 := by
  decide +kernel

def rows61_1 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_1

def face61 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows61_0 rows61_1) 41780389151749810505519158064035145680475819892065126544572416 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![351,64,-7697,7960,-8398,-8812,313]), (1,![-1721,4557,5790,-4625,1475,486,-5669]), (1,![-9006,-2153,1302,-2891,3400,-4673,-7583]), (1,![-3973,-8636,-2348,2621,3966,512,3202])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![77,79,81,82,83,84,85,86,87,88,89,91,92,93,97,98,104,108,109]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

def face89 : Ticket ledger :=
  PaidTree.finishCover rows89_0 994332006992333715532984948359168 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![-3299,4622,-3011,-6369,-702,-5648,-6538]), (1,![-7844,-8024,-1544,-1910,6563,-64,-474]), (1,![2538,-1365,-253,-5908,5989,7669,3294]), (1,![-4596,3516,9406,-4567,4532,3043,-6794])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![77,79,81,82,83,84,85,86,87,88,89,92,93,95,97,98,100,103,104,105]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

theorem check132_1 :
    Thirteen.Loss.Test (select ledger ![106,108,110,111,113,114,115,117,120,122,123,124,125,130,132,139,148,154,156,159]) witness132 := by
  decide +kernel

def rows132_1 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_1

theorem check132_2 :
    Thirteen.Loss.Test (select ledger ![160,161,162,164,165,169,172,182,183,186,187,196]) witness132 := by
  decide +kernel

def rows132_2 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_2

def face132 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows132_0 (PaidTree.union rows132_1 rows132_2)) 100746263672350956572268406806757580266850458774837007482880 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![8022,-5065,-5609,6125,-3147,1718,9218]), (1,![890,4772,-6643,-2125,-6086,-9345,-2539]), (1,![5081,2730,3799,6539,-4226,1969,1880]), (1,![-3003,-6641,-3156,-3898,5931,2411,2245])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![77,79,82,83,84,85,86,87,88,89,90,96,97]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

def face66 : Ticket ledger :=
  PaidTree.finishCover rows66_0 240156287496722573956965466112 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![5647,-3295,-8412,1238,-1744,-752,6195]), (1,![-4371,-8068,-2524,-4484,8233,5109,2406]), (1,![1873,2835,-3737,1531,-5017,-6197,-611]), (1,![-6744,3999,-2981,-8717,1998,-5908,-7446])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![77,79,83,84,85,86,87,88,89,90,92,96,97]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

def face67 : Ticket ledger :=
  PaidTree.finishCover rows67_0 245103211950585636539863138304 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![9197,3869,-6867,-799,-3572,1751,7500]), (1,![-2418,-1201,-5952,1763,-4967,-8976,-1814]), (1,![2221,9141,-1703,-6367,-2342,-3011,-5840]), (1,![2150,104,3808,7463,-7554,-2698,2516])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![77,78,81,82,83,84,85,87,88,90,91,92,94,95,97,98,99,100,102,103]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

theorem check69_1 :
    Thirteen.Loss.Test (select ledger ![104,105,108,113,114,115,116,117,118,119,121,123,124,125,126,127,128,130,131,132]) witness69 := by
  decide +kernel

def rows69_1 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_1

theorem check69_2 :
    Thirteen.Loss.Test (select ledger ![133,134,135,136,139,140,145,148,154,155,159,160,161,162,164,165,167,168,169,172]) witness69 := by
  decide +kernel

def rows69_2 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_2

theorem check69_3 :
    Thirteen.Loss.Test (select ledger ![175,179,182,183,185,186,187,188,189,190,191,192,196,197,198,199,200,202,205]) witness69 := by
  decide +kernel

def rows69_3 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_3

def face69 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows69_0 rows69_1) (PaidTree.union rows69_2 rows69_3)) 60975736429150654133121775445599568227061509944497392697999360 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![-4269,-707,3891,2785,-294,-974,-4879]), (1,![-2683,-1347,6995,3545,4654,7742,-2033]), (1,![2006,8350,5871,-8265,4883,6037,-6864]), (1,![-8398,-5286,-1203,-3368,7375,-1623,-4993])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,82,84,85,87,88,90,92,93,94,95,96,97,98,99,100,101,102]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

theorem check102_1 :
    Thirteen.Loss.Test (select ledger ![103,104,105,106,108,111,113,114,115,116,117,118,119,120,121,123,124,125,126,127]) witness102 := by
  decide +kernel

def rows102_1 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_1

theorem check102_2 :
    Thirteen.Loss.Test (select ledger ![128,130,131,132,133,134,135,136,139,140,144,145,147,148,149,150,151,154,155,156]) witness102 := by
  decide +kernel

def rows102_2 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_2

theorem check102_3 :
    Thirteen.Loss.Test (select ledger ![161,162,164,165,167,169,172,175,179,183,185,186,187,188,189,190,191,192,196,197]) witness102 := by
  decide +kernel

def rows102_3 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_3

theorem check102_4 :
    Thirteen.Loss.Test (select ledger ![198,199,200,205]) witness102 := by
  decide +kernel

def rows102_4 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_4

def face102 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows102_0 rows102_1) (PaidTree.union rows102_2 (PaidTree.union rows102_3 rows102_4))) 54547978121756289435711751912384835877552227460456646017286144 (by decide +kernel)

def witness80 : List (Row 7) := [(1,![-8558,-7905,-582,4571,534,-6728,-3347]), (1,![-149,-1735,-6093,-3910,4267,1128,1450]), (1,![-5088,2032,6033,-7028,7676,2743,-8372]), (1,![-911,-5509,5111,3794,4751,6776,4072])]

theorem check80_0 :
    Thirteen.Loss.Test (select ledger ![77,78,81,82,83,84,85,87,88,93,95,96,97,98,100,101,104,105,106,108]) witness80 := by
  decide +kernel

def rows80_0 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_0

theorem check80_1 :
    Thirteen.Loss.Test (select ledger ![110,111,112]) witness80 := by
  decide +kernel

def rows80_1 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_1

def face80 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows80_0 rows80_1) 9557422529494055453937894097420288 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![-3476,-665,3092,5285,-6170,-5217,-3463]), (1,![5715,8776,7689,-3646,2113,8338,-1217]), (1,![3596,4357,-3613,-4250,-2097,-1799,282]), (1,![6504,-1883,-4272,6379,-7284,104,9297])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,81,82,83,84,85,88,93,95,96,97,98,100,101,104,106,107,108]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

theorem check111_1 :
    Thirteen.Loss.Test (select ledger ![109,112,114,115,118,127,139,148]) witness111 := by
  decide +kernel

def rows111_1 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_1

def face111 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows111_0 rows111_1) 357508992006176005252016771221800279921917952 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![-1872,-561,485,-5869,3402,703,-1560]), (1,![7429,8156,8216,-7048,1465,7322,-676]), (1,![4987,-3247,-3400,2951,-481,4032,9830]), (1,![-4050,-4753,4547,-2555,9275,5441,683])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,82,83,84,87,88,93,95,96,97,98,101,106,112,206,207,208,210]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

theorem check110_1 :
    Thirteen.Loss.Test (select ledger ![211,212,213,214,216,217,218,220,221]) witness110 := by
  decide +kernel

def rows110_1 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_1

def face110 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows110_0 rows110_1) 5843906591291430683335738366278525760606037030115864779391145869312 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![-6872,206,7533,-5030,9502,4098,-9551]), (1,![-1520,397,-3269,-5823,1426,-4068,-2589]), (1,![5207,6815,5085,-4330,1793,7910,-298]), (1,![-4831,-7303,-2585,4693,2107,-2017,1403])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,81,84,85,87,88,93,95,97,98,100,104,105,106,108,109,110,112]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

def face76 : Ticket ledger :=
  PaidTree.finishCover rows76_0 7607696664277877444530135514480640 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![-4703,1288,-865,-7792,8097,-231,-6553]), (1,![-888,-1623,-4856,1289,-5079,-6899,399]), (1,![-2908,-8938,-7280,4201,-1783,-5350,4464]), (1,![8283,3974,-4760,-4466,2332,4869,6079])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,81,83,84,85,88,90,92,93,94,95,97,98,99,100,102,103,104]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

theorem check77_1 :
    Thirteen.Loss.Test (select ledger ![105,106,108,110,111,113,114,115,116,117,118,119,120,123,125,126,127,128,130,131]) witness77 := by
  decide +kernel

def rows77_1 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_1

theorem check77_2 :
    Thirteen.Loss.Test (select ledger ![132,133,134,135,136,137,139,140,154,155,156,159,160,161,162,165,167,169,172,175]) witness77 := by
  decide +kernel

def rows77_2 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_2

theorem check77_3 :
    Thirteen.Loss.Test (select ledger ![179,182,183,185,186,187,188,189,190,191,192,196,197,198,199,200,205]) witness77 := by
  decide +kernel

def rows77_3 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_3

def face77 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows77_0 rows77_1) (PaidTree.union rows77_2 rows77_3)) 54547984251717255528213043069327638425838611118374643824590848 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![-5207,-8425,-3907,7989,-1046,-4642,1938]), (1,![-5984,-5164,-3063,-5000,6140,-2254,-2586]), (1,![1464,594,-6238,840,-7768,-7685,1342]), (1,![-5909,1403,6035,3233,-922,-3780,-9367])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,83,84,85,87,88,92,93,97,98,100,104,105,106,108,109,110,111]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 5011513582209654469082394925203456 (by decide +kernel)

def witness200 : List (Row 7) := [(1,![6475,9074,7429,-604,-5103,1281,-4865]), (1,![-3255,-4143,973,8922,-1875,-1556,1882]), (1,![-6697,471,-439,-2641,1082,-4783,-8163]), (1,![-1612,502,-6607,3612,-8322,-8546,-2476])]

theorem check200_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,81,82,83,84,87,88,92,93,95,97,98,100,103,104,105,106,108]) witness200 := by
  decide +kernel

def rows200_0 : PaidTree.Certified ledger witness200 :=
  PaidTree.certify check200_0

theorem check200_1 :
    Thirteen.Loss.Test (select ledger ![110,111,113,114,115,116,117,121,123,125,130,131,132,134,135,139,148,154,155,156]) witness200 := by
  decide +kernel

def rows200_1 : PaidTree.Certified ledger witness200 :=
  PaidTree.certify check200_1

theorem check200_2 :
    Thirteen.Loss.Test (select ledger ![159,160,161,164,165,169,172,182,183,186,187,196,206,207,208,210,211,213,214,216]) witness200 := by
  decide +kernel

def rows200_2 : PaidTree.Certified ledger witness200 :=
  PaidTree.certify check200_2

theorem check200_3 :
    Thirteen.Loss.Test (select ledger ![217,218,221,222,223]) witness200 := by
  decide +kernel

def rows200_3 : PaidTree.Certified ledger witness200 :=
  PaidTree.certify check200_3

def face200 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows200_0 rows200_1) (PaidTree.union rows200_2 rows200_3)) 24372288007474474384551313379016974149298718063512811437092644061184 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![-5758,2036,5602,2784,-602,-3866,-9456]), (1,![6421,7258,6328,426,-1003,6655,856]), (1,![-4730,-6527,1502,6364,4250,1634,591]), (1,![1796,-754,-5128,7180,-8975,-6170,3080])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,83,84,85,87,88,93,95,98,100,104]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 21917025707415006763881196421120 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![2454,6664,4459,-7682,4930,6446,-4218]), (1,![2220,5391,7787,128,811,6954,-3093]), (1,![5946,4849,-4013,-3915,-4699,-3082,2660]), (1,![7326,1731,-1829,5062,-7276,756,8096])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,81,84,85,87,88,92,93,98,108,110,154,155,156,159,161,162,164]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

theorem check91_1 :
    Thirteen.Loss.Test (select ledger ![165,169,172,182,183,186]) witness91 := by
  decide +kernel

def rows91_1 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_1

def face91 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows91_0 rows91_1) 116476475517043350153159628347546020480867515661721534464 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![4088,8793,4421,-4747,-1727,2217,-3444]), (1,![-1189,2876,-6484,-3128,-2904,-6877,-4289]), (1,![-8709,-2699,6009,-3050,6756,-541,-8337]), (1,![-2449,-2667,1508,7639,-6552,-6891,-475])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![77,78,81,83,84,85,87,88,92,93,97,98,105,108,110,111]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 4259796775820967251639363983900672 (by decide +kernel)

def witness130 : List (Row 7) := [(1,![6071,4632,-7586,-7865,2414,2461,2449]), (1,![1714,-7076,-1818,5483,527,3007,8582]), (1,![-7278,-5329,2089,-2822,8755,3159,-3143]), (1,![-2685,241,-5896,-317,-4151,-8655,-3233])]

theorem check130_0 :
    Thirteen.Loss.Test (select ledger ![77,78,83,84,85,87,88,92,97,114,115,119,120]) witness130 := by
  decide +kernel

def rows130_0 : PaidTree.Certified ledger witness130 :=
  PaidTree.certify check130_0

def face130 : Ticket ledger :=
  PaidTree.finishCover rows130_0 2056149719920257634381065155866787840 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![-1870,1133,-1897,6104,-7839,-8264,-2918]), (1,![6573,3230,7277,5086,-2632,5503,3042]), (1,![7260,4781,-3555,-754,-5610,-1141,2146]), (1,![-756,8088,5549,-6024,370,-325,-8809])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![77,79,83,84,87,88,92,97,105,107,114,115,118,121,124,125,127]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

def face162 : Ticket ledger :=
  PaidTree.finishCover rows162_0 236997400798961791292060438056633630720 (by decide +kernel)

def witness138 : List (Row 7) := [(1,![3592,-4830,-1036,3772,1901,5459,9565]), (1,![-5845,-6587,-7881,7079,-3445,-7889,1189]), (1,![-907,-2465,-4614,-5968,5313,1985,1850]), (1,![-7217,-5214,3938,-149,7501,1998,-1913])]

theorem check138_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,83,84,87,88,92,97,115,121,123,124]) witness138 := by
  decide +kernel

def rows138_0 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_0

def face138 : Ticket ledger :=
  PaidTree.finishCover rows138_0 34601466429178476046692355328415105024 (by decide +kernel)

def witness142 : List (Row 7) := [(1,![1310,2438,210,-9290,5890,4890,-1067]), (1,![5113,9676,3878,-3497,-4818,-7,-4239]), (1,![-4508,412,-3987,39,-3420,-8706,-5211]), (1,![7195,469,-8305,1202,-5509,-507,7327])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,83,84,85,87,88,97,103,115,123,125]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

def face142 : Ticket ledger :=
  PaidTree.finishCover rows142_0 53210668506459025562267013179959672832 (by decide +kernel)

def witness163 : List (Row 7) := [(1,![2357,6001,2157,3797,-9741,-5577,-5438]), (1,![6514,5625,-940,-7412,60,2422,-537]), (1,![2888,-3910,-2152,5534,-1800,1656,8230]), (1,![-6607,-4127,-9477,28,-1364,-7763,-1542])]

theorem check163_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,83,84,87,88,92,94,97,99,105,114,115,118,119,126,127]) witness163 := by
  decide +kernel

def rows163_0 : PaidTree.Certified ledger witness163 :=
  PaidTree.certify check163_0

def face163 : Ticket ledger :=
  PaidTree.finishCover rows163_0 256271045132198885209937937656719605760 (by decide +kernel)

def witness157 : List (Row 7) := [(1,![-3035,2603,8879,2198,-200,533,-4437]), (1,![-6846,-2833,-3555,-451,122,-6918,-3504]), (1,![-3095,-8624,1290,-1220,8187,7154,3907]), (1,![5859,-3287,-2613,9667,-5736,-811,7263])]

theorem check157_0 :
    Thirteen.Loss.Test (select ledger ![77,79,83,84,85,87,88,92,94,97,99,105,114,115,119,126,127]) witness157 := by
  decide +kernel

def rows157_0 : PaidTree.Certified ledger witness157 :=
  PaidTree.certify check157_0

def face157 : Ticket ledger :=
  PaidTree.finishCover rows157_0 255938738133291039636484750367946440704 (by decide +kernel)

def witness159 : List (Row 7) := [(1,![5962,6105,-3109,-8289,519,595,-240]), (1,![5588,3682,5196,2492,-1436,6347,1984]), (1,![5519,2029,-5540,2593,-9869,-7702,3709]), (1,![-1660,6711,5712,-4282,502,-122,-9068])]

theorem check159_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,84,85,87,88,97,107,114,115,118,127]) witness159 := by
  decide +kernel

def rows159_0 : PaidTree.Certified ledger witness159 :=
  PaidTree.certify check159_0

def face159 : Ticket ledger :=
  PaidTree.finishCover rows159_0 170535960439974346637513370806003957760 (by decide +kernel)

def witness160 : List (Row 7) := [(1,![529,-3406,-7188,-4028,4580,1647,3845]), (1,![8060,925,-253,177,627,7178,7656]), (1,![3473,396,-5500,4579,-8379,-6151,3301]), (1,![-4763,-9347,4243,7922,2900,2813,3960])]

theorem check160_0 :
    Thirteen.Loss.Test (select ledger ![77,78,83,84,85,87,88,97,102,107,112,114,115,116,118,127,133,139]) witness160 := by
  decide +kernel

def rows160_0 : PaidTree.Certified ledger witness160 :=
  PaidTree.certify check160_0

def face160 : Ticket ledger :=
  PaidTree.finishCover rows160_0 707957947430109184910382946563027103645696 (by decide +kernel)

def witness161 : List (Row 7) := [(1,![-1290,7274,7110,1236,-4331,-2713,-9043]), (1,![-1381,522,-4674,-7689,2379,-2702,-2061]), (1,![9662,6564,-1228,-5976,-1005,4355,3734]), (1,![-1748,-1925,5107,-1901,8634,8146,99])]

theorem check161_0 :
    Thirteen.Loss.Test (select ledger ![78,79,83,84,85,87,88,97,107,114,115,118,127]) witness161 := by
  decide +kernel

def rows161_0 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_0

def face161 : Ticket ledger :=
  PaidTree.finishCover rows161_0 170535960439983866928342836010754768896 (by decide +kernel)

def witness171 : List (Row 7) := [(1,![2230,8000,-3100,-3266,-5311,-5979,-4251]), (1,![9299,-636,-1799,4077,-2500,4997,7954]), (1,![2705,3960,3640,7726,-7311,-3470,-803]), (1,![-1102,4459,8595,-3605,3475,5218,-4243])]

theorem check171_0 :
    Thirteen.Loss.Test (select ledger ![77,79,83,84,85,87,88,97,99,105,115,118,127]) witness171 := by
  decide +kernel

def rows171_0 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_0

def face171 : Ticket ledger :=
  PaidTree.finishCover rows171_0 170515070191917254706193419261634936832 (by decide +kernel)

def witness173 : List (Row 7) := [(1,![-3856,2209,-3515,-7855,2906,-2563,-4219]), (1,![-1816,-463,-6762,-3638,-76,-5386,-940]), (1,![5147,8263,-467,3755,-9517,-7508,-2150]), (1,![7438,-5158,-6456,3308,-981,2834,8757])]

theorem check173_0 :
    Thirteen.Loss.Test (select ledger ![77,79,83,84,85,87,88,90,94,97,99,115,118]) witness173 := by
  decide +kernel

def rows173_0 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_0

def face173 : Ticket ledger :=
  PaidTree.finishCover rows173_0 373846187673796339016732324533370880 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![6609,6335,3780,-3296,-1984,2235,-2607]), (1,![2645,-2622,6238,7495,-362,5025,6277]), (1,![-1559,-6184,-5044,-3691,9195,4775,7242]), (1,![-6847,-3839,-4620,4395,-3371,-6851,-1155])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,83,84,87,88,90,94,97,99,115,118,154,155,156,160,161,164,165]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

theorem check174_1 :
    Thirteen.Loss.Test (select ledger ![167,169,171,172,179,183,185,187,188,189,190,191,192,196,197,198,199,200,203,205]) witness174 := by
  decide +kernel

def rows174_1 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_1

def face174 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows174_0 rows174_1) 67403384351211875819691905358314098319110843149753033569599488 (by decide +kernel)

def witness220 : List (Row 7) := [(1,![-196,5021,9264,3718,-1558,2203,-3962]), (1,![-3196,-8227,1948,4266,4605,4284,3791]), (1,![-1,2389,-2652,4276,-7387,-8155,-1815]), (1,![-9472,1173,1825,-7048,4667,-3204,-8162])]

theorem check220_0 :
    Thirteen.Loss.Test (select ledger ![77,79,83,84,85,87,88,95,97,98,99,102,104,105,113,114,116,118,128,130]) witness220 := by
  decide +kernel

def rows220_0 : PaidTree.Certified ledger witness220 :=
  PaidTree.certify check220_0

theorem check220_1 :
    Thirteen.Loss.Test (select ledger ![133,134,135,136,139,140,141,142,143]) witness220 := by
  decide +kernel

def rows220_1 : PaidTree.Certified ledger witness220 :=
  PaidTree.certify check220_1

def face220 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows220_0 rows220_1) 21768884305637793329388903844324107163271168 (by decide +kernel)

def witness221 : List (Row 7) := [(1,![2834,5298,9003,2497,-2010,2492,-4014]), (1,![-7314,-86,-2740,-2419,-126,-6430,-7617]), (1,![-1346,151,-3265,6785,-8909,-7188,-1621]), (1,![-6053,-8478,-868,6469,4070,869,4818])]

theorem check221_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,83,84,87,88,95,97,98,99,102,104,105,113,114,116,118,129,130]) witness221 := by
  decide +kernel

def rows221_0 : PaidTree.Certified ledger witness221 :=
  PaidTree.certify check221_0

theorem check221_1 :
    Thirteen.Loss.Test (select ledger ![135,136]) witness221 := by
  decide +kernel

def rows221_1 : PaidTree.Certified ledger witness221 :=
  PaidTree.certify check221_1

def face221 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows221_0 rows221_1) 132710569703762968613761407225512677343232 (by decide +kernel)

def witness191 : List (Row 7) := [(1,![-2664,6591,6664,-3965,-570,-2336,-9444]), (1,![-2327,-2150,-2778,8547,-7013,-7627,-406]), (1,![2033,336,6455,2750,1844,6010,1804]), (1,![9129,7197,-2486,-1908,-6861,471,2714])]

theorem check191_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,82,83,84,85,87,88,97,98,99,100,113,116,131,132,139,140,148]) witness191 := by
  decide +kernel

def rows191_0 : PaidTree.Certified ledger witness191 :=
  PaidTree.certify check191_0

theorem check191_1 :
    Thirteen.Loss.Test (select ledger ![154,155,156,160,161,162,164,165,169,175,183,187,190,196,198,200]) witness191 := by
  decide +kernel

def rows191_1 : PaidTree.Certified ledger witness191 :=
  PaidTree.certify check191_1

def face191 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows191_0 rows191_1) 2110883926636646458802537683697822244626048156155259528413184 (by decide +kernel)

def witness227 : List (Row 7) := [(1,![-4468,-739,-2606,5633,-7884,-7479,-3663]), (1,![2763,-3269,4441,6519,1876,6341,7639]), (1,![-7892,-7876,-4269,3537,3925,-1633,3389]), (1,![-3174,-5166,-7433,-3639,4348,-1078,4089])]

theorem check227_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,83,84,87,88,90,97,99,102,116,118,128,129,133,139,140]) witness227 := by
  decide +kernel

def rows227_0 : PaidTree.Certified ledger witness227 :=
  PaidTree.certify check227_0

def face227 : Ticket ledger :=
  PaidTree.finishCover rows227_0 2102605160594092064792041323054303075631104 (by decide +kernel)

def witness226 : List (Row 7) := [(1,![9424,-645,595,9303,-5439,3241,7006]), (1,![1990,4348,-5245,-3092,-4339,-6227,-1654]), (1,![1,-8755,-3758,-1968,6555,5676,6122]), (1,![-2686,2001,7616,88,2934,4299,-3267])]

theorem check226_0 :
    Thirteen.Loss.Test (select ledger ![77,79,83,84,85,87,88,90,97,99,102,116,128]) witness226 := by
  decide +kernel

def rows226_0 : PaidTree.Certified ledger witness226 :=
  PaidTree.certify check226_0

def face226 : Ticket ledger :=
  PaidTree.finishCover rows226_0 340365449535329669739545153550292090880 (by decide +kernel)

def witness228 : List (Row 7) := [(1,![206,-3345,7291,5766,2619,8059,1819]), (1,![-2754,7606,6833,-3838,3110,2846,-6322]), (1,![285,-3755,-270,-1020,5005,4523,2097]), (1,![9606,4103,225,7139,-7642,2544,7232])]

theorem check228_0 :
    Thirteen.Loss.Test (select ledger ![77,80,82,83,84,85,86,87,88,89,90,91,93]) witness228 := by
  decide +kernel

def rows228_0 : PaidTree.Certified ledger witness228 :=
  PaidTree.certify check228_0

def face228 : Ticket ledger :=
  PaidTree.finishCover rows228_0 14851804809693171239912210432 (by decide +kernel)

def witness229 : List (Row 7) := [(1,![5444,2365,-1165,4169,-5797,-1109,3236]), (1,![6049,5655,3499,6374,-6663,1306,1889]), (1,![-4812,7325,-363,-6467,-1832,-7481,-8160]), (1,![3254,-2957,-9287,-389,-4315,-6409,4400])]

theorem check229_0 :
    Thirteen.Loss.Test (select ledger ![77,79,80,82,83,84,85,86,87,88,89,90,93,97,99,102,113,116,133,139]) witness229 := by
  decide +kernel

def rows229_0 : PaidTree.Certified ledger witness229 :=
  PaidTree.certify check229_0

def face229 : Ticket ledger :=
  PaidTree.finishCover rows229_0 707787416662770718185966090206938759430144 (by decide +kernel)

def witness244 : List (Row 7) := [(1,![-5906,-6808,-3406,-4979,6517,-376,833]), (1,![-4244,-1691,9063,4117,7206,6976,-1952]), (1,![-6335,1602,489,462,-2354,-6555,-6192]), (1,![2637,-6942,-2451,7618,-208,2863,7559])]

theorem check244_0 :
    Thirteen.Loss.Test (select ledger ![77,79,80,82,83,84,85,87,88,95,97,100,102,113,116,131,139,144,145,147]) witness244 := by
  decide +kernel

def rows244_0 : PaidTree.Certified ledger witness244 :=
  PaidTree.certify check244_0

theorem check244_1 :
    Thirteen.Loss.Test (select ledger ![148,149,150,151]) witness244 := by
  decide +kernel

def rows244_1 : PaidTree.Certified ledger witness244 :=
  PaidTree.certify check244_1

def face244 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows244_0 rows244_1) 5598186665471043738322107877114787980724142080 (by decide +kernel)

def witness289 : List (Row 7) := [(1,![8134,1095,-1683,-2286,2194,6903,8545]), (1,![-2890,-1304,5841,565,8394,6928,-2094]), (1,![-4614,-7421,163,7963,1335,476,2148]), (1,![2043,6481,7937,5570,-4788,2027,-4238])]

theorem check289_0 :
    Thirteen.Loss.Test (select ledger ![78,79,83,84,85,87,88,95,97,100,102,113,116,131,139,144,147,149,151]) witness289 := by
  decide +kernel

def rows289_0 : PaidTree.Certified ledger witness289 :=
  PaidTree.certify check289_0

def face289 : Ticket ledger :=
  PaidTree.finishCover rows289_0 3769525559191532640710285465387001020007055360 (by decide +kernel)

def witness271 : List (Row 7) := [(1,![669,1798,-6249,-8650,3246,-3587,-892]), (1,![-7243,-5596,1865,1351,6936,1276,-2544]), (1,![1574,-7629,-7371,4320,-2754,-1876,8482]), (1,![-6678,-2690,-1765,2161,-5809,-9053,-4557])]

theorem check271_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,82,83,84,85,88,95,97,102,112,116,133,139,145,148]) witness271 := by
  decide +kernel

def rows271_0 : PaidTree.Certified ledger witness271 :=
  PaidTree.certify check271_0

def face271 : Ticket ledger :=
  PaidTree.finishCover rows271_0 402121200985021084202624385444982612991934464 (by decide +kernel)

def witness247 : List (Row 7) := [(1,![-5938,854,2797,-5929,6620,969,-7081]), (1,![-406,-6116,-2086,606,5776,5222,6103]), (1,![5068,1987,-8782,-6668,-4765,-7317,3146]), (1,![6235,7609,3266,-4472,-282,4271,-1640])]

theorem check247_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,84,85,87,88,95,97,102,112,113,116,133,139,146,149]) witness247 := by
  decide +kernel

def rows247_0 : PaidTree.Certified ledger witness247 :=
  PaidTree.certify check247_0

def face247 : Ticket ledger :=
  PaidTree.finishCover rows247_0 803534614568956894607572364685011097023938560 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
