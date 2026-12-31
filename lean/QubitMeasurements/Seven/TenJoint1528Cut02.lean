import QubitMeasurements.Seven.TenJoint1528Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness83 : List (Row 7) := [(1,![5978,189,-185,-8206,9088,8982,-2541]), (1,![4713,2371,-781,-5303,-204,1136,4772]), (1,![-5380,4289,-9966,779,3018,-653,-8226]), (1,![-3614,-8712,-19,-1973,2867,-4190,1753])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,11,20,33,35,44,58,59]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

def face83 : Ticket ledger :=
  PaidTree.finishCover rows83_0 864708763591903728 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![-2354,-7868,4358,955,-2270,-6233,6779]), (1,![-7434,1720,-3517,7120,-6037,-7685,-1181]), (1,![-5998,-5838,-2204,366,5650,-664,-7141]), (1,![-1780,-1007,-7984,-6944,5142,-1267,-1267])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,8,11,35,44,53,54,58,61,63]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

def face84 : Ticket ledger :=
  PaidTree.finishCover rows84_0 11844484646530189792 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![4448,-3293,-2364,-9363,5168,1979,4253]), (1,![-8045,-2618,-8988,-580,4940,-3768,-6144]), (1,![-3551,-9069,3687,2842,403,-2711,-59]), (1,![-1684,-123,6,1970,-6977,-8631,6642])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,11,35,44,53,54,57,63,64,69,71]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 2979320322316478450162 (by decide +kernel)

def witness86 : List (Row 7) := [(1,![-164,-7032,2203,-1604,-1892,-5537,6989]), (1,![4685,-2508,7962,673,1031,6102,235]), (1,![8399,3876,-611,-8317,2215,5044,4852]), (1,![-2728,-5403,-5598,-5270,9508,2574,-5246])]

theorem check86_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,44,53,54,56,60,63,64,67]) witness86 := by
  decide +kernel

def rows86_0 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_0

def face86 : Ticket ledger :=
  PaidTree.finishCover rows86_0 176496086988835783152 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![-2805,-9511,-243,-3659,2815,-4723,2833]), (1,![-2356,-1163,1402,3060,-6583,-8029,5110]), (1,![-421,2809,5797,7000,-6823,-2149,1371]), (1,![-9293,499,-8020,5312,1466,-2926,-7997])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,10,11,44,51,54,56,58,60,61,63,67,69]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

def face87 : Ticket ledger :=
  PaidTree.finishCover rows87_0 750932471259756236278 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![5898,1026,9430,3081,-7989,-624,8206]), (1,![-1801,9211,-2983,3616,-3611,-2396,-2125]), (1,![-7485,-3749,-188,7501,-4768,-9397,-204]), (1,![-2431,-37,1450,4597,608,2349,-5297])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,10,11,20,44,53,54,57,58,60,61,63,69]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

def face88 : Ticket ledger :=
  PaidTree.finishCover rows88_0 603437331663559855538 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![6211,1101,5033,-446,-311,6295,698]), (1,![-1626,-602,2988,8558,-6035,-4959,3356]), (1,![-401,-7862,6128,1289,-2720,-5195,8833]), (1,![-7654,-6050,-5305,-4986,7485,-2954,-3193])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,7,8,10,11,20,33,44,53,54,57,58,60,61,67,69]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

def face89 : Ticket ledger :=
  PaidTree.finishCover rows89_0 741787912224971427298 (by decide +kernel)

def witness90 : List (Row 7) := [(1,![-8479,-5482,-7220,-1057,7380,-6653,-5966]), (1,![-3121,7335,-5205,4724,-2350,-465,-7931]), (1,![279,936,1048,1809,-2391,-659,572]), (1,![4271,3903,-4432,-8559,5852,7419,-1073])]

theorem check90_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,7,8,10,11,20,33,44,53,54,57,58,60,61,67,69]) witness90 := by
  decide +kernel

def rows90_0 : PaidTree.Certified ledger witness90 :=
  PaidTree.certify check90_0

def face90 : Ticket ledger :=
  PaidTree.finishCover rows90_0 741787912224971427282 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![2734,-1821,207,-3971,7033,8306,-3936]), (1,![8104,-3098,4173,-6880,199,2667,8120]), (1,![-841,-6915,7085,5187,-4931,-3436,3856]), (1,![5108,6264,5683,3155,-5113,3472,1915])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,10,11,33,44,53,57,58,60,66,67,71]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

def face93 : Ticket ledger :=
  PaidTree.finishCover rows93_0 2584138462188202364338 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-4350,-3895,4119,7842,-8416,-9242,4285]), (1,![-4650,-4354,-5435,-1158,3851,-2554,-3053]), (1,![-1701,-7545,-1346,-3062,3432,-1600,652]), (1,![7518,-2984,7187,-5267,-1587,2337,8477])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,11,33,44,60,66,67]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 222513867989897448944 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![-5441,-3906,-1879,2579,5112,2204,-7092]), (1,![-238,-7174,-1833,-5747,4021,-1545,2775]), (1,![8219,-699,4283,-5586,3007,9153,2297]), (1,![1658,-5722,8644,5393,-6972,-2991,6057])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,10,11,20,33,44,53,58,60,65,71]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

def face95 : Ticket ledger :=
  PaidTree.finishCover rows95_0 2399526906263032040882 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![-2457,4020,-7593,-2945,5490,2274,-8072]), (1,![4776,-5661,5866,-3480,4906,7121,825]), (1,![-3512,-4999,-2268,-1511,5908,620,-5109]), (1,![7667,5174,-1661,-8769,3293,6611,2831])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,9,20,33,35,46,53,62,65]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

def face96 : Ticket ledger :=
  PaidTree.finishCover rows96_0 41514251776796132272 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![-1264,7794,-6772,134,-1890,-1920,-2445]), (1,![910,-363,3793,2929,3242,7977,-6194]), (1,![9839,5371,2419,-5294,-2138,4825,6547]), (1,![-847,-3198,-5819,-7959,9017,3058,-3571])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,9,20,35,44,53,62,65,70]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 1222105819709059367856 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![-1349,-1486,-3855,-3079,7634,6636,-7241]), (1,![-1316,9805,-1605,5466,-3906,368,-3884]), (1,![9548,-345,7497,-3654,-443,6468,5588]), (1,![2292,1221,-5130,-6874,5121,3735,-1102])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,9,20,33,44,53,54,65,70]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

def face98 : Ticket ledger :=
  PaidTree.finishCover rows98_0 1217512148063371658160 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![-1761,-7950,6624,6596,-3587,-2227,1943]), (1,![-7124,-3969,-4834,1756,2936,-4537,-4623]), (1,![4084,7,5271,872,-6783,-3216,8521]), (1,![-5424,4583,-2222,7253,-5697,-8005,-1482])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,9,11,20,33,38,44,53,55,65]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

def face99 : Ticket ledger :=
  PaidTree.finishCover rows99_0 36938542019347745712 (by decide +kernel)

def witness100 : List (Row 7) := [(1,![6202,-3780,7310,-2010,138,5433,4536]), (1,![-4131,-4590,4742,8462,-6691,-6918,2394]), (1,![-6500,-7742,-2079,1576,7261,1157,-8105]), (1,![1476,2162,4440,4672,-1565,4610,-2823])]

theorem check100_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,11,20,35,38,46,53,55,65]) witness100 := by
  decide +kernel

def rows100_0 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_0

def face100 : Ticket ledger :=
  PaidTree.finishCover rows100_0 36938594821675682224 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![6310,5737,6473,3819,-5843,3306,4183]), (1,![-5852,2325,-2496,8209,-4769,-4214,-3256]), (1,![-2807,6736,-7152,2126,-2159,-1477,-3997]), (1,![-4244,-4032,827,3669,-6198,-8312,7476])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,10,20,33,35,51,54,65]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 36913754388692993508 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![-3471,3505,-2401,5160,-7668,-8024,2732]), (1,![2854,-2629,-2983,-8330,2037,-2066,5948]), (1,![-8750,-5913,-6957,164,5745,-3379,-6377]), (1,![-1790,-6767,6074,1979,-2001,-4460,4056])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,10,20,35,38,47,51,54,55,65,68]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

def face103 : Ticket ledger :=
  PaidTree.finishCover rows103_0 332097829368841111028 (by decide +kernel)

def witness104 : List (Row 7) := [(1,![6388,-3340,8486,-4509,2283,5112,3801]), (1,![113,3229,3388,6922,-9556,-4174,4551]), (1,![-5798,237,-4059,5624,1512,-1051,-6908]), (1,![-5053,-8850,24,275,-1067,-7437,4133])]

theorem check104_0 :
    Thirteen.Loss.Test (select ledger ![2,5,6,7,8,10,11,20,33,35,65,68]) witness104 := by
  decide +kernel

def rows104_0 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_0

def face104 : Ticket ledger :=
  PaidTree.finishCover rows104_0 332041393369722654180 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![-4526,-2448,1177,5233,-5106,-6897,1797]), (1,![4509,7136,1177,168,523,6824,-2619]), (1,![-7194,5369,-7059,6674,14,-1386,-8364]), (1,![2721,3770,6882,5292,-8581,-1976,4462])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,10,11,33,51,58,60]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 1443403689162182134 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![-5989,-4155,-6803,482,5874,-966,-5698]), (1,![4280,2065,860,-5119,7016,9560,-3999]), (1,![3095,-7894,5536,-8145,2771,-155,5935]), (1,![-6016,-4014,-4723,2681,2924,-2758,-4034])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,10,11,20,51,65,68]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

def face107 : Ticket ledger :=
  PaidTree.finishCover rows107_0 332043645126586666484 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![1781,-4711,-1803,-8184,8261,3116,1645]), (1,![-4443,5249,-5806,3109,1203,849,-9480]), (1,![-8671,-7015,-4635,162,4440,-9070,-2689]), (1,![-1363,997,-6443,-4826,3249,-2694,-383])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,7,8,11,20,54,57,61,64,69]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

def face111 : Ticket ledger :=
  PaidTree.finishCover rows111_0 611210527028215286226 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![-8231,-6715,-2235,3287,-183,-8182,-652]), (1,![4638,1283,4414,-1011,-7235,-4948,9535]), (1,![-427,5353,4995,9200,-6664,20,-1579]), (1,![-3242,4957,-7109,1867,-1782,-2920,-2475])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,11,20,54,64,69,71]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

def face112 : Ticket ledger :=
  PaidTree.finishCover rows112_0 2969943810265748343282 (by decide +kernel)

def witness113 : List (Row 7) := [(1,![-4040,-1647,-1602,2126,3160,1417,-5610]), (1,![5310,3486,-5239,-9336,7341,9608,-2002]), (1,![-3405,-8746,-408,-2371,5173,-1670,-228]), (1,![-6622,2932,-8352,1623,3045,-1688,-8027])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,11,20,53,54,57,61,69]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

def face113 : Ticket ledger :=
  PaidTree.finishCover rows113_0 592772790153760475506 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![4568,-2883,8672,1026,-7553,-4827,9294]), (1,![746,6809,478,4297,-4737,-939,-382]), (1,![8101,3846,4952,-2618,184,8455,1060]), (1,![-3592,5522,68,8578,-4520,-2072,-3508])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,10,11,20,31,33,54,56,60]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

def face106 : Ticket ledger :=
  PaidTree.finishCover rows106_0 1242993507892727222 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![-1520,-4627,3603,-1788,3140,158,1099]), (1,![2654,-5672,5056,-9336,7847,6146,-479]), (1,![5876,6597,-2978,-451,165,7805,-6719]), (1,![7488,1693,7249,3065,-5338,1117,7306])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,8,9,10,12,18,33]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 8590202861 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![-978,1669,-8974,-5040,7524,8556,-7402]), (1,![5226,1134,-790,-5534,314,1982,3807]), (1,![-2892,-9600,3709,-4287,6508,-1646,2434]), (1,![-7958,-1931,-2247,5056,944,-4486,-4976])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,12,27,29,33]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 9261028222 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![6990,5004,6112,1747,-7756,-138,5508]), (1,![-391,-4834,7355,2583,-4451,-8307,6583]), (1,![6485,3759,52,-5013,-477,5188,2272]), (1,![2983,-6118,2917,-8069,4446,2007,4596])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,11,27,29,33]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 9261027198 (by decide +kernel)

def witness153 : List (Row 7) := [(1,![-3325,3445,-8121,-5068,4997,-1064,-7979]), (1,![-2806,3842,-3416,4630,-5224,-5240,-3847]), (1,![-1040,-3723,4507,4842,3448,5140,-3103]), (1,![-8939,-7710,1429,5421,5983,-6703,-3446])]

theorem check153_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,9,12,14,33,72,73,74]) witness153 := by
  decide +kernel

def rows153_0 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_0

def face153 : Ticket ledger :=
  PaidTree.finishCover rows153_0 33056565380096106451929 (by decide +kernel)

def witness136 : List (Row 7) := [(1,![5699,6083,-1798,-6895,-4644,1922,2320]), (1,![-4503,-434,-3234,3047,-6389,-9674,3733]), (1,![2704,7848,-6271,-6258,-3649,307,-1839]), (1,![-6316,1080,-6851,1991,4926,-1611,-8790])]

theorem check136_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,14,33,72,73,74]) witness136 := by
  decide +kernel

def rows136_0 : PaidTree.Certified ledger witness136 :=
  PaidTree.certify check136_0

def face136 : Ticket ledger :=
  PaidTree.finishCover rows136_0 33056565380096106447865 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![684,1489,-1438,-1354,-5468,-6234,7334]), (1,![1546,2817,-1852,-1527,-1569,208,466]), (1,![1075,5478,-9337,-9784,-2102,-5456,4312]), (1,![-9795,-7733,-2698,260,7949,-5593,-5231])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,9,12,14,72,73,74]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

def face128 : Ticket ledger :=
  PaidTree.finishCover rows128_0 33056565380087516517113 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![-9901,-4585,-3681,2742,4844,-6064,-5360]), (1,![846,6134,-6523,-6832,2197,3786,-7569]), (1,![498,-5803,5643,1210,8385,6895,-3247]), (1,![-986,-2764,3466,6656,-1170,-1145,1842])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,8,9,12,14,33,72,73,74]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

def face150 : Ticket ledger :=
  PaidTree.finishCover rows150_0 33056565380096106451945 (by decide +kernel)

def witness134 : List (Row 7) := [(1,![-4734,-5892,5394,9607,-3099,-4403,-1873]), (1,![-7038,-6876,-3637,-835,8966,804,-9357]), (1,![3741,-3224,7459,2399,2784,8584,-1330]), (1,![3744,2751,1415,-1100,-1492,2499,2671])]

theorem check134_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,12,14,29,30,72,73,74]) witness134 := by
  decide +kernel

def rows134_0 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_0

def face134 : Ticket ledger :=
  PaidTree.finishCover rows134_0 33056565380089127130106 (by decide +kernel)

def witness131 : List (Row 7) := [(1,![-3658,962,-1951,4943,-5968,-9291,2746]), (1,![6807,9123,-3649,-6066,-6536,346,5734]), (1,![-3819,3008,-8916,-5884,2552,-3544,-4749]), (1,![5066,2598,1826,-2026,-3887,981,6082])]

theorem check131_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,7,8,9,12,14,72,73,74]) witness131 := by
  decide +kernel

def rows131_0 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_0

def face131 : Ticket ledger :=
  PaidTree.finishCover rows131_0 33056565380087516517305 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
