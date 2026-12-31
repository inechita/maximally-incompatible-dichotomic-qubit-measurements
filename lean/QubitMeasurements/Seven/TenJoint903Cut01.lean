import QubitMeasurements.Seven.TenJoint903Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness52 : List (Row 7) := [(1,![2735,1615,1669,-4387,7883,3491,-6638]), (1,![-6831,193,-8603,-7211,1295,-640,-900]), (1,![5017,9412,-4503,4976,4759,-1514,7384]), (1,![-4546,-2956,-1706,1994,3675,-9224,763])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![0,1,5,7,8,9,10,11,12,13,14,18,22,29,31,32,33,34,35,40]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

theorem check52_1 :
    Thirteen.Loss.Test (select ledger ![41,42,46,47,48,52,54,55,66,75,76,77,82,90,93]) witness52 := by
  decide +kernel

def rows52_1 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_1

def face52 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows52_0 rows52_1) 11146560583215945125820923811 (by decide +kernel)

def witness273 : List (Row 7) := [(1,![-6703,-9214,628,-463,-6477,-2263,156]), (1,![3209,-1662,7425,-2964,4336,2364,-8138]), (1,![-6360,-2761,-6667,-8519,2763,-1241,-5782]), (1,![2074,2165,-80,-4290,-5621,9367,547])]

theorem check273_0 :
    Thirteen.Loss.Test (select ledger ![1,3,7,8,9,10,11,12,13,14,15,16,17,22,23,29,30,31,32,33]) witness273 := by
  decide +kernel

def rows273_0 : PaidTree.Certified ledger witness273 :=
  PaidTree.certify check273_0

theorem check273_1 :
    Thirteen.Loss.Test (select ledger ![40,42,44,45,47,49,52,55,75]) witness273 := by
  decide +kernel

def rows273_1 : PaidTree.Certified ledger witness273 :=
  PaidTree.certify check273_1

def face273 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows273_0 rows273_1) 37778973157332021936010 (by decide +kernel)

def witness289 : List (Row 7) := [(1,![-6278,-260,-7335,629,2287,-7833,2287]), (1,![-3413,-4703,2257,1874,-9730,1878,3753]), (1,![-6620,-8695,4040,-5736,268,-1848,-8531]), (1,![2258,-1482,4976,7948,-15,-5629,2807])]

theorem check289_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,8,11,12,13,14,15,16,17,18,22,23,24,29,30,31,32]) witness289 := by
  decide +kernel

def rows289_0 : PaidTree.Certified ledger witness289 :=
  PaidTree.certify check289_0

theorem check289_1 :
    Thirteen.Loss.Test (select ledger ![33,34,35,40,42,43,44,45,47,48,49,51,52,54,55,56,66,70,76,77]) witness289 := by
  decide +kernel

def rows289_1 : PaidTree.Certified ledger witness289 :=
  PaidTree.certify check289_1

theorem check289_2 :
    Thirteen.Loss.Test (select ledger ![82,83,87,89,90,93,94,95]) witness289 := by
  decide +kernel

def rows289_2 : PaidTree.Certified ledger witness289 :=
  PaidTree.certify check289_2

def face289 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows289_0 (PaidTree.union rows289_1 rows289_2)) 71351029801759097136225974667 (by decide +kernel)

def witness82 : List (Row 7) := [(1,![-595,-4754,4066,-5780,-4390,6874,-5841]), (1,![6431,7520,-394,4519,-6013,5333,6940]), (1,![-2770,3274,-7147,-6792,1911,3013,-1236]), (1,![-7113,-3180,-5675,-115,-6396,-3900,4021])]

theorem check82_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,7,8,9,10,11,12,13,14,15,17,19,22,23,24,29,30,31]) witness82 := by
  decide +kernel

def rows82_0 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_0

theorem check82_1 :
    Thirteen.Loss.Test (select ledger ![32,33,34,35,40,42,43,44,45,46,47,48,49,50,52,53,55,61,75]) witness82 := by
  decide +kernel

def rows82_1 : PaidTree.Certified ledger witness82 :=
  PaidTree.certify check82_1

def face82 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows82_0 rows82_1) 37781289494131767967657 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![-6776,-2050,-6325,-7418,-3362,4589,-1133]), (1,![-6047,-9223,4454,-847,-5015,-1645,-2944]), (1,![2848,2531,-279,6420,-7780,4318,8728]), (1,![-3064,2078,-6329,1739,1730,-7587,3722])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,10,11,12,13,14,17,18,22,23,24,29,30,31,40,42,44]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

theorem check66_1 :
    Thirteen.Loss.Test (select ledger ![45,49,55,56]) witness66 := by
  decide +kernel

def rows66_1 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_1

def face66 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows66_0 rows66_1) 108707618914466955 (by decide +kernel)

def witness356 : List (Row 7) := [(1,![-5707,196,-7013,-9322,3396,2176,-4322]), (1,![2478,3789,-1101,-964,9229,-3748,-2312]), (1,![-3263,1983,-6079,2707,-915,-6978,6675]), (1,![-7115,-9036,3554,-2195,-1562,-5700,-5604])]

theorem check356_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,8,10,11,12,13,14,15,18,22,23,29,30,31,33,40,42]) witness356 := by
  decide +kernel

def rows356_0 : PaidTree.Certified ledger witness356 :=
  PaidTree.certify check356_0

theorem check356_1 :
    Thirteen.Loss.Test (select ledger ![44,45,49,51,52,55,56,66,70,86,87,88,90,91,94,95]) witness356 := by
  decide +kernel

def rows356_1 : PaidTree.Certified ledger witness356 :=
  PaidTree.certify check356_1

def face356 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows356_0 rows356_1) 63676542025235807929301794187 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![1279,4682,-4399,-1871,1216,2276,1262]), (1,![5532,1195,5496,-946,-5991,9611,-1552]), (1,![-5314,-8009,2402,-8695,2726,682,-9729]), (1,![6286,3533,6682,4470,7428,-1404,-1147])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![0,7,8,9,10,11,12,13,14,16,17,22,31,32,33,40,42,55]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

def face70 : Ticket ledger :=
  PaidTree.finishCover rows70_0 36034309613911937 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![1462,2821,-246,-1990,9475,-2807,-2993]), (1,![9685,7661,2794,7050,345,3997,5261]), (1,![-1679,1298,-3197,6011,-762,-8725,7279]), (1,![1105,-5626,9050,3190,-3084,-35,-3218])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,9,10,11,12,13,14,15,16,22,29,31,33,40,42]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

def face71 : Ticket ledger :=
  PaidTree.finishCover rows71_0 5508836753283 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![-7357,-4761,-4202,-1161,8,-7332,-328]), (1,![5852,1433,6737,5928,3726,-2227,-203]), (1,![-3406,-8144,5209,-7766,-474,3766,-9521]), (1,![48,2989,-3130,-1782,9267,-5203,-3029])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,9,10,11,12,13,14,16,17,22,23,24,29,31,32,33,35,40]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

theorem check72_1 :
    Thirteen.Loss.Test (select ledger ![42,47,48,55]) witness72 := by
  decide +kernel

def rows72_1 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_1

def face72 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows72_0 rows72_1) 36456557000752771 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![1874,4986,-2675,-648,9232,-3022,-2571]), (1,![-335,4500,-6781,1236,-3725,1169,7181]), (1,![-6557,-5916,-2628,4275,-878,-9446,3462]), (1,![-7305,-4458,-6318,-8930,-316,496,-5460])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,8,9,10,11,12,13,14,15,16,17,19,22,29,32,33,34]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

theorem check111_1 :
    Thirteen.Loss.Test (select ledger ![42,46,53,54,55,61,75,77]) witness111 := by
  decide +kernel

def rows111_1 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_1

def face111 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows111_0 rows111_1) 188897028282987202740138 (by decide +kernel)

def witness76 : List (Row 7) := [(1,![-2087,-3944,1874,906,-2354,-2462,-628]), (1,![-1875,-5775,3784,4286,-9481,-2099,2573]), (1,![3160,7043,-3699,7811,1202,-6936,9609]), (1,![9062,1211,8274,4447,-1764,6434,-794])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,9,10,11,12,13,14,32,33,34,40,41,42,43,46,51]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

theorem check76_1 :
    Thirteen.Loss.Test (select ledger ![53,54,55,77]) witness76 := by
  decide +kernel

def rows76_1 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_1

def face76 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows76_0 rows76_1) 151115792840914727108267 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![4705,140,6045,9143,-3801,-1993,4478]), (1,![5325,9755,-4959,3752,4346,-570,6801]), (1,![6814,2166,5494,-479,-61,9579,-3263]), (1,![1747,342,2941,-1445,8163,-1982,-4798])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,10,11,12,13,14,22,31,34,40]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 1118843207595 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![695,-5059,7115,-4498,3569,2846,-9058]), (1,![-9894,-7466,-3449,-5767,-2735,-2641,-3232]), (1,![-761,4318,-5859,-4542,7970,-2156,-2505]), (1,![1013,-9,1770,5085,4031,-8959,1098])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,10,11,12,13,14,22,23,24,31,32,34]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

def face84 : Ticket ledger :=
  PaidTree.finishCover rows84_0 23651712171 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![-5377,-628,-7690,-1455,-5484,1964,4628]), (1,![4586,8310,-5004,3950,6445,-5402,2845]), (1,![6868,4534,3025,7762,-5327,5113,8333]), (1,![-1691,-3156,2580,4691,26,-6388,1014])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![1,3,7,10,11,12,13,14,15,17,22,23,24,30,31,40]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 1102762409098 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![9137,7847,852,3612,957,6023,4005]), (1,![-1359,-5714,5561,-2732,-3595,4477,-4506]), (1,![284,1064,-672,-6583,8412,-45,-7688]), (1,![3817,-2151,8239,6011,3921,-6608,-2127])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,8,10,11,12,13,14,17,18,22,24,29,30,31,40,49,54,61]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

theorem check96_1 :
    Thirteen.Loss.Test (select ledger ![66,70,83,86,87,88,89,90,91,94,95]) witness96 := by
  decide +kernel

def rows96_1 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_1

def face96 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows96_0 rows96_1) 64305183453644373534188141835 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![-4419,-4685,78,-7263,6321,-3994,-8764]), (1,![7444,7949,773,5891,7646,-3840,2142]), (1,![-3734,-981,-3731,3001,108,-7778,2922]), (1,![3331,-3726,9244,1875,-1248,2963,-3169])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,9,10,11,12,13,14,15,17,22,29,31,40,42]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 5500246883971 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![-5414,561,-9030,-7257,-1162,2528,-711]), (1,![6601,6071,904,-1932,4749,4937,-2474]), (1,![-5169,-7842,3879,-6398,1268,-616,-9440]), (1,![620,-1151,1603,-1625,-8629,8297,2058])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![1,7,8,10,11,12,13,14,17,22,23,24,29,31,32,35,40,47,48]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

def face98 : Ticket ledger :=
  PaidTree.finishCover rows98_0 423353345277314 (by decide +kernel)

def witness104 : List (Row 7) := [(1,![-1987,-6072,4969,-79,-7929,3099,-857]), (1,![5698,-8,8009,7414,4103,-4675,-97]), (1,![29,2488,-3338,6455,-4356,-3218,9159]), (1,![7973,7545,68,1827,-1135,7627,3917])]

theorem check104_0 :
    Thirteen.Loss.Test (select ledger ![0,1,8,10,11,12,14,17,18,22,24,31,32,35,40,43,47,48,61,76]) witness104 := by
  decide +kernel

def rows104_0 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_0

theorem check104_1 :
    Thirteen.Loss.Test (select ledger ![82,90,93]) witness104 := by
  decide +kernel

def rows104_1 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_1

def face104 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows104_0 rows104_1) 11146371617016882063221349635 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![-6727,-4390,-5060,-5195,-3274,1532,-1496]), (1,![4317,4035,1358,858,3263,361,-708]), (1,![6004,4976,2021,6939,-5128,3028,9097]), (1,![206,6298,-8274,4910,7234,-9399,3805])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,9,10,11,12,13,14,15,16,17,19,20,24]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

def face105 : Ticket ledger :=
  PaidTree.finishCover rows105_0 18611890 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![-6480,-2767,-7078,-220,-3363,-2272,3072]), (1,![-737,-3673,3334,-885,-8075,7593,1982]), (1,![4522,1007,5777,4010,-4771,4241,3906]), (1,![6082,8821,-2321,9114,839,-4378,8447])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,9,10,11,12,13,14,15,16,17,19,20,24,34,50]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

def face106 : Ticket ledger :=
  PaidTree.finishCover rows106_0 1125917105323690 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![6305,4701,7438,1596,3505,-772,-1414]), (1,![-6640,-5313,-4697,-4843,3015,-1558,-5050]), (1,![-2043,-6952,4545,-8575,-2004,6799,-6810]), (1,![3459,1146,1392,665,-8636,7122,5108])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,7,9,10,11,12,13,14,15,16,17,19,20,24]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

def face107 : Ticket ledger :=
  PaidTree.finishCover rows107_0 18611896 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![-5935,-7906,-1522,-4347,-2123,1530,-3191]), (1,![-970,2757,-3778,7478,2719,-7166,5800]), (1,![-3208,-4309,4342,735,6486,-5670,-3998]), (1,![-7316,-3362,-8033,-4962,6783,-3761,-6338])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,7,8,9,10,11,12,13,14,15,16,17,19,24]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

def face108 : Ticket ledger :=
  PaidTree.finishCover rows108_0 17563576 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![-1015,-4325,3306,-3498,-5045,5069,-345]), (1,![1460,-894,4637,7666,-6018,-481,9953]), (1,![9770,8875,8078,1644,1688,2534,155]), (1,![1167,1309,-1518,-5125,-5955,8224,878])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,8,9,10,11,12,13,14,15,16,17,19]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 786362 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![1509,-1148,3584,3424,-7373,2858,6340]), (1,![5325,8839,-3766,1608,-3885,3625,5613]), (1,![4665,2534,5649,5007,5463,-4355,-686]), (1,![-6898,-3756,-6406,7785,827,-7727,5274])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,7,8,9,11,12,13,14,15,16,17,19,20,24]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

def face110 : Ticket ledger :=
  PaidTree.finishCover rows110_0 18611128 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![3071,2852,-1913,325,-9008,6829,4522]), (1,![-2729,-6323,2810,-8784,-1388,5872,-8586]), (1,![-1454,3145,-6799,-3515,3973,-379,-1561]), (1,![8999,6479,6497,3219,-1062,4327,1837])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![3,5,7,8,9,10,11,12,13,14,15,16,17,19,24,50]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

def face112 : Ticket ledger :=
  PaidTree.finishCover rows112_0 1125899924406184 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![4953,4505,2105,-2031,8040,1085,-4299]), (1,![166,-2924,3760,1190,5601,-6173,-3882]), (1,![-4163,-8237,3137,-8716,-1223,5387,-8125]), (1,![7621,1813,8460,4298,-1573,5627,645])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,9,10,11,12,13,14,17,19,22,24,34,50]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 1125917108371114 (by decide +kernel)

def witness119 : List (Row 7) := [(1,![5147,1165,6745,1703,-5815,5933,4865]), (1,![4057,909,5340,-564,-4478,5981,1198]), (1,![4100,7843,-4868,-2311,4520,3472,-1579]), (1,![-6342,-6023,-1507,-9561,-5068,4117,-8508])]

theorem check119_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,9,10,11,12,13,14,15,16,17,51,54,55,75]) witness119 := by
  decide +kernel

def rows119_0 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_0

def face119 : Ticket ledger :=
  PaidTree.finishCover rows119_0 37778988157952504102834 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![3606,-2,4513,9144,-1412,-4195,7381]), (1,![4019,7872,-2646,-3197,7118,1191,-5254]), (1,![7578,1062,8415,1344,-4627,8895,2133]), (1,![3661,6073,-1343,-2082,5089,1359,-3652])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,8,9,10,11,12,13,14,15,16,17,51,55,75]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 37778970143553994620842 (by decide +kernel)

def witness249 : List (Row 7) := [(1,![1609,4388,-2660,-2613,8607,-1508,-3213]), (1,![5936,4287,2550,-1717,3857,3979,-2244]), (1,![7811,4421,4616,2709,-2347,6417,2542]), (1,![1068,-6543,8068,-9103,-2348,6380,-8840])]

theorem check249_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,11,12,13,14,15,16,17,20,24,32,33,34,40]) witness249 := by
  decide +kernel

def rows249_0 : PaidTree.Certified ledger witness249 :=
  PaidTree.certify check249_0

theorem check249_1 :
    Thirteen.Loss.Test (select ledger ![41,42,51,53,54,55,75,77]) witness249 := by
  decide +kernel

def rows249_1 : PaidTree.Certified ledger witness249 :=
  PaidTree.certify check249_1

def face249 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows249_0 rows249_1) 188894724624707069672363 (by decide +kernel)

def witness384 : List (Row 7) := [(1,![-3494,-3835,1515,-3167,4960,-3915,-8253]), (1,![-4134,-6041,3861,6397,-2898,-8719,4462]), (1,![-8184,-3508,-6862,-6999,-1671,487,-3453]), (1,![-1925,-6040,5974,176,-8011,2896,-197])]

theorem check384_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,8,10,11,12,13,14,15,16,17,18,19,20,22,23,27,32]) witness384 := by
  decide +kernel

def rows384_0 : PaidTree.Certified ledger witness384 :=
  PaidTree.certify check384_0

theorem check384_1 :
    Thirteen.Loss.Test (select ledger ![33,34,40,41,42,43,44,45,51,52,53,54,55,56,61,62,66,67,70,76]) witness384 := by
  decide +kernel

def rows384_1 : PaidTree.Certified ledger witness384 :=
  PaidTree.certify check384_1

theorem check384_2 :
    Thirteen.Loss.Test (select ledger ![77,81,82,83,86,87,88,89,90,91,93,94,95]) witness384 := by
  decide +kernel

def rows384_2 : PaidTree.Certified ledger witness384 :=
  PaidTree.certify check384_2

def face384 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows384_0 (PaidTree.union rows384_1 rows384_2)) 74216184148745274095457795498 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![2291,389,2683,-5859,4493,5690,-7013]), (1,![-2498,-2466,876,-657,6719,-7187,-3613]), (1,![-8370,-2889,-8064,-6972,-246,-2434,-1528]), (1,![4293,9241,-5194,4076,5882,-3167,5950])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,9,10,11,12,13,14,16,22,32,40,42,52,55]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

def face144 : Ticket ledger :=
  PaidTree.finishCover rows144_0 40537898503732867 (by decide +kernel)

def witness285 : List (Row 7) := [(1,![-9275,-4588,-4467,-8702,2807,-216,-7409]), (1,![-3142,-4650,2694,3614,-6580,-3929,2999]), (1,![-1978,-6850,7010,1463,1971,-5475,-4883]), (1,![404,-3222,4861,-3009,-6703,7383,-3500])]

theorem check285_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,7,8,10,11,12,13,14,15,17,18,19,22,24,25,27,32,33]) witness285 := by
  decide +kernel

def rows285_0 : PaidTree.Certified ledger witness285 :=
  PaidTree.certify check285_0

theorem check285_1 :
    Thirteen.Loss.Test (select ledger ![34,40,41,42,43,44,45,50,51,53,54,55,56,61,62,66,67,70,76,77]) witness285 := by
  decide +kernel

def rows285_1 : PaidTree.Certified ledger witness285 :=
  PaidTree.certify check285_1

theorem check285_2 :
    Thirteen.Loss.Test (select ledger ![81,82,83,86,87,88,89,90,91,93,94,95]) witness285 := by
  decide +kernel

def rows285_2 : PaidTree.Certified ledger witness285 :=
  PaidTree.certify check285_2

def face285 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows285_0 (PaidTree.union rows285_1 rows285_2)) 74216184148741896395778096553 (by decide +kernel)

def witness154 : List (Row 7) := [(1,![2592,4361,-3220,-1276,9945,-6129,-4170]), (1,![464,-5129,9159,5413,40,-6180,-2389]), (1,![2153,252,2329,4340,123,-2458,1946]), (1,![-9403,-7389,549,-7087,1033,-4264,-8550])]

theorem check154_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,10,11,12,13,14,15,16,17,18,20,22,24,42,51]) witness154 := by
  decide +kernel

def rows154_0 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_0

theorem check154_1 :
    Thirteen.Loss.Test (select ledger ![55,56,61,70,72,88,89,90,91,94,95]) witness154 := by
  decide +kernel

def rows154_1 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_1

def face154 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows154_0 rows154_1) 64063402938392718411239521679 (by decide +kernel)

def witness159 : List (Row 7) := [(1,![9698,6011,3178,7677,-706,2866,6262]), (1,![351,-834,1447,-5956,2046,5606,-6183]), (1,![2135,7317,-7112,-1440,8718,-4321,225]), (1,![1120,-3100,6100,1871,4392,-6455,-4741])]

theorem check159_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,10,11,12,13,14,15,17,18,22,40,42,45,51,55,56]) witness159 := by
  decide +kernel

def rows159_0 : PaidTree.Certified ledger witness159 :=
  PaidTree.certify check159_0

def face159 : Ticket ledger :=
  PaidTree.finishCover rows159_0 110378872805457035 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![9643,6213,2214,8341,-3352,1746,9738]), (1,![846,1229,-2209,-4774,-6377,9650,-781]), (1,![2263,3529,-2171,320,4854,-910,358]), (1,![-1072,-6886,9246,2741,-4952,-1729,-2103])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![0,7,8,10,11,12,13,14,16,17,18,22,32,40,42,51,55]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

def face162 : Ticket ledger :=
  PaidTree.finishCover rows162_0 38286098690440577 (by decide +kernel)

def witness163 : List (Row 7) := [(1,![4395,2601,1371,-1660,-2990,9290,272]), (1,![-1106,6147,-9802,-3203,4552,-540,1951]), (1,![-8913,-7434,-1047,-8496,-3818,2991,-6542]), (1,![14,-399,961,-3844,7466,-2105,-7301])]

theorem check163_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,10,11,12,13,14,16,17,18,22,32,33,40,42,51,55]) witness163 := by
  decide +kernel

def rows163_0 : PaidTree.Certified ledger witness163 :=
  PaidTree.certify check163_0

def face163 : Ticket ledger :=
  PaidTree.finishCover rows163_0 38286107280374915 (by decide +kernel)

def witness164 : List (Row 7) := [(1,![-6414,-6990,1988,559,-3153,-5984,-1015]), (1,![5537,6150,-1668,8259,-1555,-2104,9944]), (1,![3172,2484,2209,3716,7350,-6531,227]), (1,![4256,-2668,9400,4200,-5797,4134,-101])]

theorem check164_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,10,11,12,13,14,16,22,32,33,40,42,51,52,55]) witness164 := by
  decide +kernel

def rows164_0 : PaidTree.Certified ledger witness164 :=
  PaidTree.certify check164_0

def face164 : Ticket ledger :=
  PaidTree.finishCover rows164_0 42789706907352195 (by decide +kernel)

def witness357 : List (Row 7) := [(1,![-2743,-2898,1808,4795,1497,-8988,2706]), (1,![4436,1844,1897,4556,-8252,4100,6313]), (1,![7833,3716,5091,7450,1603,-1542,4363]), (1,![-3379,-8624,8197,-848,-5203,69,-5812])]

theorem check357_0 :
    Thirteen.Loss.Test (select ledger ![0,7,8,10,11,12,13,14,16,18,22,32,33,40,42,51,52,55]) witness357 := by
  decide +kernel

def rows357_0 : PaidTree.Certified ledger witness357 :=
  PaidTree.certify check357_0

def face357 : Ticket ledger :=
  PaidTree.finishCover rows357_0 42789706907614593 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
