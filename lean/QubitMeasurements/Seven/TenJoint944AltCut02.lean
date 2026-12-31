import QubitMeasurements.Seven.TenJoint944AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint944Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness268 : List (Row 7) := [(1,![-6815,-5333,2383,-5174,-5192,-8457,6571]), (1,![7191,-919,4158,4765,-5645,3996,-2510]), (1,![-1182,4070,1576,-6996,5702,1472,4136]), (1,![-647,7358,-8633,1254,-2940,-3215,5778])]

theorem check268_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,150,153,154,158,160,161,163,164,167,172,175,177,187,196,198,199]) witness268 := by
  decide +kernel

def rows268_0 : PaidTree.Certified ledger witness268 :=
  PaidTree.certify check268_0

def face268 : Ticket ledger :=
  PaidTree.finishCover rows268_0 1305833566055334547886878778786222940738033855076529671766016 (by decide +kernel)

def witness271 : List (Row 7) := [(1,![-6358,-6408,6303,-7227,1103,-4755,3569]), (1,![1933,5521,2608,-4631,6583,5406,1090]), (1,![7411,-4162,7310,4813,-2662,6115,-5882]), (1,![-949,-3333,-131,1771,6953,3280,-7173])]

theorem check271_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,150,153,154,160,161,162,163,164,167,184,198]) witness271 := by
  decide +kernel

def rows271_0 : PaidTree.Certified ledger witness271 :=
  PaidTree.certify check271_0

def face271 : Ticket ledger :=
  PaidTree.finishCover rows271_0 401759031225817202679867381466525893271710244677046348283904 (by decide +kernel)

def witness275 : List (Row 7) := [(1,![-548,1598,-6644,3469,-5853,-4447,2618]), (1,![3633,-2522,-525,7208,3328,5636,-9235]), (1,![8410,-549,5243,5998,-6298,4664,-2579]), (1,![-3968,-9527,5298,110,-3872,-5166,-1087])]

theorem check275_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,153,158,160,161,162,163,172,173,187]) witness275 := by
  decide +kernel

def rows275_0 : PaidTree.Certified ledger witness275 :=
  PaidTree.certify check275_0

def face275 : Ticket ledger :=
  PaidTree.finishCover rows275_0 196177410463609291554756325397616122964215052272981245952 (by decide +kernel)

def witness276 : List (Row 7) := [(1,![-9630,-2223,-1205,-8317,2792,-7235,5246]), (1,![1625,4417,-4532,775,6265,4195,-2278]), (1,![-1726,-263,-4403,1998,-7118,-5353,3524]), (1,![-1270,8687,-7655,-5120,1506,-1176,7405])]

theorem check276_0 :
    Thirteen.Loss.Test (select ledger ![142,146,147,148,149,158,160,161,162,163,172,173,175,176,187,188]) witness276 := by
  decide +kernel

def rows276_0 : PaidTree.Certified ledger witness276 :=
  PaidTree.certify check276_0

def face276 : Ticket ledger :=
  PaidTree.finishCover rows276_0 588639940370820610019616212989209711630548725344002637824 (by decide +kernel)

def witness281 : List (Row 7) := [(1,![2299,587,2098,-90,9036,6231,-5409]), (1,![2164,-2431,6202,-1350,317,2599,-1638]), (1,![-8575,-6276,3337,-7571,1293,-6890,3049]), (1,![-4058,7371,-6781,-6390,4070,-2631,7665])]

theorem check281_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,150,158,160,161,172,173,175,176,188]) witness281 := by
  decide +kernel

def rows281_0 : PaidTree.Certified ledger witness281 :=
  PaidTree.certify check281_0

def face281 : Ticket ledger :=
  PaidTree.finishCover rows281_0 392480493603388860685319102295025045571835214879317295104 (by decide +kernel)

def witness282 : List (Row 7) := [(1,![-7983,3281,-5086,-8345,5348,-5630,7454]), (1,![32,-982,-1430,2918,-1135,-475,-1933]), (1,![-5564,-4638,708,-2840,-7949,-8249,5404]), (1,![-2301,-8170,8460,-3710,2628,-120,-3386])]

theorem check282_0 :
    Thirteen.Loss.Test (select ledger ![142,146,147,148,149,150,158,160,161,172,175,176,187]) witness282 := by
  decide +kernel

def rows282_0 : PaidTree.Certified ledger witness282 :=
  PaidTree.certify check282_0

def face282 : Ticket ledger :=
  PaidTree.finishCover rows282_0 196309091751147647245044390889421242207707747930800652288 (by decide +kernel)

def witness283 : List (Row 7) := [(1,![4357,5962,6228,-4549,-2862,2018,6631]), (1,![2625,5053,-2262,937,7348,7975,-4952]), (1,![8502,63,526,8854,-5921,4271,-3736]), (1,![1352,-6236,7470,151,1653,3751,-4187])]

theorem check283_0 :
    Thirteen.Loss.Test (select ledger ![143,146,147,148,149,153,154,156,161,179,184,185,192]) witness283 := by
  decide +kernel

def rows283_0 : PaidTree.Certified ledger witness283 :=
  PaidTree.certify check283_0

def face283 : Ticket ledger :=
  PaidTree.finishCover rows283_0 6351427772168626640170610662665018153207481129074597822464 (by decide +kernel)

def witness284 : List (Row 7) := [(1,![6642,-2077,5873,3228,-5151,3095,-1289]), (1,![-6135,-5909,-1441,137,-5961,-9029,3184]), (1,![3903,4838,-7929,6176,-6145,-1292,1353]), (1,![-1727,6110,741,-7169,-394,-2684,9293])]

theorem check284_0 :
    Thirteen.Loss.Test (select ledger ![143,146,147,148,149,150,153,154,156,161,163,165,179,185,192]) witness284 := by
  decide +kernel

def rows284_0 : PaidTree.Certified ledger witness284 :=
  PaidTree.certify check284_0

def face284 : Ticket ledger :=
  PaidTree.finishCover rows284_0 6326907901976265159365699798259064800890351584493344653312 (by decide +kernel)

def witness285 : List (Row 7) := [(1,![253,-8005,-2532,8208,-6911,-3305,-5234]), (1,![-7613,-1873,-2665,-2607,2211,-4503,1200]), (1,![-6220,-1502,-27,-3639,-3390,-7446,6945]), (1,![1809,5490,-9299,3545,-5987,-3652,4786])]

theorem check285_0 :
    Thirteen.Loss.Test (select ledger ![143,145,146,147,148,149,150,154,161,163,165,179,192]) witness285 := by
  decide +kernel

def rows285_0 : PaidTree.Certified ledger witness285 :=
  PaidTree.certify check285_0

def face285 : Ticket ledger :=
  PaidTree.finishCover rows285_0 6277868044565839483513800643200341388650733579486923587584 (by decide +kernel)

def witness330 : List (Row 7) := [(1,![654,-678,2674,-2374,-4763,-4067,5984]), (1,![-202,3615,-8741,8895,-4759,-6244,-1236]), (1,![4769,5870,-2123,3900,-6859,-3014,5646]), (1,![8762,7211,3453,-122,-2756,5948,5547])]

theorem check330_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,54,56,57,58,59,60,61,62,144,146,147,148,149,150,161,200,201]) witness330 := by
  decide +kernel

def rows330_0 : PaidTree.Certified ledger witness330 :=
  PaidTree.certify check330_0

theorem check330_1 :
    Thirteen.Loss.Test (select ledger ![202,212,214,216,220,221]) witness330 := by
  decide +kernel

def rows330_1 : PaidTree.Certified ledger witness330 :=
  PaidTree.certify check330_1

def face330 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows330_0 rows330_1) 5193223631472036084898802401697266746163793677586350941619496163840 (by decide +kernel)

def witness312 : List (Row 7) := [(1,![4448,7285,-7023,8592,-6893,-2111,4067]), (1,![5977,-1409,6769,-4232,-465,6282,3714]), (1,![6342,6099,20,264,2154,6289,2790]), (1,![2061,2778,-2200,2858,-6900,-4063,7865])]

theorem check312_0 :
    Thirteen.Loss.Test (select ledger ![9,11,37,41,42,44,45,46,48,49,52,56,57,58,59,60,61,62,63,110]) witness312 := by
  decide +kernel

def rows312_0 : PaidTree.Certified ledger witness312 :=
  PaidTree.certify check312_0

theorem check312_1 :
    Thirteen.Loss.Test (select ledger ![115,116,117,118,119,121,141,146,147,148,149,150,151,153,161,200,201,202,203,204]) witness312 := by
  decide +kernel

def rows312_1 : PaidTree.Certified ledger witness312 :=
  PaidTree.certify check312_1

theorem check312_2 :
    Thirteen.Loss.Test (select ledger ![205,206,207,210,211,212,213,214,215,216,217,218,220]) witness312 := by
  decide +kernel

def rows312_2 : PaidTree.Certified ledger witness312 :=
  PaidTree.certify check312_2

def face312 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows312_0 (PaidTree.union rows312_1 rows312_2)) 2526259264689337320168184727149660514114239464391583645179068811776 (by decide +kernel)

def witness292 : List (Row 7) := [(1,![-6240,3106,-7248,-904,7876,-3087,-4427]), (1,![-3136,-7108,6762,-9360,3812,3710,-8493]), (1,![6561,4792,331,3259,1197,6811,535]), (1,![2856,4104,-1265,965,4689,5504,-2823])]

theorem check292_0 :
    Thirteen.Loss.Test (select ledger ![9,110,111,115,116,117,118,121,202,203,205,206,207,208]) witness292 := by
  decide +kernel

def rows292_0 : PaidTree.Certified ledger witness292 :=
  PaidTree.certify check292_0

def face292 : Ticket ledger :=
  PaidTree.finishCover rows292_0 790613517775423215566645352717277837678836054893805627282293248 (by decide +kernel)

def witness293 : List (Row 7) := [(1,![4944,1421,3710,-790,-1013,4576,2808]), (1,![4824,9712,-6014,6785,1601,1977,3420]), (1,![5968,-1815,4599,5264,-9466,-2036,8868]), (1,![4080,581,5375,-5060,2604,8426,-1323])]

theorem check293_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,111,115,116,117,118,121,202,203,205,206,207,208]) witness293 := by
  decide +kernel

def rows293_0 : PaidTree.Certified ledger witness293 :=
  PaidTree.certify check293_0

def face293 : Ticket ledger :=
  PaidTree.finishCover rows293_0 790613517775423215566645352715979763464202347986673003199994368 (by decide +kernel)

def witness295 : List (Row 7) := [(1,![3086,-3640,7557,-7646,-615,5050,468]), (1,![7853,8725,-1585,343,923,3037,6662]), (1,![-5361,837,-6199,5648,3339,-2465,-5008]), (1,![-226,3147,-1390,-3082,9359,7693,-5505])]

theorem check295_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,53,54,58,59,60,61,62,63,200,201,202,209]) witness295 := by
  decide +kernel

def rows295_0 : PaidTree.Certified ledger witness295 :=
  PaidTree.certify check295_0

def face295 : Ticket ledger :=
  PaidTree.finishCover rows295_0 834000844970415953006278325925063390709023371958804776843483648 (by decide +kernel)

def witness297 : List (Row 7) := [(1,![4714,3799,-1846,5174,-6555,-2449,7525]), (1,![4998,8097,-4723,4185,7295,5915,-86]), (1,![-7242,1390,-7944,7387,1563,-6982,-2658]), (1,![-574,-4249,3342,-1059,1163,3201,-6023])]

theorem check297_0 :
    Thirteen.Loss.Test (select ledger ![9,52,53,58,59,60,61,62,63,200,201,202,209]) witness297 := by
  decide +kernel

def rows297_0 : PaidTree.Certified ledger witness297 :=
  PaidTree.certify check297_0

def face297 : Ticket ledger :=
  PaidTree.finishCover rows297_0 834000844970415953006278325925063390709023371945293977961366016 (by decide +kernel)

def witness299 : List (Row 7) := [(1,![2790,128,6364,-8518,6911,9134,-867]), (1,![-7810,-6413,-29,-992,3913,269,-8319]), (1,![-2987,-7546,3943,-1330,-5107,-3718,-198]), (1,![-4720,1379,-6628,4967,3290,-1626,-5476])]

theorem check299_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,54,56,58,59,60,61,62,63,200,201,202]) witness299 := by
  decide +kernel

def rows299_0 : PaidTree.Certified ledger witness299 :=
  PaidTree.certify check299_0

def face299 : Ticket ledger :=
  PaidTree.finishCover rows299_0 11248566309812931928793734646388138217655439205065239952366080 (by decide +kernel)

def witness301 : List (Row 7) := [(1,![1919,-3295,9030,-7913,-465,5251,4910]), (1,![-6287,-2220,66,-5228,2316,-7727,1494]), (1,![6539,-467,3472,2890,-9045,-776,5918]), (1,![3743,9164,-2525,-1297,3549,3478,6214])]

theorem check301_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,111,113,116,117,118,119,121,202,203,205,206,208]) witness301 := by
  decide +kernel

def rows301_0 : PaidTree.Certified ledger witness301 :=
  PaidTree.certify check301_0

def face301 : Ticket ledger :=
  PaidTree.finishCover rows301_0 584925448110272460297274205529771167082609335463196072446269952 (by decide +kernel)

def witness302 : List (Row 7) := [(1,![3740,-2365,7254,-3864,-1417,6497,2905]), (1,![3222,2907,-5957,9080,-5723,-3514,-944]), (1,![7225,9193,-340,-437,1224,6470,7543]), (1,![-4837,1190,-3429,-1554,7982,1885,-5809])]

theorem check302_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,113,116,117,118,119,121,202,203,204,205,206]) witness302 := by
  decide +kernel

def rows302_0 : PaidTree.Certified ledger witness302 :=
  PaidTree.certify check302_0

def face302 : Ticket ledger :=
  PaidTree.finishCover rows302_0 199260317488114794167203303365295994048013203141060543809329664 (by decide +kernel)

def witness305 : List (Row 7) := [(1,![-2974,-3877,4525,-7667,867,-2256,2444]), (1,![-1751,19,739,-3949,6872,4012,-2760]), (1,![-8192,997,-6567,1272,7171,-8806,-5488]), (1,![4578,9163,-5986,4897,763,1117,7501])]

theorem check305_0 :
    Thirteen.Loss.Test (select ledger ![9,110,111,116,117,118,119,121,202,203,205,206,208]) witness305 := by
  decide +kernel

def rows305_0 : PaidTree.Certified ledger witness305 :=
  PaidTree.certify check305_0

def face305 : Ticket ledger :=
  PaidTree.finishCover rows305_0 584925448110272460297274205520684647580173387113267703870128640 (by decide +kernel)

def witness307 : List (Row 7) := [(1,![5057,5301,-1065,596,-888,1275,5255]), (1,![-2902,1473,-3142,50,1991,-3637,-216]), (1,![-5928,-975,-1256,-2900,9488,6759,-7721]), (1,![-5554,-8292,9349,-9551,-2284,-6280,3564])]

theorem check307_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,38,39,42,44,45,46,48,49,202,210,211]) witness307 := by
  decide +kernel

def rows307_0 : PaidTree.Certified ledger witness307 :=
  PaidTree.certify check307_0

def face307 : Ticket ledger :=
  PaidTree.finishCover rows307_0 4942941424140654087567075396041416165358296408876843554299714048 (by decide +kernel)

def witness308 : List (Row 7) := [(1,![7850,4115,-1291,5191,-8722,-4509,7479]), (1,![-4487,-4244,-4349,5505,-3398,-8365,-5228]), (1,![-4268,-6338,5006,-4427,-260,-2361,-753]), (1,![-76,-4986,7371,-4809,-3504,-2024,4019])]

theorem check308_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,39,41,42,44,45,46,48,49,202,210,211]) witness308 := by
  decide +kernel

def rows308_0 : PaidTree.Certified ledger witness308 :=
  PaidTree.certify check308_0

def face308 : Ticket ledger :=
  PaidTree.finishCover rows308_0 4942941424140654087567075396041416165358296408876845478445062656 (by decide +kernel)

def witness310 : List (Row 7) := [(1,![1123,-5127,6510,-1157,-6970,-1299,320]), (1,![-4822,-4645,3544,-3724,6122,5674,-8560]), (1,![2154,1365,170,-181,-3614,-3073,5157]), (1,![8416,7089,-6709,9205,927,7527,47])]

theorem check310_0 :
    Thirteen.Loss.Test (select ledger ![9,37,38,42,44,45,46,48,49,50,202,210,211]) witness310 := by
  decide +kernel

def rows310_0 : PaidTree.Certified ledger witness310 :=
  PaidTree.certify check310_0

def face310 : Ticket ledger :=
  PaidTree.finishCover rows310_0 4942941424140654087567075396041416165358296408877969041889690112 (by decide +kernel)

def witness311 : List (Row 7) := [(1,![342,-246,-3019,4970,-2534,-2246,-2330]), (1,![-1130,-7124,8722,-5625,-7474,-7792,6157]), (1,![-134,1795,-1503,14,-1889,-5846,4124]), (1,![-9928,-6778,3540,-6606,5842,-214,-6296])]

theorem check311_0 :
    Thirteen.Loss.Test (select ledger ![9,11,38,42,44,45,46,48,49,50,202,210,211]) witness311 := by
  decide +kernel

def rows311_0 : PaidTree.Certified ledger witness311 :=
  PaidTree.certify check311_0

def face311 : Ticket ledger :=
  PaidTree.finishCover rows311_0 4942941424140654087567075396041416165358296408877968904450738688 (by decide +kernel)

def witness316 : List (Row 7) := [(1,![-7390,-3713,771,-5843,7979,-730,-5317]), (1,![-5425,5472,-8544,2480,656,-7959,4268]), (1,![-1127,-6350,2885,1165,-5184,-2186,-2162]), (1,![3830,3991,-4251,7637,3003,5596,-6987])]

theorem check316_0 :
    Thirteen.Loss.Test (select ledger ![9,141,142,146,147,148,150,151,153,161,202,212,214,215,216,217,218,220]) witness316 := by
  decide +kernel

def rows316_0 : PaidTree.Certified ledger witness316 :=
  PaidTree.certify check316_0

def face316 : Ticket ledger :=
  PaidTree.finishCover rows316_0 2507755373109695047144610984992351235774751435140047725984428851712 (by decide +kernel)

def witness351 : List (Row 7) := [(1,![2952,-2943,6827,-3174,1993,4456,-2289]), (1,![-2122,1625,-2429,-879,-5855,-5253,7681]), (1,![6098,-4120,4489,5636,-7705,3402,-4800]), (1,![-7041,-8468,5227,-7574,-1538,-6400,3564])]

theorem check351_0 :
    Thirteen.Loss.Test (select ledger ![141,142,146,147,148,149,150,161,190,212,215,216,217,218,220,221]) witness351 := by
  decide +kernel

def rows351_0 : PaidTree.Certified ledger witness351 :=
  PaidTree.certify check351_0

def face351 : Ticket ledger :=
  PaidTree.finishCover rows351_0 5851414207403484122675517533978758834181123512611325534457833717760 (by decide +kernel)

def witness318 : List (Row 7) := [(1,![3719,-7629,8209,-30,-6324,3034,-1095]), (1,![-1021,1067,-5282,8262,-5641,-7547,3101]), (1,![-9159,-6074,394,-4652,3488,-2778,-7135]), (1,![-1100,-1933,2131,-3175,-3999,-5108,6185])]

theorem check318_0 :
    Thirteen.Loss.Test (select ledger ![9,11,141,142,146,147,148,151,202,212,214,215,218,220]) witness318 := by
  decide +kernel

def rows318_0 : PaidTree.Certified ledger witness318 :=
  PaidTree.certify check318_0

def face318 : Ticket ledger :=
  PaidTree.finishCover rows318_0 2191818498104023484115008398045180463481171909780788896682186115584 (by decide +kernel)

def witness322 : List (Row 7) := [(1,![8245,7503,-2872,7644,762,7547,-1405]), (1,![-4528,2076,-2985,-4164,8677,-675,-2186]), (1,![2939,-1927,5414,-3555,-4201,1089,4902]), (1,![1690,-5972,7315,-3401,2542,6433,-8318])]

theorem check322_0 :
    Thirteen.Loss.Test (select ledger ![9,141,142,146,147,148,149,151,202,212,214,218,220]) witness322 := by
  decide +kernel

def rows322_0 : PaidTree.Certified ledger witness322 :=
  PaidTree.certify check322_0

def face322 : Ticket ledger :=
  PaidTree.finishCover rows322_0 2139162352269744890766763008049698227262253505065239088623221998080 (by decide +kernel)

def witness324 : List (Row 7) := [(1,![1668,878,4936,-6545,1898,3124,3735]), (1,![1816,-2225,2801,417,4082,7583,-7933]), (1,![-9404,-5912,-327,-7276,4546,-5577,-2014]), (1,![-2339,7701,-8226,2005,7685,1272,-4363])]

theorem check324_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,142,146,147,148,149,151,153,202,212,214,220]) witness324 := by
  decide +kernel

def rows324_0 : PaidTree.Certified ledger witness324 :=
  PaidTree.certify check324_0

def face324 : Ticket ledger :=
  PaidTree.finishCover rows324_0 1717913185595516143986506091263514360707246719253854523651851819520 (by decide +kernel)

def witness329 : List (Row 7) := [(1,![999,-6063,2542,2655,-4427,-567,-1321]), (1,![-4675,-5297,1819,-5494,6543,2447,-5277]), (1,![5823,5487,-2077,7480,2176,8780,-6071]), (1,![6574,-2249,9268,-2606,-5730,4072,5790])]

theorem check329_0 :
    Thirteen.Loss.Test (select ledger ![9,11,12,142,144,146,147,148,149,153,202,212,214,216,220]) witness329 := by
  decide +kernel

def rows329_0 : PaidTree.Certified ledger witness329 :=
  PaidTree.certify check329_0

def face329 : Ticket ledger :=
  PaidTree.finishCover rows329_0 1823225477264073330681591924306971403887166778433777292994903284224 (by decide +kernel)

def witness339 : List (Row 7) := [(1,![-5505,1857,-2618,-3583,9892,1448,-3906]), (1,![275,5074,186,-3833,-1108,-2691,7828]), (1,![884,8294,-9141,7793,947,-396,-2929]), (1,![-8296,-1412,-3089,-3425,-97,-9512,3857])]

theorem check339_0 :
    Thirteen.Loss.Test (select ledger ![9,142,144,146,147,148,150,153,161,166,202,212,214,216,217,219,220]) witness339 := by
  decide +kernel

def rows339_0 : PaidTree.Certified ledger witness339 :=
  PaidTree.certify check339_0

def face339 : Ticket ledger :=
  PaidTree.finishCover rows339_0 2876348393949645294120593888829621308459845834698672450397752263168 (by decide +kernel)

def witness332 : List (Row 7) := [(1,![8688,678,5804,2406,-5605,6409,981]), (1,![571,-3082,1594,587,-8172,-4471,5101]), (1,![4301,9,-643,6245,1145,6207,-8330]), (1,![-2381,-9488,7958,-7406,693,-617,1900])]

theorem check332_0 :
    Thirteen.Loss.Test (select ledger ![142,144,146,147,148,149,153,161,166,202,212,216,217,220,221]) witness332 := by
  decide +kernel

def rows332_0 : PaidTree.Certified ledger witness332 :=
  PaidTree.certify check332_0

def face332 : Ticket ledger :=
  PaidTree.finishCover rows332_0 5377515321077878478195433422470441096093075207476989095119446605824 (by decide +kernel)

def witness334 : List (Row 7) := [(1,![5406,-5561,7003,1348,-2292,5692,-4855]), (1,![1048,186,1411,-786,-9462,-3309,6809]), (1,![3538,7324,-6965,8283,-692,2697,-4035]), (1,![-7559,-3922,-661,-5380,2173,-7026,3710])]

theorem check334_0 :
    Thirteen.Loss.Test (select ledger ![146,147,148,149,150,153,161,166,180,212,216,217,220,222]) witness334 := by
  decide +kernel

def rows334_0 : PaidTree.Certified ledger witness334 :=
  PaidTree.certify check334_0

def face334 : Ticket ledger :=
  PaidTree.finishCover rows334_0 8747502226721063912109973401119091709276589846987812947892740554752 (by decide +kernel)

def witness337 : List (Row 7) := [(1,![5715,-3176,8716,-4380,-1810,6080,3557]), (1,![-6434,-500,-375,-6749,9060,-133,-4038]), (1,![-88,-4373,2345,-245,1282,2894,-5650]), (1,![5091,8396,-4287,5932,3602,7390,-6247])]

theorem check337_0 :
    Thirteen.Loss.Test (select ledger ![11,142,144,146,147,148,149,161,202,212,214,215,219,220]) witness337 := by
  decide +kernel

def rows337_0 : PaidTree.Certified ledger witness337 :=
  PaidTree.certify check337_0

def face337 : Ticket ledger :=
  PaidTree.finishCover rows337_0 2613067664778252233827562425054657803637783371614865705623038724096 (by decide +kernel)

def witness338 : List (Row 7) := [(1,![4554,6230,-5276,8992,-3881,-983,210]), (1,![2028,-7249,4588,993,-8479,-4233,4501]), (1,![7778,-1083,5733,1534,-1597,8956,-1168]), (1,![3824,2729,4269,-3973,-3237,-943,8850])]

theorem check338_0 :
    Thirteen.Loss.Test (select ledger ![9,11,142,144,146,147,148,161,202,212,214,219,220]) witness338 := by
  decide +kernel

def rows338_0 : PaidTree.Certified ledger witness338 :=
  PaidTree.certify check338_0

def face338 : Ticket ledger :=
  PaidTree.finishCover rows338_0 2560411518943973640477889787366469607537806680929866402427691862528 (by decide +kernel)

def witness340 : List (Row 7) := [(1,![-4149,4021,-876,-6146,2312,-4472,7143]), (1,![4197,1395,2586,-267,5243,8653,-4664]), (1,![-1151,-8954,9067,-7323,-1855,-592,3218]), (1,![-7989,-1305,-3213,-2917,7981,-2181,-4104])]

theorem check340_0 :
    Thirteen.Loss.Test (select ledger ![142,144,146,147,148,150,161,202,212,214,216,217,219,220,221]) witness340 := by
  decide +kernel

def rows340_0 : PaidTree.Certified ledger witness340 :=
  PaidTree.certify check340_0

def face340 : Ticket ledger :=
  PaidTree.finishCover rows340_0 6246341727343475174906448003987640698580193305918534791464958820352 (by decide +kernel)

def witness345 : List (Row 7) := [(1,![-8179,895,-3282,-6905,851,-8628,8893]), (1,![635,4250,-3556,2057,8111,3875,-4516]), (1,![5434,2074,2002,2553,-5609,3238,703]), (1,![1776,8764,-8518,6446,-1416,214,-28])]

theorem check345_0 :
    Thirteen.Loss.Test (select ledger ![142,146,147,148,149,150,161,180,212,216,217,220,222]) witness345 := by
  decide +kernel

def rows345_0 : PaidTree.Certified ledger witness345 :=
  PaidTree.certify check345_0

def face345 : Ticket ledger :=
  PaidTree.finishCover rows345_0 8747502226721063818562456205585956897848079649319671890912372326400 (by decide +kernel)

def witness347 : List (Row 7) := [(1,![-1160,-6765,6300,-6591,-1522,-1599,5810]), (1,![7999,4790,-2266,5998,-7512,2797,2381]), (1,![5039,-5558,7099,-4401,3009,9391,-3034]), (1,![3041,-612,2181,-1097,-5673,-1189,7165])]

theorem check347_0 :
    Thirteen.Loss.Test (select ledger ![11,144,146,147,148,150,202,212,213,214,215,217,219]) witness347 := by
  decide +kernel

def rows347_0 : PaidTree.Certified ledger witness347 :=
  PaidTree.certify check347_0

def face347 : Ticket ledger :=
  PaidTree.finishCover rows347_0 1151859617877021265471654564941978066090488016554837333135423703040 (by decide +kernel)

def witness348 : List (Row 7) := [(1,![-101,-3025,3675,-3336,-7180,-5302,9240]), (1,![3085,-5667,2599,3201,-5420,1265,-3083]), (1,![2655,-6509,8903,-5973,1908,5756,-801]), (1,![-9132,-4044,672,-6552,3927,-6094,2109])]

theorem check348_0 :
    Thirteen.Loss.Test (select ledger ![142,144,146,147,148,150,202,212,214,215,217,219,220,221]) witness348 := by
  decide +kernel

def rows348_0 : PaidTree.Certified ledger witness348 :=
  PaidTree.certify check348_0

def face348 : Ticket ledger :=
  PaidTree.finishCover rows348_0 6193685581509196578634485715483999646013376092785694196525938245632 (by decide +kernel)

def witness349 : List (Row 7) := [(1,![8234,-2554,4494,5042,-7365,4752,-1654]), (1,![-3448,-9111,6867,-6936,1192,-1483,1732]), (1,![-4082,-3183,-758,-1537,-6521,-8614,7632]), (1,![1904,-564,5662,-4908,-1341,995,5999])]

theorem check349_0 :
    Thirteen.Loss.Test (select ledger ![142,144,146,147,148,149,166,212,215,216,217,220,221]) witness349 := by
  decide +kernel

def rows349_0 : PaidTree.Certified ledger witness349 :=
  PaidTree.certify check349_0

def face349 : Ticket ledger :=
  PaidTree.finishCover rows349_0 5430165039159980032648869012260453432146276713177126519172333830144 (by decide +kernel)

def witness350 : List (Row 7) := [(1,![-4528,5956,-9053,6439,5247,-919,-5446]), (1,![3758,5106,3843,-6932,4371,3603,6322]), (1,![7275,6056,-1795,2853,5757,7727,-3750]), (1,![3525,1328,-182,1526,4496,5142,-4035])]

theorem check350_0 :
    Thirteen.Loss.Test (select ledger ![142,147,148,149,150,166,180,190,212,215,216,217,220,221]) witness350 := by
  decide +kernel

def rows350_0 : PaidTree.Certified ledger witness350 :=
  PaidTree.certify check350_0

def face350 : Ticket ledger :=
  PaidTree.finishCover rows350_0 5430165040730787962037720836044472441740694233764420372739378905088 (by decide +kernel)

def witness354 : List (Row 7) := [(1,![2077,-756,-1474,2304,-1922,-258,-503]), (1,![-1654,-8449,-9866,8920,-8555,-8524,-1192]), (1,![8091,652,376,3850,-2069,4158,-2606]), (1,![-5241,-5254,-582,525,4337,3157,-9566])]

theorem check354_0 :
    Thirteen.Loss.Test (select ledger ![54,55,56,57,58,59,60,122,201,223]) witness354 := by
  decide +kernel

def rows354_0 : PaidTree.Certified ledger witness354 :=
  PaidTree.certify check354_0

def face354 : Ticket ledger :=
  PaidTree.finishCover rows354_0 13479976547451408415314058627439316931126916919170176862989301317632 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint944Alt
