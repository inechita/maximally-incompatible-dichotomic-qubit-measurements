import QubitMeasurements.Seven.TenJoint720Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness488 : List (Row 7) := [(1,![-3416,-8086,-6689,1307,313,-1309,-8746]), (1,![-5328,-3935,3646,-3433,317,-2002,-3672]), (1,![-3196,3760,-3840,-6717,5844,8803,-1023]), (1,![-7050,-2230,5215,-6431,8101,4095,2992])]

theorem check488_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,9,10,12,14,16,17,18,19,20,21,25,49,139,145,156,158]) witness488 := by
  decide +kernel

def rows488_0 : PaidTree.Certified ledger witness488 :=
  PaidTree.certify check488_0

def face488 : Ticket ledger :=
  PaidTree.finishCover rows488_0 456764560054591677266907754651580323576779068997 (by decide +kernel)

def witness478 : List (Row 7) := [(1,![7007,2998,-4989,5282,-4402,-1192,1279]), (1,![-1126,-2521,-464,610,6278,3605,4198]), (1,![-6929,-3706,-5386,-5163,5019,5932,-6868]), (1,![1266,-8420,-6772,6712,-4000,-7097,-5792])]

theorem check478_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,9,10,11,12,13,14,16,21,26,28,45,49,50,52,53]) witness478 := by
  decide +kernel

def rows478_0 : PaidTree.Certified ledger witness478 :=
  PaidTree.certify check478_0

theorem check478_1 :
    Thirteen.Loss.Test (select ledger ![64,73,98,141,149,154,155,161,162,169,177,178,180,181,183,187,188]) witness478 := by
  decide +kernel

def rows478_1 : PaidTree.Certified ledger witness478 :=
  PaidTree.certify check478_1

def face478 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows478_0 rows478_1) 605911181596923245470531956244429061511200052386778414791 (by decide +kernel)

def witness479 : List (Row 7) := [(1,![9001,4415,2618,6391,-8375,-6522,4518]), (1,![3623,-2287,-6106,5531,3070,1595,4062]), (1,![-2414,-4249,3683,819,1770,-2844,1113]), (1,![-71,-7563,-6502,5280,-4157,-6842,-7863])]

theorem check479_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,9,10,11,12,14,16,20,21,49,155]) witness479 := by
  decide +kernel

def rows479_0 : PaidTree.Certified ledger witness479 :=
  PaidTree.certify check479_0

def face479 : Ticket ledger :=
  PaidTree.finishCover rows479_0 45671926166590716193865151022384407314204548807 (by decide +kernel)

def witness481 : List (Row 7) := [(1,![3481,5659,9160,-335,-714,-2553,7835]), (1,![679,2383,3915,-806,909,81,3784]), (1,![8849,1779,144,6417,-9696,-9027,-1417]), (1,![3015,-7689,-853,7618,2153,-3459,4719])]

theorem check481_0 :
    Thirteen.Loss.Test (select ledger ![0,1,6,7,9,10,12,13,14,15,16,18,19,48,51,139,155]) witness481 := by
  decide +kernel

def rows481_0 : PaidTree.Certified ledger witness481 :=
  PaidTree.certify check481_0

def face481 : Ticket ledger :=
  PaidTree.finishCover rows481_0 45672623064878170275838324013582397900336264899 (by decide +kernel)

def witness484 : List (Row 7) := [(1,![4559,7877,2716,-1410,-5970,-786,130]), (1,![2580,-5600,-6271,6815,-6243,-7729,-6501]), (1,![8489,2551,2346,7138,-3082,-3504,7511]), (1,![-691,253,6911,-768,-3982,-5229,-1129])]

theorem check484_0 :
    Thirteen.Loss.Test (select ledger ![0,1,6,7,9,10,12,14,17,18,19,20,49,155,156]) witness484 := by
  decide +kernel

def rows484_0 : PaidTree.Certified ledger witness484 :=
  PaidTree.certify check484_0

def face484 : Ticket ledger :=
  PaidTree.finishCover rows484_0 137015778499772148581595453067152096042699085507 (by decide +kernel)

def witness487 : List (Row 7) := [(1,![4639,385,-4264,4283,2906,3163,4327]), (1,![7665,2943,-1873,5587,-9157,-6265,-1040]), (1,![1289,9204,8093,-3922,1770,2918,7448]), (1,![-4248,2542,-3578,-5919,2132,6497,-4970])]

theorem check487_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,10,16,18,19,20,49,139,145,155,156]) witness487 := by
  decide +kernel

def rows487_0 : PaidTree.Certified ledger witness487 :=
  PaidTree.certify check487_0

def face487 : Ticket ledger :=
  PaidTree.finishCover rows487_0 137061076888456663909851697494893413027008021703 (by decide +kernel)

def witness489 : List (Row 7) := [(1,![7981,3176,5149,6319,-4008,-4888,6909]), (1,![138,9186,6993,-6382,726,5164,3766]), (1,![1139,490,-2059,903,5337,5387,5350]), (1,![5913,2295,-4507,4301,-7409,-4517,-3073])]

theorem check489_0 :
    Thirteen.Loss.Test (select ledger ![0,1,6,7,9,10,14,17,18,19,20,49,139,155,156]) witness489 := by
  decide +kernel

def rows489_0 : PaidTree.Certified ledger witness489 :=
  PaidTree.certify check489_0

def face489 : Ticket ledger :=
  PaidTree.finishCover rows489_0 137016475398059602663568626058348116303996143299 (by decide +kernel)

def witness467 : List (Row 7) := [(1,![342,-1524,-6883,1225,3817,4474,172]), (1,![2485,5070,-4825,-1312,-5901,104,-5498]), (1,![8745,6201,4357,5202,-3407,-2453,7815]), (1,![4149,-5789,-3216,8348,-6243,-8598,-2941])]

theorem check467_0 :
    Thirteen.Loss.Test (select ledger ![0,6,7,9,10,14,16,17,18,19,20,48,49,51,139,155,156]) witness467 := by
  decide +kernel

def rows467_0 : PaidTree.Certified ledger witness467 :=
  PaidTree.certify check467_0

def face467 : Ticket ledger :=
  PaidTree.finishCover rows467_0 137016475398059602663568626058350649578786604737 (by decide +kernel)

def witness491 : List (Row 7) := [(1,![-3658,-4569,-3692,-1417,3563,1867,-3110]), (1,![-8827,-4631,397,-7526,5176,3209,-5846]), (1,![-2719,-1707,8757,-1636,4349,-226,4981]), (1,![-1134,7399,3083,-6217,6448,9281,5596])]

theorem check491_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,7,9,10,16,17,18,20,49,139,145,156,158]) witness491 := by
  decide +kernel

def rows491_0 : PaidTree.Certified ledger witness491 :=
  PaidTree.certify check491_0

def face491 : Ticket ledger :=
  PaidTree.finishCover rows491_0 456764560054591677266907754651580323576742872773 (by decide +kernel)

def witness493 : List (Row 7) := [(1,![7292,-365,2619,7631,-1782,-6725,9583]), (1,![-6425,1003,6977,-6132,2735,-658,2451]), (1,![-1140,-6372,-4362,1605,6001,4620,-676]), (1,![2055,7632,5042,-1253,-7302,-5743,1296])]

theorem check493_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,9,10,11,12,13,14,15,16,42,43,45,79,161,168]) witness493 := by
  decide +kernel

def rows493_0 : PaidTree.Certified ledger witness493 :=
  PaidTree.certify check493_0

def face493 : Ticket ledger :=
  PaidTree.finishCover rows493_0 377067422431372952896550687445263928926923695193806 (by decide +kernel)

def witness503 : List (Row 7) := [(1,![7761,4399,-2231,4884,-2529,-88,4276]), (1,![-1199,-1517,-6534,-588,-4143,-1763,-8727]), (1,![6188,929,4095,5988,-8713,-9142,61]), (1,![128,8802,5962,-6318,-716,3645,2353])]

theorem check503_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,7,9,10,11,12,13,14,19,21,48,49,50,51,52,58,79,94]) witness503 := by
  decide +kernel

def rows503_0 : PaidTree.Certified ledger witness503 :=
  PaidTree.certify check503_0

def face503 : Ticket ledger :=
  PaidTree.finishCover rows503_0 19807645091772847813405736673 (by decide +kernel)

def witness504 : List (Row 7) := [(1,![6436,5605,-3208,2354,-991,2886,4167]), (1,![4658,6156,9085,466,-2380,-1584,7454]), (1,![-5277,563,645,-5939,9610,8856,4155]), (1,![3002,-5509,-2596,7677,988,-3274,3128])]

theorem check504_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,7,9,10,11,12,14,19,20,21,49,58,79]) witness504 := by
  decide +kernel

def rows504_0 : PaidTree.Certified ledger witness504 :=
  PaidTree.certify check504_0

def face504 : Ticket ledger :=
  PaidTree.finishCover rows504_0 604463198600640696180449 (by decide +kernel)

def witness513 : List (Row 7) := [(1,![-7986,-4689,-1348,-5220,4490,2126,-7718]), (1,![-4188,-7927,1248,2396,1835,-4156,-3047]), (1,![2548,-2654,1891,5257,-8468,-8786,-5579]), (1,![3490,-2848,-9645,6274,2177,998,1])]

theorem check513_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,7,9,10,12,14,20,50,52,79,98,154,162]) witness513 := by
  decide +kernel

def rows513_0 : PaidTree.Certified ledger witness513 :=
  PaidTree.certify check513_0

def face513 : Ticket ledger :=
  PaidTree.finishCover rows513_0 5868842512406907031228585160896296787994152556197 (by decide +kernel)

def witness514 : List (Row 7) := [(1,![1786,9669,3277,-3586,1501,4329,5139]), (1,![-5235,-270,-4937,-4706,9550,8924,-1773]), (1,![-189,-2343,-6133,815,-930,1083,-5388]), (1,![8327,-961,-5221,8018,2379,644,6434])]

theorem check514_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,10,11,12,14,15,16,18,19,79]) witness514 := by
  decide +kernel

def rows514_0 : PaidTree.Certified ledger witness514 :=
  PaidTree.certify check514_0

def face514 : Ticket ledger :=
  PaidTree.finishCover rows514_0 604462909807314588261583 (by decide +kernel)

def witness521 : List (Row 7) := [(1,![5244,-3489,-3244,8430,-1032,-3993,3865]), (1,![-647,-5878,-7860,4071,1431,-809,-5877]), (1,![-2948,-4635,5052,932,-5123,-8179,-6925]), (1,![-7961,-5636,-1466,-3387,8404,4061,-1597])]

theorem check521_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,9,10,12,14,20,22,25,28,79,161]) witness521 := by
  decide +kernel

def rows521_0 : PaidTree.Certified ledger witness521 :=
  PaidTree.certify check521_0

def face521 : Ticket ledger :=
  PaidTree.finishCover rows521_0 2923003274661805836407370269895475846626759693967 (by decide +kernel)

def witness526 : List (Row 7) := [(1,![-4240,-4503,2201,-838,4575,242,1744]), (1,![4315,5201,-3974,678,3625,6378,7908]), (1,![-1776,-7169,-8852,3282,3466,434,-5803]), (1,![7761,-1119,-996,9383,-7342,-7685,849])]

theorem check526_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,9,10,12,14,20,22,25,64,79,138,160]) witness526 := by
  decide +kernel

def rows526_0 : PaidTree.Certified ledger witness526 :=
  PaidTree.certify check526_0

def face526 : Ticket ledger :=
  PaidTree.finishCover rows526_0 1461501985780046645244672023693237581174916798029 (by decide +kernel)

def witness527 : List (Row 7) := [(1,![5579,6335,1169,926,1007,3567,9363]), (1,![-456,-4273,-9701,2520,5055,4183,-1886]), (1,![3494,5817,-678,-1182,-5446,-235,-2945]), (1,![-7512,2782,2008,-9559,6615,8349,-276])]

theorem check527_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,9,10,12,14,16,20,22,25,64,79,160]) witness527 := by
  decide +kernel

def rows527_0 : PaidTree.Certified ledger witness527 :=
  PaidTree.certify check527_0

def face527 : Ticket ledger :=
  PaidTree.finishCover rows527_0 1461501637330902918203685437197639571044268332619 (by decide +kernel)

def witness529 : List (Row 7) := [(1,![-3494,5920,-37,-7712,3560,8071,-84]), (1,![795,6214,9296,-2987,-2416,-715,6481]), (1,![8515,5034,-687,4616,-8134,-4262,9]), (1,![-3827,-991,3617,-3206,-3911,-4020,-7614])]

theorem check529_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,9,10,16,20,23,67,79,88,89,160]) witness529 := by
  decide +kernel

def rows529_0 : PaidTree.Certified ledger witness529 :=
  PaidTree.certify check529_0

def face529 : Ticket ledger :=
  PaidTree.finishCover rows529_0 1461501637330902918204613892356230814766380156495 (by decide +kernel)

def witness534 : List (Row 7) := [(1,![-2609,6431,4900,-8406,5655,7649,8216]), (1,![-8504,-4860,-165,-5235,4502,2051,-5245]), (1,![2545,1685,-7289,1142,3488,5450,2109]), (1,![-3793,-5671,-4776,777,5964,2751,-713])]

theorem check534_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,9,10,14,19,20,28,62,67,79,87,88,89,160]) witness534 := by
  decide +kernel

def rows534_0 : PaidTree.Certified ledger witness534 :=
  PaidTree.certify check534_0

def face534 : Ticket ledger :=
  PaidTree.finishCover rows534_0 1461501637330902918204768634865753173319430456911 (by decide +kernel)

def witness531 : List (Row 7) := [(1,![-4015,-8948,-4179,3062,6338,715,-427]), (1,![5590,2160,-6766,3617,1860,4198,3554]), (1,![5372,-3647,-3509,7868,-7093,-7940,-5024]), (1,![4875,1396,4943,3952,-2455,-4336,7870])]

theorem check531_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,9,10,16,20,28,62,67,79,88,89,160]) witness531 := by
  decide +kernel

def rows531_0 : PaidTree.Certified ledger witness531 :=
  PaidTree.certify check531_0

def face531 : Ticket ledger :=
  PaidTree.finishCover rows531_0 1461501637330902918204613892360842500785067591183 (by decide +kernel)

def witness549 : List (Row 7) := [(1,![1409,-8449,-332,6636,-1298,-6682,-152]), (1,![330,3244,8890,-830,-481,-2000,8792]), (1,![2538,3289,4253,385,-8227,-5991,-2883]), (1,![-9563,-2694,1661,-7424,5511,3930,-3788])]

theorem check549_0 :
    Thirteen.Loss.Test (select ledger ![0,6,7,9,10,11,12,14,16,26,50,52,64,79,162]) witness549 := by
  decide +kernel

def rows549_0 : PaidTree.Certified ledger witness549 :=
  PaidTree.certify check549_0

def face549 : Ticket ledger :=
  PaidTree.finishCover rows549_0 5846006549323611672814739935346494259511628488385 (by decide +kernel)

def witness550 : List (Row 7) := [(1,![-2589,-8309,-5748,4235,5737,-56,-1843]), (1,![-9597,-2798,3821,-7554,3685,1737,-6255]), (1,![-666,1498,-7025,-2231,5890,7741,20]), (1,![849,-4569,-1730,4473,-4336,-6085,-7580])]

theorem check550_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,11,12,14,50,52,64,79,81,161,162]) witness550 := by
  decide +kernel

def rows550_0 : PaidTree.Certified ledger witness550 :=
  PaidTree.certify check550_0

def face550 : Ticket ledger :=
  PaidTree.finishCover rows550_0 8769009823985417509222112018630699528081775812229 (by decide +kernel)

def witness554 : List (Row 7) := [(1,![946,-6622,2325,6026,-6432,-9540,-4170]), (1,![-7980,-4889,-1203,-5890,3990,2247,-7394]), (1,![-2670,3037,9472,-4822,580,-239,4987]), (1,![5318,4796,-1846,2393,-6508,-1963,-1745])]

theorem check554_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,9,10,12,14,16,17,19,20,25,26,49,79]) witness554 := by
  decide +kernel

def rows554_0 : PaidTree.Certified ledger witness554 :=
  PaidTree.certify check554_0

def face554 : Ticket ledger :=
  PaidTree.finishCover rows554_0 604462910370264643229253 (by decide +kernel)

def witness574 : List (Row 7) := [(1,![4155,-1960,-2360,5957,-5607,-5539,-4272]), (1,![4117,8730,-1234,-3024,148,6044,6154]), (1,![7967,1643,-2391,7250,-3066,-2327,6551]), (1,![-1514,-4150,-9337,1671,7689,5230,-976])]

theorem check574_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,9,10,11,12,14,31,76,79,81,122,161,168,170]) witness574 := by
  decide +kernel

def rows574_0 : PaidTree.Certified ledger witness574 :=
  PaidTree.certify check574_0

def face574 : Ticket ledger :=
  PaidTree.finishCover rows574_0 1873645099058222858049107098303638859189636049165965 (by decide +kernel)

def witness576 : List (Row 7) := [(1,![233,-7359,-6153,5979,4266,-780,175]), (1,![7183,3858,-6603,4120,-1603,2064,2195]), (1,![6950,2134,4280,5841,-7390,-6798,4914]), (1,![176,5137,457,-3626,4959,6993,8425])]

theorem check576_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,9,10,12,14,16,31,73,76,79,81,98,122,161,168,169,178]) witness576 := by
  decide +kernel

def rows576_0 : PaidTree.Certified ledger witness576 :=
  PaidTree.certify check576_0

def face576 : Ticket ledger :=
  PaidTree.finishCover rows576_0 384249241477217015153515894164189699648126692599355021 (by decide +kernel)

def witness573 : List (Row 7) := [(1,![-3918,-4019,-5983,-1890,4054,4345,-8027]), (1,![-4672,4813,6141,-7677,4150,3369,5915]), (1,![140,-5559,4716,3793,-4716,-8024,581]), (1,![-7923,-5455,2055,-4805,6640,2318,-462])]

theorem check573_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,9,10,11,12,13,14,15,17,27,43,45,46,79,117,168,176]) witness573 := by
  decide +kernel

def rows573_0 : PaidTree.Certified ledger witness573 :=
  PaidTree.certify check573_0

def face573 : Ticket ledger :=
  PaidTree.finishCover rows573_0 96155115723274764960610331987788639452100660333575757 (by decide +kernel)

def witness590 : List (Row 7) := [(1,![-5543,-7230,-2836,-640,4374,1833,-4088]), (1,![-7450,-1576,2567,-6119,6195,3930,1787]), (1,![1287,127,7708,1536,-4306,-7262,5083]), (1,![3477,-6723,-5092,7731,-4891,-5333,-7365])]

theorem check590_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,9,10,11,12,13,14,15,17,43,53,79,117]) witness590 := by
  decide +kernel

def rows590_0 : PaidTree.Certified ledger witness590 :=
  PaidTree.certify check590_0

def face590 : Ticket ledger :=
  PaidTree.finishCover rows590_0 166153499473718947031799192470355527 (by decide +kernel)

def witness592 : List (Row 7) := [(1,![550,588,78,200,508,359,1005]), (1,![-1949,5987,9896,-4359,496,-2486,8037]), (1,![4727,7591,-776,31,-7110,-355,-1226]), (1,![-8575,2483,-1201,-8996,6994,9672,-5733])]

theorem check592_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,9,10,11,12,13,14,16,43,53,169,175]) witness592 := by
  decide +kernel

def rows592_0 : PaidTree.Certified ledger witness592 :=
  PaidTree.certify check592_0

def face592 : Ticket ledger :=
  PaidTree.finishCover rows592_0 48638774490372449117818631232797898903165430378102471 (by decide +kernel)

def witness596 : List (Row 7) := [(1,![1247,5767,-3266,-1937,-1443,4128,-3537]), (1,![-9844,1386,2592,-9322,8228,6944,-1527]), (1,![1209,5557,8999,-1158,-3688,-5612,8072]), (1,![-235,-5824,1268,2826,4073,-1794,4470])]

theorem check596_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,11,12,13,15,17,43,53,121,149,169,175]) witness596 := by
  decide +kernel

def rows596_0 : PaidTree.Certified ledger witness596 :=
  PaidTree.certify check596_0

def face596 : Ticket ledger :=
  PaidTree.finishCover rows596_0 48638775203996298129254563331772629435527119130246789 (by decide +kernel)

def witness597 : List (Row 7) := [(1,![-1239,3965,5924,-3005,816,-227,6852]), (1,![-6260,6009,-192,-9049,2578,7276,-6045]), (1,![-5121,-2954,7069,-2533,1035,-3482,3684]), (1,![5746,6279,3858,1626,-9571,-5905,1709])]

theorem check597_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,11,12,15,43,53,117,121,149,169,175]) witness597 := by
  decide +kernel

def rows597_0 : PaidTree.Certified ledger witness597 :=
  PaidTree.certify check597_0

def face597 : Ticket ledger :=
  PaidTree.finishCover rows597_0 48638775203996298295408062804887113548503001665150597 (by decide +kernel)

def witness600 : List (Row 7) := [(1,![4393,2585,4858,3351,-2534,-3894,8435]), (1,![8135,190,-2839,8334,-9313,-6524,-2791]), (1,![3540,3898,-7453,749,2275,6079,-1281]), (1,![1408,8836,3574,-4328,-1287,2300,4405])]

theorem check600_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,9,10,12,13,14,15,16,17,53,79,117,176]) witness600 := by
  decide +kernel

def rows600_0 : PaidTree.Certified ledger witness600 :=
  PaidTree.certify check600_0

def face600 : Ticket ledger :=
  PaidTree.finishCover rows600_0 95780971304118053813550188670613271007961591513871941 (by decide +kernel)

def witness234 : List (Row 7) := [(1,![-2157,2064,8214,-3742,-2110,-2085,2150]), (1,![6741,-2108,-92,8697,-7006,-8415,482]), (1,![3065,7127,5214,-3049,-6728,-1454,129]), (1,![6363,6362,-2305,1026,1086,4765,9752])]

theorem check234_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,7,9,10,11,12,14,28,31,65,79,86,151,161,169,176,178,179]) witness234 := by
  decide +kernel

def rows234_0 : PaidTree.Certified ledger witness234 :=
  PaidTree.certify check234_0

theorem check234_1 :
    Thirteen.Loss.Test (select ledger ![180,182]) witness234 := by
  decide +kernel

def rows234_1 : PaidTree.Certified ledger witness234 :=
  PaidTree.certify check234_1

def face234 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows234_0 rows234_1) 8908381545979062458719768551509735990413646301388365447 (by decide +kernel)

def witness614 : List (Row 7) := [(1,![-619,1208,5338,-1382,433,-642,6064]), (1,![4680,1389,-7813,3618,4566,5329,5915]), (1,![-7696,-8185,-3009,-1125,7471,1863,-5149]), (1,![-4297,5440,1178,-9150,4809,8228,1307])]

theorem check614_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,11,12,14,28,31,79,141,151,177,180,181]) witness614 := by
  decide +kernel

def rows614_0 : PaidTree.Certified ledger witness614 :=
  PaidTree.certify check614_0

def face614 : Ticket ledger :=
  PaidTree.finishCover rows614_0 4789048568063185660931570549854584565401438391780793989 (by decide +kernel)

def witness623 : List (Row 7) := [(1,![-7876,1656,2235,-8828,6399,7401,-471]), (1,![4005,4880,-4067,-458,1828,5885,4812]), (1,![41,5331,7478,-4523,-6922,-3203,-3454]), (1,![-4680,-6709,-4746,1172,2790,-553,-8042])]

theorem check623_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,7,9,10,11,12,14,28,31,53,73,79,161,169,180,181,183]) witness623 := by
  decide +kernel

def rows623_0 : PaidTree.Certified ledger witness623 :=
  PaidTree.certify check623_0

def face623 : Ticket ledger :=
  PaidTree.finishCover rows623_0 16858202161366365526041773992658031096930013748895178375 (by decide +kernel)

def witness628 : List (Row 7) := [(1,![6737,2310,-7188,4332,1592,3919,4549]), (1,![6016,7486,5797,-324,-8829,-4291,2612]), (1,![3358,-5167,-3275,7152,-4397,-6612,-5241]), (1,![2666,-3450,1997,5474,-397,-4742,6708])]

theorem check628_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,7,9,10,12,16,53,79,117,150,169,175,182]) witness628 := by
  decide +kernel

def rows628_0 : PaidTree.Certified ledger witness628 :=
  PaidTree.certify check628_0

def face628 : Ticket ledger :=
  PaidTree.finishCover rows628_0 6178620939381175575423320120366039549850391456524605063 (by decide +kernel)

def witness642 : List (Row 7) := [(1,![8336,5193,3131,4825,-7048,-5605,4704]), (1,![-570,7236,1328,-4504,6431,7925,5165]), (1,![5102,-4062,-8615,6722,902,1193,-528]), (1,![2032,-2037,3769,3351,2852,-2082,7134])]

theorem check642_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,10,12,14,15,16,18,48,53,73,79]) witness642 := by
  decide +kernel

def rows642_0 : PaidTree.Certified ledger witness642 :=
  PaidTree.certify check642_0

def face642 : Ticket ledger :=
  PaidTree.finishCover rows642_0 613907652061728109614279 (by decide +kernel)

def witness643 : List (Row 7) := [(1,![7057,6880,7118,2052,-7744,-6092,2866]), (1,![3496,-3987,-6676,5719,-6228,-6426,-6439]), (1,![6032,-102,-1411,5776,756,-356,6230]), (1,![-1251,6061,-1659,-5449,-799,4631,-3390])]

theorem check643_0 :
    Thirteen.Loss.Test (select ledger ![0,1,6,7,9,10,14,16,18,48,49,51,53,73,79]) witness643 := by
  decide +kernel

def rows643_0 : PaidTree.Certified ledger witness643 :=
  PaidTree.certify check643_0

def face643 : Ticket ledger :=
  PaidTree.finishCover rows643_0 613907654876477876684483 (by decide +kernel)

def witness644 : List (Row 7) := [(1,![-8537,-7886,-2728,-3779,4688,1634,-5997]), (1,![-3485,4805,9451,-7459,4034,3814,6370]), (1,![2972,-2555,1351,5444,-7779,-9097,-4287]), (1,![2471,2858,1180,654,-1102,-30,2249])]

theorem check644_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,9,10,14,17,18,48,49,51,53,73,79]) witness644 := by
  decide +kernel

def rows644_0 : PaidTree.Certified ledger witness644 :=
  PaidTree.certify check644_0

def face644 : Ticket ledger :=
  PaidTree.finishCover rows644_0 613907654876477876749895 (by decide +kernel)

def witness647 : List (Row 7) := [(1,![1167,7273,-3788,-4258,3001,7879,1664]), (1,![-3956,2239,6987,-5707,-2021,-1182,-1126]), (1,![7053,6468,4660,3264,-5810,-3265,8323]), (1,![-5764,485,3884,-6215,7289,5084,5165])]

theorem check647_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,9,10,12,14,16,17,18,73,79,85,98,178]) witness647 := by
  decide +kernel

def rows647_0 : PaidTree.Certified ledger witness647 :=
  PaidTree.certify check647_0

def face647 : Ticket ledger :=
  PaidTree.finishCover rows647_0 383123885216472214589587073739526886832476342190560837 (by decide +kernel)

def witness657 : List (Row 7) := [(1,![415,3754,-4790,-2856,2175,6193,-1232]), (1,![9794,4847,-1038,5811,-5011,-2084,6984]), (1,![809,4097,6923,-2552,-7959,-4986,-3628]), (1,![-1796,6754,5294,-7179,2607,5694,6043])]

theorem check657_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,7,9,10,12,14,28,53,73,79,98,154,161,178,184,187]) witness657 := by
  decide +kernel

def rows657_0 : PaidTree.Certified ledger witness657 :=
  PaidTree.certify check657_0

def face657 : Ticket ledger :=
  PaidTree.finishCover rows657_0 221062484715743705563292753487647604645470210496550426247 (by decide +kernel)

def witness658 : List (Row 7) := [(1,![-2848,703,8783,-2532,-686,-3372,4467]), (1,![-6,-1889,-1520,1424,6537,4305,7016]), (1,![3859,9660,4507,-2070,-3897,585,4624]), (1,![-8774,1611,465,-9341,6449,8351,-3069])]

theorem check658_0 :
    Thirteen.Loss.Test (select ledger ![1,2,6,7,9,10,12,14,16,53,73,79,98,136,154]) witness658 := by
  decide +kernel

def rows658_0 : PaidTree.Certified ledger witness658 :=
  PaidTree.certify check658_0

def face658 : Ticket ledger :=
  PaidTree.finishCover rows658_0 22836050195581290174092486099800555342094489286 (by decide +kernel)

def witness664 : List (Row 7) := [(1,![-3973,3933,7271,-6950,-4199,-1447,-4470]), (1,![-2137,-6889,-4086,3270,-265,-3117,-8623]), (1,![-8719,-5033,1223,-4246,7588,3235,-758]), (1,![-1896,3425,-5377,-4792,4969,8815,-2253])]

theorem check664_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,12,16,45,53,73,79,95,140,167,169,176,178,185,188,190]) witness664 := by
  decide +kernel

def rows664_0 : PaidTree.Certified ledger witness664 :=
  PaidTree.certify check664_0

def face664 : Ticket ledger :=
  PaidTree.finishCover rows664_0 2011113989833616058008830841629044100095975188834266715781 (by decide +kernel)

def witness668 : List (Row 7) := [(1,![-466,2276,6133,-1774,1535,-149,5206]), (1,![7117,-1600,-862,9195,-9355,-9922,-1828]), (1,![-5739,-9544,-4522,-137,1341,-1191,-7797]), (1,![4022,1074,-6417,3502,-2882,307,-2957])]

theorem check668_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,9,10,12,13,14,15,43,48,49,53,73,161]) witness668 := by
  decide +kernel

def rows668_0 : PaidTree.Certified ledger witness668 :=
  PaidTree.certify check668_0

def face668 : Ticket ledger :=
  PaidTree.finishCover rows668_0 2923003274661805836407369674877308865471433471557 (by decide +kernel)

def witness672 : List (Row 7) := [(1,![8834,31,1330,8992,-7533,-8717,5579]), (1,![-1677,-3902,-3107,110,4791,3070,-1026]), (1,![-6,-8596,-5288,3813,-1811,-2927,-6219]), (1,![-4372,-3296,7784,-2140,4124,-2449,5396])]

theorem check672_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,7,9,10,12,13,14,16,43,53,55,73,95,185,188]) witness672 := by
  decide +kernel

def rows672_0 : PaidTree.Certified ledger witness672 :=
  PaidTree.certify check672_0

def face672 : Ticket ledger :=
  PaidTree.finishCover rows672_0 441358715769375991207203943858903135584107046517306652357 (by decide +kernel)

def witness687 : List (Row 7) := [(1,![2192,9752,4142,-5637,-1250,4718,5439]), (1,![3035,121,-9050,2742,4699,5757,2381]), (1,![-3984,-95,-916,-4193,-546,1122,-8044]), (1,![-8372,-2202,263,-6565,8720,6581,-148])]

theorem check687_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,12,14,16,53,73,79,95,98,140,161,169,178,188,190]) witness687 := by
  decide +kernel

def rows687_0 : PaidTree.Certified ledger witness687 :=
  PaidTree.certify check687_0

def face687 : Ticket ledger :=
  PaidTree.finishCover rows687_0 1961978167405397192793948646723661039701596204271558284933 (by decide +kernel)

def witness689 : List (Row 7) := [(1,![6245,4110,484,4508,-1916,-904,6082]), (1,![3404,-3584,3343,6786,-7973,-9842,-1189]), (1,![-6810,-6771,3192,-2749,5116,-187,-405]), (1,![-1739,4939,8853,-5104,2562,1505,7837])]

theorem check689_0 :
    Thirteen.Loss.Test (select ledger ![0,2,9,10,12,15,43,45,49,53,55,79,94,95,161]) witness689 := by
  decide +kernel

def rows689_0 : PaidTree.Certified ledger witness689 :=
  PaidTree.certify check689_0

def face689 : Ticket ledger :=
  PaidTree.finishCover rows689_0 2923003274661805836466791391781219742748302677509 (by decide +kernel)

def witness690 : List (Row 7) := [(1,![-6563,3907,7047,-8423,-609,646,-2349]), (1,![-790,4853,-5318,-3873,3951,7969,-1566]), (1,![-3089,537,1374,-3052,8939,5965,4902]), (1,![-6837,-7802,-4489,-2174,2023,685,-8245])]

theorem check690_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,10,12,14,15,16,45,49,53,73,79,94,161]) witness690 := by
  decide +kernel

def rows690_0 : PaidTree.Certified ledger witness690 :=
  PaidTree.certify check690_0

def face690 : Ticket ledger :=
  PaidTree.finishCover rows690_0 2923003274661805836427177319968784502097709225093 (by decide +kernel)

def witness654 : List (Row 7) := [(1,![-407,6032,7930,-5135,-5265,-1814,-317]), (1,![4124,-482,4141,5062,-1739,-4414,7653]), (1,![-3196,-7423,2544,2627,-3327,-7774,-6363]), (1,![-8520,-2875,3669,-6409,7627,4094,908])]

theorem check654_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,16,45,49,53,79,95,185,186,188,190]) witness654 := by
  decide +kernel

def rows654_0 : PaidTree.Certified ledger witness654 :=
  PaidTree.certify check654_0

def face654 : Ticket ledger :=
  PaidTree.finishCover rows654_0 2108713864231463069101085509398440122379436613569576240773 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
