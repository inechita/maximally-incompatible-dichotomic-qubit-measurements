import QubitMeasurements.Seven.TenJoint1529AltRightCut04

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check506_1 :
    Thirteen.Loss.Test (select ledger ![166,169,172,175,188,189,192,194,196,198,200,211,213,217,224]) witness506 := by
  decide +kernel

def rows506_1 : PaidTree.Certified ledger witness506 :=
  PaidTree.certify check506_1

def face506 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows506_0 rows506_1) 27187028437729669301040903314578826852189425934509226240363183747072 (by decide +kernel)

def witness761 : List (Row 7) := [(1,![5095,-3919,530,1226,-8548,6996,-2557]), (1,![5054,968,5175,3937,-2852,-5056,9136]), (1,![-6769,-8861,5511,2861,-2219,-5004,-1199]), (1,![1629,2273,-6522,8648,-3722,659,2921])]

theorem check761_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,51,57,58,59,64,69,70,73,75,83,87,93,104,118,120]) witness761 := by
  decide +kernel

def rows761_0 : PaidTree.Certified ledger witness761 :=
  PaidTree.certify check761_0

theorem check761_1 :
    Thirteen.Loss.Test (select ledger ![145,146,162,163,164,169,188,190,192,196,203,208,209,228]) witness761 := by
  decide +kernel

def rows761_1 : PaidTree.Certified ledger witness761 :=
  PaidTree.certify check761_1

def face761 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows761_0 rows761_1) 431360393767004906274218990641965280478672460431779392811721830694912 (by decide +kernel)

def witness763 : List (Row 7) := [(1,![-8582,302,-7431,5278,2270,-1503,-3276]), (1,![3566,4909,-3897,5894,-2539,-1438,6656]), (1,![-3597,-7005,-900,4347,-7646,4083,-3808]), (1,![819,5169,-5362,-4299,5470,8887,-5518])]

theorem check763_0 :
    Thirteen.Loss.Test (select ledger ![41,44,46,47,48,50,51,57,58,59,64,69,70,73,75,83,87,118,119,127]) witness763 := by
  decide +kernel

def rows763_0 : PaidTree.Certified ledger witness763 :=
  PaidTree.certify check763_0

theorem check763_1 :
    Thirteen.Loss.Test (select ledger ![162,164,169,171,172,182,185,186,188,189,190,192,194,196,200,203,217,238,241,250]) witness763 := by
  decide +kernel

def rows763_1 : PaidTree.Certified ledger witness763 :=
  PaidTree.certify check763_1

theorem check763_2 :
    Thirteen.Loss.Test (select ledger ![262,267]) witness763 := by
  decide +kernel

def rows763_2 : PaidTree.Certified ledger witness763 :=
  PaidTree.certify check763_2

def face763 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows763_0 (PaidTree.union rows763_1 rows763_2)) 244554705696012244190680653337876730610747946331612127863489841167768986050363392 (by decide +kernel)

def witness512 : List (Row 7) := [(1,![1864,-2042,9548,670,-1614,-5287,5882]), (1,![-2960,6123,-2719,2435,7368,-7754,5462]), (1,![7527,7599,1167,-7505,2326,3338,2745]), (1,![-5575,-761,-250,-6106,6137,-871,-5292])]

theorem check512_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,59,70,75,87,162,172,185,190,192,196,203]) witness512 := by
  decide +kernel

def rows512_0 : PaidTree.Certified ledger witness512 :=
  PaidTree.certify check512_0

def face512 : Ticket ledger :=
  PaidTree.finishCover rows512_0 12963833404856806869012033538019609844667490773065307399389184 (by decide +kernel)

def witness513 : List (Row 7) := [(1,![8486,-687,6082,2,-6877,3461,3547]), (1,![-1281,-2317,5356,-6714,1582,1394,-3907]), (1,![-5055,-7801,3685,7390,-3867,-4772,685]), (1,![874,5769,4552,-544,5935,-7955,8465])]

theorem check513_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,57,58,59,70,73,75,83,87,93,162,185,188,190,192,203]) witness513 := by
  decide +kernel

def rows513_0 : PaidTree.Certified ledger witness513 :=
  PaidTree.certify check513_0

def face513 : Ticket ledger :=
  PaidTree.finishCover rows513_0 12863792089962770937831022291124954499556130239928998261948416 (by decide +kernel)

def witness517 : List (Row 7) := [(1,![7978,3890,5299,-8883,-12,3590,1602]), (1,![-3050,13,5123,-1311,4598,-6994,3247]), (1,![4028,5832,2067,3991,983,-5763,9314]), (1,![3285,-7130,6433,1852,-8825,2230,333])]

theorem check517_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,58,59,70,75,83,87,172,182,189,192,196,197]) witness517 := by
  decide +kernel

def rows517_0 : PaidTree.Certified ledger witness517 :=
  PaidTree.certify check517_0

def face517 : Ticket ledger :=
  PaidTree.finishCover rows517_0 308368758719344862586244941765478453186529790986212681449472 (by decide +kernel)

def witness518 : List (Row 7) := [(1,![2100,1953,4481,-8994,4177,1985,-2189]), (1,![6318,-3794,8440,-1096,-7442,3020,1961]), (1,![128,5226,-856,2480,5055,-8000,8790]), (1,![7459,7379,-2818,-3425,1265,4788,3753])]

theorem check518_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,48,50,57,58,70,73,75,83,87,93,102,163,185,186,188,189,192]) witness518 := by
  decide +kernel

def rows518_0 : PaidTree.Certified ledger witness518 :=
  PaidTree.certify check518_0

theorem check518_1 :
    Thirteen.Loss.Test (select ledger ![196,200,203]) witness518 := by
  decide +kernel

def rows518_1 : PaidTree.Certified ledger witness518 :=
  PaidTree.certify check518_1

def face518 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows518_0 rows518_1) 14570477203991486193935136086447161767953487199993458983960576 (by decide +kernel)

def witness549 : List (Row 7) := [(1,![-2146,4453,83,4853,5083,-9153,8312]), (1,![1425,-6285,5583,5124,-7142,-766,1921]), (1,![7966,4159,-2444,767,-3437,3819,2978]), (1,![5466,4832,7926,-7042,3365,-1020,4282])]

theorem check549_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,57,58,70,73,75,78,83,85,87,93,163,185,188,189,192,194]) witness549 := by
  decide +kernel

def rows549_0 : PaidTree.Certified ledger witness549 :=
  PaidTree.certify check549_0

theorem check549_1 :
    Thirteen.Loss.Test (select ledger ![200,204,205,206,211]) witness549 := by
  decide +kernel

def rows549_1 : PaidTree.Certified ledger witness549 :=
  PaidTree.certify check549_1

def face549 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows549_0 rows549_1) 3472625725148799303574184594397335782215540294719818933110571008 (by decide +kernel)

def witness580 : List (Row 7) := [(1,![928,-3574,5227,4255,-3863,-3286,4136]), (1,![-8636,565,-2120,4131,5830,-7935,2506]), (1,![3135,6132,7823,-7218,6886,-3616,4766]), (1,![-3836,-7021,2638,-3565,-1909,3626,-7340])]

theorem check580_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,57,58,70,73,75,79,85,87,93,163,185,188,189,194,200]) witness580 := by
  decide +kernel

def rows580_0 : PaidTree.Certified ledger witness580 :=
  PaidTree.certify check580_0

theorem check580_1 :
    Thirteen.Loss.Test (select ledger ![204,205,206,211,213]) witness580 := by
  decide +kernel

def rows580_1 : PaidTree.Certified ledger witness580 :=
  PaidTree.certify check580_1

def face580 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows580_0 rows580_1) 16636655906616712254133174219066716614401641942331017591947001856 (by decide +kernel)

def witness531 : List (Row 7) := [(1,![-1369,4274,-108,-7061,8356,347,-3210]), (1,![240,-647,-7551,-151,-3976,8293,-7245]), (1,![-9902,-6029,-4080,5976,2032,-4782,-3038]), (1,![-45,6704,-5128,3792,3197,-2865,5287])]

theorem check531_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,58,70,73,75,78,83,87,102,104,145,146,149,166,172,189]) witness531 := by
  decide +kernel

def rows531_0 : PaidTree.Certified ledger witness531 :=
  PaidTree.certify check531_0

theorem check531_1 :
    Thirteen.Loss.Test (select ledger ![192,205]) witness531 := by
  decide +kernel

def rows531_1 : PaidTree.Certified ledger witness531 :=
  PaidTree.certify check531_1

def face531 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows531_0 rows531_1) 51429079161819846491926975901934673364654754729079116274860032 (by decide +kernel)

def witness539 : List (Row 7) := [(1,![-4477,2371,254,-5156,8925,-3374,-2135]), (1,![-4524,162,-9812,2345,1119,3720,-5960]), (1,![7502,8221,508,-6009,1711,3835,2166]), (1,![1787,-5172,1839,-5638,-4017,7749,-7431])]

theorem check539_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,59,70,75,87,102,104,105,145,149,192]) witness539 := by
  decide +kernel

def rows539_0 : PaidTree.Certified ledger witness539 :=
  PaidTree.certify check539_0

def face539 : Ticket ledger :=
  PaidTree.finishCover rows539_0 6277101735387438989172539530312464623856565528902810730496 (by decide +kernel)

def witness540 : List (Row 7) := [(1,![2376,667,-6177,4578,-5726,3998,-99]), (1,![-5494,57,-7525,-319,3389,2191,-6388]), (1,![5732,9873,913,-5596,5747,125,4631]), (1,![5594,-1437,2091,-6899,-4762,8898,-6142])]

theorem check540_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,70,73,75,79,87,104,105,145,149,192]) witness540 := by
  decide +kernel

def rows540_0 : PaidTree.Certified ledger witness540 :=
  PaidTree.certify check540_0

def face540 : Ticket ledger :=
  PaidTree.finishCover rows540_0 6277101735387438989172539525241862836850714235217572265984 (by decide +kernel)

def witness541 : List (Row 7) := [(1,![-1802,-2077,-2727,-4202,1203,6592,-7323]), (1,![-3312,-3524,1141,2511,-959,-3174,500]), (1,![-2413,-8807,8832,2103,-3915,-5125,2166]), (1,![-8941,-2383,3637,-8461,9071,-4493,-6435])]

theorem check541_0 :
    Thirteen.Loss.Test (select ledger ![12,45,46,47,48,51,57,58,59,64,69,87,119,120,162]) witness541 := by
  decide +kernel

def rows541_0 : PaidTree.Certified ledger witness541 :=
  PaidTree.certify check541_0

def face541 : Ticket ledger :=
  PaidTree.finishCover rows541_0 5846006549325605514808571447789152602062854295552 (by decide +kernel)

def witness544 : List (Row 7) := [(1,![262,-2381,5376,-7258,607,2367,-4044]), (1,![-6863,-7605,5642,4907,-788,-7528,645]), (1,![4243,4650,5216,-128,1764,-5091,8737]), (1,![-5899,3853,-3470,-4817,9792,-3433,-2623])]

theorem check544_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,51,57,58,59,69,70,87,162,169,196,201]) witness544 := by
  decide +kernel

def rows544_0 : PaidTree.Certified ledger witness544 :=
  PaidTree.certify check544_0

def face544 : Ticket ledger :=
  PaidTree.finishCover rows544_0 3314309717038302288168042721246749396127922522508963820339200 (by decide +kernel)

def witness546 : List (Row 7) := [(1,![5420,4636,1706,4644,-1165,-4106,9558]), (1,![2899,-6755,7383,1569,-7695,1735,166]), (1,![-7658,-3952,3230,4162,2880,-8682,1868]), (1,![1883,4151,5668,-7657,5579,-2177,2258])]

theorem check546_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,51,57,58,59,69,70,87,162,194,196,201]) witness546 := by
  decide +kernel

def rows546_0 : PaidTree.Certified ledger witness546 :=
  PaidTree.certify check546_0

def face546 : Ticket ledger :=
  PaidTree.finishCover rows546_0 3339418123231560172909963584819293427441595038222982496387072 (by decide +kernel)

def witness678 : List (Row 7) := [(1,![-2553,7281,-6118,3479,6464,-4194,3286]), (1,![-7734,-4459,-6998,1128,1940,2805,-8911]), (1,![-4258,-5203,646,8861,-3115,-5710,2982]), (1,![-3939,-84,3629,-2845,6688,-6475,936])]

theorem check678_0 :
    Thirteen.Loss.Test (select ledger ![13,44,45,46,47,48,58,59,70,83,87,169,180,189,192,196,197,198]) witness678 := by
  decide +kernel

def rows678_0 : PaidTree.Certified ledger witness678 :=
  PaidTree.certify check678_0

def face678 : Ticket ledger :=
  PaidTree.finishCover rows678_0 710098667059447965611204330967681212396592408904724943740928 (by decide +kernel)

def witness577 : List (Row 7) := [(1,![4262,6222,-1745,-2888,2061,3175,1359]), (1,![4024,-2388,6920,-8734,1001,-494,94]), (1,![-4232,-239,1667,3672,2565,-9454,8112]), (1,![6907,-7450,6802,1366,-9389,520,5686])]

theorem check577_0 :
    Thirteen.Loss.Test (select ledger ![13,41,44,45,46,47,50,57,58,59,64,69,70,73,78,83,85,87,93,102]) witness577 := by
  decide +kernel

def rows577_0 : PaidTree.Certified ledger witness577 :=
  PaidTree.certify check577_0

theorem check577_1 :
    Thirteen.Loss.Test (select ledger ![114,116,118,127,136,140,141,142,162,164,169,171,182,185,186,188,189,192,194,196]) witness577 := by
  decide +kernel

def rows577_1 : PaidTree.Certified ledger witness577 :=
  PaidTree.certify check577_1

theorem check577_2 :
    Thirteen.Loss.Test (select ledger ![200,203,204,205,210,211,212,213,216,218,219,224,235,238,239,241,249,250,251,253]) witness577 := by
  decide +kernel

def rows577_2 : PaidTree.Certified ledger witness577 :=
  PaidTree.certify check577_2

theorem check577_3 :
    Thirteen.Loss.Test (select ledger ![254,258,261,262,264,265,267]) witness577 := by
  decide +kernel

def rows577_3 : PaidTree.Certified ledger witness577 :=
  PaidTree.certify check577_3

def face577 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows577_0 rows577_1) (PaidTree.union rows577_2 rows577_3)) 337699491543429937853491294166919117928386779386433935717778074810069321473073152 (by decide +kernel)

def witness1093 : List (Row 7) := [(1,![-2933,3135,-7552,-2688,5029,5305,-7143]), (1,![-7164,790,-3948,6112,5990,-8114,2294]), (1,![5571,8157,-3011,2447,-1700,1672,6290]), (1,![3004,4796,4276,-7029,5993,-1790,2032])]

theorem check1093_0 :
    Thirteen.Loss.Test (select ledger ![12,13,14,44,45,47,48,58,64,73,83,87,120,146,169,171,192,286,288,289]) witness1093 := by
  decide +kernel

def rows1093_0 : PaidTree.Certified ledger witness1093 :=
  PaidTree.certify check1093_0

theorem check1093_1 :
    Thirteen.Loss.Test (select ledger ![290,296,313,325,343,349,364,366,386]) witness1093 := by
  decide +kernel

def rows1093_1 : PaidTree.Certified ledger witness1093 :=
  PaidTree.certify check1093_1

def face1093 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1093_0 rows1093_1) 157608212670149206090075122427619665084712477412998449113783589564824316642218282099795639394421893900974146082336768 (by decide +kernel)

def witness552 : List (Row 7) := [(1,![-5712,-1563,-5549,-2522,4326,3298,-8765]), (1,![-3800,5183,-3518,3878,6731,-6456,4638]), (1,![-554,-534,-7456,6688,-5908,3798,-1152]), (1,![7253,8390,-1102,-5818,1027,5745,558])]

theorem check552_0 :
    Thirteen.Loss.Test (select ledger ![12,44,45,46,47,48,58,64,73,83,87,120,146,171,192]) witness552 := by
  decide +kernel

def rows552_0 : PaidTree.Certified ledger witness552 :=
  PaidTree.certify check552_0

def face552 : Ticket ledger :=
  PaidTree.finishCover rows552_0 6277104728542123220507089254842719301170910175434865905664 (by decide +kernel)

def witness554 : List (Row 7) := [(1,![-1904,-8432,-3073,6284,-8631,2724,-2824]), (1,![1140,-3440,1998,-7274,-576,6969,-8290]), (1,![-9342,-2874,-5212,2378,3915,-2640,-4096]), (1,![2789,2963,-7706,1387,-3135,6085,-2551])]

theorem check554_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,58,70,73,79,83,87,102,146,189,205]) witness554 := by
  decide +kernel

def rows554_0 : PaidTree.Certified ledger witness554 :=
  PaidTree.certify check554_0

def face554 : Ticket ledger :=
  PaidTree.finishCover rows554_0 51422802054004612241641247222722667572585294594438434538913792 (by decide +kernel)

def witness557 : List (Row 7) := [(1,![3370,-597,6050,-8970,1066,3539,-3490]), (1,![-2918,2136,4708,885,6936,-9316,6703]), (1,![-466,-7848,4346,3248,-6977,-407,-292]), (1,![8938,5785,4724,-2862,-1434,714,6540])]

theorem check557_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,58,70,73,79,87,104,145,149,183,192]) witness557 := by
  decide +kernel

def rows557_0 : PaidTree.Certified ledger witness557 :=
  PaidTree.certify check557_0

def face557 : Ticket ledger :=
  PaidTree.finishCover rows557_0 6289361699714366100039406260894246065237679667719528513536 (by decide +kernel)

def witness558 : List (Row 7) := [(1,![2278,2923,679,5522,-1406,-5152,8744]), (1,![2813,-1316,-6087,6263,-7546,8037,-2384]), (1,![-8220,-7258,-1488,5400,-1447,-2823,-3791]), (1,![4395,-6085,7762,-1050,-6242,933,1864])]

theorem check558_0 :
    Thirteen.Loss.Test (select ledger ![12,45,46,48,50,51,57,58,59,64,69,70,119,162,182]) witness558 := by
  decide +kernel

def rows558_0 : PaidTree.Certified ledger witness558 :=
  PaidTree.certify check558_0

def face558 : Ticket ledger :=
  PaidTree.finishCover rows558_0 6129988009470104757709674921233027326405684836775759872 (by decide +kernel)

def witness560 : List (Row 7) := [(1,![-7026,-5729,4044,4623,43,-6906,1190]), (1,![1043,5184,-5673,7048,963,-3399,5619]), (1,![-7002,258,-6603,-2223,5057,1342,-6709]), (1,![700,-6341,-2801,4898,-8572,6240,-4689])]

theorem check560_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,51,57,58,59,64,69,70,119,162,164,192,194,206,208]) witness560 := by
  decide +kernel

def rows560_0 : PaidTree.Certified ledger witness560 :=
  PaidTree.certify check560_0

def face560 : Ticket ledger :=
  PaidTree.finishCover rows560_0 514251559671583051609993667219266142728299522245773708012552192 (by decide +kernel)

def witness562 : List (Row 7) := [(1,![6164,-2791,-3171,3743,-8864,7806,-2777]), (1,![-1621,-4072,3171,-8652,48,5271,-7297]), (1,![-7282,-7853,861,3311,-3092,-455,-4455]), (1,![2517,-3733,8895,378,-3442,-3325,4379])]

theorem check562_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,51,57,58,59,64,69,70,119,162,206,207]) witness562 := by
  decide +kernel

def rows562_0 : PaidTree.Certified ledger witness562 :=
  PaidTree.certify check562_0

def face562 : Ticket ledger :=
  PaidTree.finishCover rows562_0 308532104497731978910606046005790032316053566737165309907566592 (by decide +kernel)

def witness567 : List (Row 7) := [(1,![-1642,695,-5729,-4425,1612,6834,-8035]), (1,![6519,-3117,3758,-3496,-6149,6307,-2341]), (1,![6560,9469,-2387,-1762,4128,-486,5449]), (1,![3428,348,-6881,8067,-6521,3641,493])]

theorem check567_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,57,58,59,64,69,70,73,83,93,102,114,164,188,189,192]) witness567 := by
  decide +kernel

def rows567_0 : PaidTree.Certified ledger witness567 :=
  PaidTree.certify check567_0

theorem check567_1 :
    Thirteen.Loss.Test (select ledger ![196,203,206,208,211,212,216,218,219]) witness567 := by
  decide +kernel

def rows567_1 : PaidTree.Certified ledger witness567 :=
  PaidTree.certify check567_1

def face567 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows567_0 rows567_1) 1379460002601373712478843764271445801417833531382012485832483536896 (by decide +kernel)

def witness575 : List (Row 7) := [(1,![956,4625,-887,6227,1540,-6497,7804]), (1,![-1894,7730,-1604,640,8420,-5545,4972]), (1,![7608,3987,-4612,1567,-3696,4794,-202]), (1,![-6132,-1717,-8680,7638,-3612,2007,-3784])]

theorem check575_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,50,53,58,70,73,78,83,85,93,102,116,147,153,188,213]) witness575 := by
  decide +kernel

def rows575_0 : PaidTree.Certified ledger witness575 :=
  PaidTree.certify check575_0

theorem check575_1 :
    Thirteen.Loss.Test (select ledger ![214,215,221,222,225,234,235]) witness575 := by
  decide +kernel

def rows575_1 : PaidTree.Certified ledger witness575 :=
  PaidTree.certify check575_1

def face575 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows575_0 rows575_1) 82885078183076850525126238450365443319736289286129515296548762731675648 (by decide +kernel)

def witness576 : List (Row 7) := [(1,![-9213,-5109,-4055,2882,1359,-1375,-5999]), (1,![-3462,-2720,8554,-2204,3390,-6362,2246]), (1,![217,5563,-1926,-8607,7059,2474,-3131]), (1,![-1753,5961,-2580,3569,6068,-7176,7010])]

theorem check576_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,57,58,70,73,83,93,102,171,188,189,192,194,196,200,203,206]) witness576 := by
  decide +kernel

def rows576_0 : PaidTree.Certified ledger witness576 :=
  PaidTree.certify check576_0

theorem check576_1 :
    Thirteen.Loss.Test (select ledger ![213,218,219]) witness576 := by
  decide +kernel

def rows576_1 : PaidTree.Certified ledger witness576 :=
  PaidTree.certify check576_1

def face576 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows576_0 rows576_1) 1277028975954582806663022586357209787176072349925999377772990955520 (by decide +kernel)

def witness778 : List (Row 7) := [(1,![2524,3303,-9209,6309,-2981,3537,-876]), (1,![-1693,7358,-1448,-2736,9042,-4039,2997]), (1,![7236,5831,3082,778,1575,-4260,8401]), (1,![-6196,961,-1893,7217,2619,-7281,4433])]

theorem check778_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,70,73,83,85,93,102,114,188,194,211,212,213,214,215]) witness778 := by
  decide +kernel

def rows778_0 : PaidTree.Certified ledger witness778 :=
  PaidTree.certify check778_0

theorem check778_1 :
    Thirteen.Loss.Test (select ledger ![220,221,222,224,259,260]) witness778 := by
  decide +kernel

def rows778_1 : PaidTree.Certified ledger witness778 :=
  PaidTree.certify check778_1

def face778 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows778_0 rows778_1) 2779010141734445634807787325487965621358471822106084994921665303902000957620224 (by decide +kernel)

def witness630 : List (Row 7) := [(1,![4487,7344,-7574,5486,-800,888,3623]), (1,![6780,4339,6492,-4447,3261,-2999,6231]), (1,![4545,-205,-541,-6554,-1733,8183,-6448]), (1,![3635,-5213,-416,2673,-9257,4820,-2541])]

theorem check630_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,64,70,73,78,83,85,93,102,104,188,211,213,214,223]) witness630 := by
  decide +kernel

def rows630_0 : PaidTree.Certified ledger witness630 :=
  PaidTree.certify check630_0

theorem check630_1 :
    Thirteen.Loss.Test (select ledger ![228]) witness630 := by
  decide +kernel

def rows630_1 : PaidTree.Certified ledger witness630 :=
  PaidTree.certify check630_1

def face630 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows630_0 rows630_1) 444881903126868226827563445682310134092455877450219488005465225297920 (by decide +kernel)

def witness587 : List (Row 7) := [(1,![3230,-223,7864,-9470,2691,1915,-1595]), (1,![-926,8620,657,-1168,9134,-7281,6790]), (1,![9135,5062,-3363,931,-2874,3818,2156]), (1,![-2289,51,-5138,-2840,1020,5360,-6833])]

theorem check587_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,57,70,73,78,85,93,102,188,211,216]) witness587 := by
  decide +kernel

def rows587_0 : PaidTree.Certified ledger witness587 :=
  PaidTree.certify check587_0

def face587 : Ticket ledger :=
  PaidTree.finishCover rows587_0 108603301175518457243895513788521977359884637848567061547166203904 (by decide +kernel)

def witness592 : List (Row 7) := [(1,![-2151,6086,290,-4623,9691,-4023,2417]), (1,![7087,5829,1916,1517,926,-3563,8642]), (1,![3085,-3275,7345,-8621,-880,3022,-2851]), (1,![5968,4270,-6502,-1408,-2106,7872,-3366])]

theorem check592_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,70,73,83,192,196,206,212,213,218]) witness592 := by
  decide +kernel

def rows592_0 : PaidTree.Certified ledger witness592 :=
  PaidTree.certify check592_0

def face592 : Ticket ledger :=
  PaidTree.finishCover rows592_0 441098172107645296248739411707699964272273388753615445539212492800 (by decide +kernel)

def witness618 : List (Row 7) := [(1,![-8774,-8371,1048,2410,-2471,-912,-5028]), (1,![-3067,2629,2240,4646,4618,-9578,8639]), (1,![-2129,1289,6966,-8361,7350,-2618,184]), (1,![3009,-4619,6733,-1636,-4305,746,181])]

theorem check618_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,57,58,70,73,78,83,93,188,189,205,206,211,226]) witness618 := by
  decide +kernel

def rows618_0 : PaidTree.Certified ledger witness618 :=
  PaidTree.certify check618_0

def face618 : Ticket ledger :=
  PaidTree.finishCover rows618_0 107843231944946407029203824958023712664029736250978205326666635411456 (by decide +kernel)

def witness615 : List (Row 7) := [(1,![6,-2126,-7272,4965,-5853,4991,-3396]), (1,![-1871,-6901,2076,5222,-5629,-1407,369]), (1,![2712,6913,1353,3585,3055,-6636,9388]), (1,![9440,213,6400,-5933,-4970,5390,421])]

theorem check615_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,56,58,70,73,79,93,188,205,206,211]) witness615 := by
  decide +kernel

def rows615_0 : PaidTree.Certified ledger witness615 :=
  PaidTree.certify check615_0

def face615 : Ticket ledger :=
  PaidTree.finishCover rows615_0 3445275559210133612429514465716291580190889627945792416327401472 (by decide +kernel)

def witness616 : List (Row 7) := [(1,![7166,8335,4988,-4347,9125,-6481,7393]), (1,![-4424,4027,-5986,2969,3596,-294,-873]), (1,![5041,-3778,5633,-8175,-786,5796,-4260]), (1,![-1907,125,-2745,-2333,1781,4929,-5140])]

theorem check616_0 :
    Thirteen.Loss.Test (select ledger ![46,47,48,50,56,58,70,72,73,78,93,188,205,206,211]) witness616 := by
  decide +kernel

def rows616_0 : PaidTree.Certified ledger witness616 :=
  PaidTree.certify check616_0

def face616 : Ticket ledger :=
  PaidTree.finishCover rows616_0 3445275559210133612429514465716291580190592118858444752027648000 (by decide +kernel)

def witness617 : List (Row 7) := [(1,![5944,-900,6973,-8319,-489,3393,-1444]), (1,![5238,5320,-6009,-1830,128,5622,-2261]), (1,![3816,-3283,-3890,4795,-9019,5169,-2556]), (1,![-4760,-7752,-342,-2106,-4288,5490,-9287])]

theorem check617_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,58,70,72,73,78,93,188,205,206,211]) witness617 := by
  decide +kernel

def rows617_0 : PaidTree.Certified ledger witness617 :=
  PaidTree.certify check617_0

def face617 : Ticket ledger :=
  PaidTree.finishCover rows617_0 3445275559210133612429514465716291580190592118786422342361808896 (by decide +kernel)

def witness619 : List (Row 7) := [(1,![6815,-1826,4226,-3404,-4500,4629,-1676]), (1,![-1714,-406,1306,-7146,3536,3892,-8231]), (1,![1207,5058,6039,-5748,8194,-4694,5401]), (1,![7010,8420,-6629,-2072,290,6432,-498])]

theorem check619_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,50,51,57,58,59,64,70,73,78,83,104,111,119,145,146,164,192]) witness619 := by
  decide +kernel

def rows619_0 : PaidTree.Certified ledger witness619 :=
  PaidTree.certify check619_0

theorem check619_1 :
    Thirteen.Loss.Test (select ledger ![223,228]) witness619 := by
  decide +kernel

def rows619_1 : PaidTree.Certified ledger witness619 :=
  PaidTree.certify check619_1

def face619 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows619_0 rows619_1) 444839120014262658370776589701426000643647097239076697761591075012608 (by decide +kernel)

def witness620 : List (Row 7) := [(1,![1325,-2346,-683,8405,-5826,-2586,4596]), (1,![-3968,-824,-8204,5183,-1860,1945,-3572]), (1,![5585,-2664,-2473,-1515,-7548,9420,-6288]), (1,![-7161,-9311,5108,-424,-2367,-883,-5153])]

theorem check620_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,51,57,58,64,70,73,83,104,111,145,146,164,192,223,228]) witness620 := by
  decide +kernel

def rows620_0 : PaidTree.Certified ledger witness620 :=
  PaidTree.certify check620_0

def face620 : Ticket ledger :=
  PaidTree.finishCover rows620_0 444839120014262658370776589701425336029649204478908214775126314450944 (by decide +kernel)

def witness629 : List (Row 7) := [(1,![201,-3344,-6314,6980,-8165,4375,-2252]), (1,![-7517,-225,-2610,6480,4117,-7872,3348]), (1,![-5463,-9364,3811,-624,-2207,-187,-5551]), (1,![3686,-1031,6226,2980,-3391,-4339,7272])]

theorem check629_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,58,64,70,73,78,83,104,192,200,213,228]) witness629 := by
  decide +kernel

def rows629_0 : PaidTree.Certified ledger witness629 :=
  PaidTree.certify check629_0

def face629 : Ticket ledger :=
  PaidTree.finishCover rows629_0 431372312324083952357386437451572431366886861173813319897131509612544 (by decide +kernel)

def witness645 : List (Row 7) := [(1,![-495,-974,-6061,5453,-8505,5448,-4144]), (1,![3625,4176,-4110,-2924,-49,7134,-4202]), (1,![-9304,-2628,-2523,3680,2179,-2520,-2767]), (1,![-205,-8642,6323,-6939,-4785,3613,-7582])]

theorem check645_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,50,51,58,64,69,70,81,103,104,116,174,192]) witness645 := by
  decide +kernel

def rows645_0 : PaidTree.Certified ledger witness645 :=
  PaidTree.certify check645_0

def face645 : Ticket ledger :=
  PaidTree.finishCover rows645_0 6277125680629506793349284379553319022044176817123057729536 (by decide +kernel)

def witness647 : List (Row 7) := [(1,![3411,4026,-468,5148,711,-4930,9434]), (1,![4770,-3749,8094,-6534,-3560,1705,-831]), (1,![-4906,-108,4470,-2980,8196,-7373,2670]), (1,![-6444,-8349,3777,4680,-4430,-4290,-1775])]

theorem check647_0 :
    Thirteen.Loss.Test (select ledger ![45,47,48,50,51,58,64,69,70,73,81,83,103,104,116,118,128,138,169,171]) witness647 := by
  decide +kernel

def rows647_0 : PaidTree.Certified ledger witness647 :=
  PaidTree.certify check647_0

theorem check647_1 :
    Thirteen.Loss.Test (select ledger ![192,200,229,238]) witness647 := by
  decide +kernel

def rows647_1 : PaidTree.Certified ledger witness647 :=
  PaidTree.certify check647_1

def face647 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows647_0 rows647_1) 442574484489558118018989540816735956332301300515460167045389153235632128 (by decide +kernel)

def witness648 : List (Row 7) := [(1,![-3330,73,-3399,-164,817,2837,-4428]), (1,![403,-7525,1410,-3321,-8668,7412,-8958]), (1,![-7465,-1917,-5347,8650,-2744,-2370,-242]), (1,![-5744,-6299,7606,-3755,4080,-5601,-260])]

theorem check648_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,48,50,58,64,70,81,83,103,104,116,200,229]) witness648 := by
  decide +kernel

def rows648_0 : PaidTree.Certified ledger witness648 :=
  PaidTree.certify check648_0

def face648 : Ticket ledger :=
  PaidTree.finishCover rows648_0 862718294955758517688334758326590357004724587096678399644318457397248 (by decide +kernel)

def witness658 : List (Row 7) := [(1,![960,8774,1749,-3472,8419,-5754,5778]), (1,![-1964,1612,-6217,8708,-1471,-3841,4209]), (1,![-9015,-2461,-771,-3260,5114,-1059,-5692]), (1,![-3732,-3788,7595,1213,879,-7141,4059])]

theorem check658_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,57,58,59,64,70,83,104,111,119,164]) witness658 := by
  decide +kernel

def rows658_0 : PaidTree.Certified ledger witness658 :=
  PaidTree.certify check658_0

def face658 : Ticket ledger :=
  PaidTree.finishCover rows658_0 23384026197295113921687698325069070649027014426624 (by decide +kernel)

def witness659 : List (Row 7) := [(1,![-6344,-7307,2546,-4930,1598,1992,-8656]), (1,![3578,4056,-8949,671,-2522,8830,-4432]), (1,![6822,-127,3608,-3261,-3585,4246,220]), (1,![-627,5487,625,-8037,8844,30,-2317])]

theorem check659_0 :
    Thirteen.Loss.Test (select ledger ![12,45,46,47,48,50,58,59,64,69,104,145,146,164,169]) witness659 := by
  decide +kernel

def rows659_0 : PaidTree.Certified ledger witness659 :=
  PaidTree.certify check659_0

def face659 : Ticket ledger :=
  PaidTree.finishCover rows659_0 771672998315187932015566850492768349591675028377600 (by decide +kernel)

def witness661 : List (Row 7) := [(1,![5987,3490,8212,-6008,5148,-4054,5550]), (1,![-1802,-5446,3890,-7850,1264,4353,-6885]), (1,![1107,-7581,2861,-1474,-6098,3695,-3699]), (1,![7724,814,-3038,-293,-5890,7138,-2844])]

theorem check661_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,50,58,64,70,73,78,83,106,132,147,152,215,234]) witness661 := by
  decide +kernel

def rows661_0 : PaidTree.Certified ledger witness661 :=
  PaidTree.certify check661_0

def face661 : Ticket ledger :=
  PaidTree.finishCover rows661_0 27607038043308089428332378295524120575056969365473173222840713854582784 (by decide +kernel)

def witness665 : List (Row 7) := [(1,![1064,5535,3920,-7318,7994,-3347,1926]), (1,![8476,5488,702,2498,-2628,-803,7001]), (1,![5062,-6173,7220,-6332,-4103,4486,-2732]), (1,![-1174,1058,5656,-299,3511,-8247,6308])]

theorem check665_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,48,50,58,64,70,73,83,115,123,131,147,152,215]) witness665 := by
  decide +kernel

def rows665_0 : PaidTree.Certified ledger witness665 :=
  PaidTree.certify check665_0

def face665 : Ticket ledger :=
  PaidTree.finishCover rows665_0 52656145834278593354846413307181598377477972686127291431903035392 (by decide +kernel)

def witness669 : List (Row 7) := [(1,![-2200,-9,7757,-6383,8149,-5848,2930]), (1,![4209,-2540,1456,-6763,-2435,7357,-6128]), (1,![-8237,-7355,-1674,265,-2384,2841,-7178]), (1,![3096,-6280,5907,-3666,-4687,1892,-1526])]

theorem check669_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,50,58,64,70,73,83,132,133,142,147,215,233,234]) witness669 := by
  decide +kernel

def rows669_0 : PaidTree.Certified ledger witness669 :=
  PaidTree.certify check669_0

def face669 : Ticket ledger :=
  PaidTree.finishCover rows669_0 41410530736889217003201884316673475991412659254167987954185677431635968 (by decide +kernel)

def witness674 : List (Row 7) := [(1,![-4350,-4780,-5324,-2289,-725,6749,-9875]), (1,![1537,-7436,8360,-490,-6428,1014,-257]), (1,![2127,4351,1132,-9609,4823,1471,-984]), (1,![-8612,-1706,-683,1471,5905,-7158,-1190])]

theorem check674_0 :
    Thirteen.Loss.Test (select ledger ![13,41,45,46,47,48,58,59,69,70,162,164,186,192,196]) witness674 := by
  decide +kernel

def rows674_0 : PaidTree.Certified ledger witness674 :=
  PaidTree.certify check674_0

def face674 : Ticket ledger :=
  PaidTree.finishCover rows674_0 106808809245419022618761412768341645517589054904996164804608 (by decide +kernel)

def witness1010 : List (Row 7) := [(1,![9613,4592,3852,-2300,-6853,3878,7185]), (1,![751,5903,-7544,-106,1460,7367,-2713]), (1,![1103,-6433,4914,-3104,-5855,2781,-4101]), (1,![-2407,-1632,-2022,9222,-4075,-4789,4918])]

theorem check1010_0 :
    Thirteen.Loss.Test (select ledger ![13,14,41,44,45,47,48,51,58,64,69,70,73,102,169,171,192,239,283,286]) witness1010 := by
  decide +kernel

def rows1010_0 : PaidTree.Certified ledger witness1010 :=
  PaidTree.certify check1010_0

theorem check1010_1 :
    Thirteen.Loss.Test (select ledger ![288,289,290,291,294,296,312,313,317,325,352,359,378]) witness1010 := by
  decide +kernel

def rows1010_1 : PaidTree.Certified ledger witness1010 :=
  PaidTree.certify check1010_1

def face1010 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows1010_0 rows1010_1) 615657530263949657212374786527916861068149847027379911149351849422662838841821084449206833577765592652144202244096 (by decide +kernel)

def witness677 : List (Row 7) := [(1,![245,-6881,3291,-4068,-4924,5540,-6389]), (1,![6497,-469,8952,545,-5141,-2434,7652]), (1,![5278,7101,148,-9067,3972,3492,477]), (1,![-5463,-1410,2997,-964,5790,-7153,616])]

theorem check677_0 :
    Thirteen.Loss.Test (select ledger ![13,41,45,46,47,48,58,59,69,70,164,169,186,192,196]) witness677 := by
  decide +kernel

def rows677_0 : PaidTree.Certified ledger witness677 :=
  PaidTree.certify check677_0

def face677 : Ticket ledger :=
  PaidTree.finishCover rows677_0 106808809987861854382860095215813540537460828890209896636416 (by decide +kernel)

def witness688 : List (Row 7) := [(1,![3881,2864,4146,-5305,2890,-2257,4165]), (1,![7266,7408,-3486,-2149,-1671,7200,2367]), (1,![-443,3990,-1973,8003,1923,-6560,8068]), (1,![-5650,4580,-8170,1779,9227,-59,-3456])]

theorem check688_0 :
    Thirteen.Loss.Test (select ledger ![41,44,45,47,48,51,58,64,69,70,73,118,128,239,241]) witness688 := by
  decide +kernel

def rows688_0 : PaidTree.Certified ledger witness688 :=
  PaidTree.certify check688_0

def face688 : Ticket ledger :=
  PaidTree.finishCover rows688_0 4417117661945960823958243751857296630183383662073751061262674953198632960 (by decide +kernel)

def witness689 : List (Row 7) := [(1,![8119,-3520,7155,-6321,-8106,3686,1243]), (1,![-3994,-6065,6629,-2597,747,-5862,452]), (1,![-69,1536,6,-6999,4406,1505,-2421]), (1,![-4254,-6960,-2202,-2071,-3782,7054,-9611])]

theorem check689_0 :
    Thirteen.Loss.Test (select ledger ![41,44,45,46,47,48,51,58,64,69,70,73,83,103,118,128,200,213,241,250]) witness689 := by
  decide +kernel

def rows689_0 : PaidTree.Certified ledger witness689 :=
  PaidTree.certify check689_0

theorem check689_1 :
    Thirteen.Loss.Test (select ledger ![264]) witness689 := by
  decide +kernel

def rows689_1 : PaidTree.Certified ledger witness689 :=
  PaidTree.certify check689_1

def face689 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows689_0 rows689_1) 29644587629841421816399721239367194160130118238711442342738200687268812774440960 (by decide +kernel)

def witness690 : List (Row 7) := [(1,![5314,6048,-2528,-5495,856,6839,-2002]), (1,![-2810,6214,-1860,1885,8629,-6644,4353]), (1,![-260,-4142,6728,-8103,2961,-1372,-2417]), (1,![-7986,-2763,-6697,761,4002,2679,-8437])]

theorem check690_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,48,58,64,69,70,73,120,123,128,171,229]) witness690 := by
  decide +kernel

def rows690_0 : PaidTree.Certified ledger witness690 :=
  PaidTree.certify check690_0

def face690 : Ticket ledger :=
  PaidTree.finishCover rows690_0 862718293348820476422499836038669603456418161641799808438262703325184 (by decide +kernel)

def witness700 : List (Row 7) := [(1,![3579,-4402,1388,3347,-8729,1651,839]), (1,![502,-4990,8590,-9160,2329,45,-2712]), (1,![-2213,621,4880,2168,4284,-9811,8056]), (1,![9057,7437,-672,-409,48,1001,5199])]

theorem check700_0 :
    Thirteen.Loss.Test (select ledger ![45,46,47,48,50,51,58,64,69,70,73,120,128,130,174]) witness700 := by
  decide +kernel

def rows700_0 : PaidTree.Certified ledger witness700 :=
  PaidTree.certify check700_0

def face700 : Ticket ledger :=
  PaidTree.finishCover rows700_0 23945242826031216152911772776468005130163748476026880 (by decide +kernel)

def witness701 : List (Row 7) := [(1,![567,9725,-5098,2374,6628,-805,3698]), (1,![-397,187,-814,-6374,2562,5080,-7070]), (1,![-163,-2084,8187,-4939,5965,-7316,6023]), (1,![-9974,-1013,-2510,5415,3729,-4472,197])]

theorem check701_0 :
    Thirteen.Loss.Test (select ledger ![44,45,46,47,50,51,58,64,69,70,73,82,103,118,128,169,192]) witness701 := by
  decide +kernel

def rows701_0 : PaidTree.Certified ledger witness701 :=
  PaidTree.certify check701_0

def face701 : Ticket ledger :=
  PaidTree.finishCover rows701_0 6277102483675519077598698227555395108034334750836439121920 (by decide +kernel)

def witness702 : List (Row 7) := [(1,![-8343,-341,-2993,1768,7018,-3284,-2639]), (1,![4645,1614,1490,-7990,952,5389,-3015]), (1,![2284,2721,5223,-1777,5875,-7747,7909]), (1,![1892,9479,-7844,5464,3912,384,4623])]

theorem check702_0 :
    Thirteen.Loss.Test (select ledger ![44,45,47,48,56,58,64,69,70,81,103,116,118,128,169]) witness702 := by
  decide +kernel

def rows702_0 : PaidTree.Certified ledger witness702 :=
  PaidTree.certify check702_0

def face702 : Ticket ledger :=
  PaidTree.finishCover rows702_0 748288838313762991881097462821877732490316582223872 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt.Right
