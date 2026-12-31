import QubitMeasurements.Seven.TenJoint162Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint162
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness58 : List (Row 7) := [(1,![-8354,1822,-610,-7623,-4473,-4767,-4358]), (1,![-5070,4926,-5568,-5354,5550,4752,-4190]), (1,![1797,7716,2157,-2517,4569,7237,-6362]), (1,![1108,3582,7996,-2616,-5317,-1510,-4789])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,11,12,13,14,15,16,17,18,20,56,58,65,66,70,81]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

def face58 : Ticket ledger :=
  PaidTree.finishCover rows58_0 2419143271602388209236028 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![-7304,2779,-3128,-1812,3560,-6539,-7264]), (1,![-2604,-4068,-8519,1017,1968,-1831,2927]), (1,![-6289,5416,3761,-9617,-5308,1123,-4854]), (1,![522,6808,-1858,-1773,7433,7252,-3881])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,11,12,13,14,15,16,17,18,20,56,57,58,65,70,80]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

theorem check101_1 :
    Thirteen.Loss.Test (select ledger ![82]) witness101 := by
  decide +kernel

def rows101_1 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_1

def face101 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows101_0 rows101_1) 6045847087585168971004028 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![5177,2372,-464,4845,7392,5395,-510]), (1,![6713,-5714,3975,4540,-5140,890,7637]), (1,![-2446,7427,6813,-7280,-3170,3230,-6215]), (1,![4703,2557,6127,-1698,-2976,7722,1662])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,11,12,13,14,15,16,17,18,20,56,58,65,81,82]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

def face96 : Ticket ledger :=
  PaidTree.finishCover rows96_0 7253592171463892658550908 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![-388,-6588,-2008,5129,-1933,-8185,2485]), (1,![6968,-1,-9149,6228,9270,5711,2792]), (1,![-4053,2790,-3222,-3018,1719,-55,-3502]), (1,![5902,-6984,-1355,5076,-2707,577,8587])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,11,12,13,14,15,16,17,18,56,58,61,65,66,70]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

theorem check99_1 :
    Thirteen.Loss.Test (select ledger ![86]) witness99 := by
  decide +kernel

def rows99_1 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_1

def face99 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows99_0 rows99_1) 77372546393552406253664381 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![-4177,116,-7377,1056,8558,-2929,-2562]), (1,![50,-6545,609,5013,-4519,-8748,2222]), (1,![-9044,4721,-740,-8565,-2323,-3847,-7148]), (1,![-856,-5901,-6681,595,-950,-255,6113])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,11,12,13,14,15,16,17,18,24,58,61,65,70,82]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 4836923357640766911936636 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-2792,-102,1187,-2522,-3344,-2566,-1552]), (1,![6673,-8288,9000,6629,-5647,-2341,8965]), (1,![-6002,-4364,-484,-264,-5269,-9372,-2227]), (1,![3407,-3494,-4161,7041,5397,240,3496])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,10,11,12,13,14,15,16,17,18,56,57,65,66,81]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 2417962535866482721029241 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![-1630,4244,5411,-4011,-3236,-790,-5795]), (1,![6304,-7,8291,4488,-1829,-332,-343]), (1,![-3654,-7385,1372,1110,-9038,-9930,4037]), (1,![-6649,5235,222,-7905,-2111,-790,-7069])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,9,10,11,12,13,14,15,16,17,18,28,56,57,58,60]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

theorem check103_1 :
    Thirteen.Loss.Test (select ledger ![65,66,70,75,79,80,86,87]) witness103 := by
  decide +kernel

def rows103_1 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_1

def face103 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows103_0 rows103_1) 233966217956703525277269565 (by decide +kernel)

def witness100 : List (Row 7) := [(1,![2332,-9845,-2243,6565,-3944,-5842,6971]), (1,![-5151,608,-6614,-5222,-1487,1110,-6]), (1,![-7891,1456,3323,-3182,-3321,-7982,-7103]), (1,![2392,744,-6335,4413,8436,938,-956])]

theorem check100_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,9,11,12,13,14,15,16,17,18,28,56,58,60,65,70]) witness100 := by
  decide +kernel

def rows100_0 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_0

theorem check100_1 :
    Thirteen.Loss.Test (select ledger ![75,87]) witness100 := by
  decide +kernel

def rows100_1 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_1

def face100 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows100_0 rows100_1) 154781502840853831419951740 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![-8920,-869,-3571,-4697,-4188,-7571,-4073]), (1,![-1990,4315,-357,-7213,-2013,5655,-649]), (1,![3976,-6865,3504,4529,-8422,-2978,6023]), (1,![794,-5784,-8649,2322,2726,1337,6831])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,10,11,12,13,14,15,16,17,18,57,58,65,70,87]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 154743722828126963420888188 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![-39,-2903,2092,5729,1132,-6939,-2492]), (1,![-4782,3592,4802,-5854,-6183,-2385,-5713]), (1,![2996,8456,5320,-1209,7592,6040,-5208]), (1,![-8253,2668,-6649,-5604,1680,-3105,-5830])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,21,35,65]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

def face106 : Ticket ledger :=
  PaidTree.finishCover rows106_0 36893488181781462780 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![-4983,-2842,-5609,-851,585,-6151,-262]), (1,![-6599,4690,-6783,-5092,3897,729,-5023]), (1,![4480,41,-4203,5767,9126,7500,3259]), (1,![3375,-8316,-2152,6301,809,-2196,7973])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,7,9,10,11,12,13,14,15,16,17,18,20,22,39,41,45,50]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

theorem check109_1 :
    Thirteen.Loss.Test (select ledger ![51,62]) witness109 := by
  decide +kernel

def rows109_1 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_1

def face109 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows109_0 rows109_1) 4615101651304840913 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![8805,-7943,4436,8015,2530,2679,9427]), (1,![-646,-2551,-3507,2593,4313,-2007,330]), (1,![673,-4810,6215,-5261,-8115,-9328,-271]), (1,![4644,-2381,5419,1150,-3018,201,2742])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,9,10,11,12,13,14,15,16,17,18,20,41,47,50,51,62]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

def face110 : Ticket ledger :=
  PaidTree.finishCover rows110_0 4615206654661099089 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![888,6411,6338,-7967,-3173,-491,-6114]), (1,![-5153,6249,-5187,-4231,7155,999,-7260]), (1,![6905,1768,-1036,1088,6043,9331,2584]), (1,![4993,4085,5641,-4170,-1481,3415,-1786])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,11,12,13,14,15,16,17,18,19,30,31]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

theorem check111_1 :
    Thirteen.Loss.Test (select ledger ![47,88]) witness111 := by
  decide +kernel

def rows111_1 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_1

def face111 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows111_0 rows111_1) 309485009821485809435408895 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![2185,7860,2290,-6367,-754,982,-6577]), (1,![7320,-5788,7329,3940,-3315,2994,7451]), (1,![-729,-1480,5927,-6088,-8950,-6792,53]), (1,![6409,1578,2423,2614,2879,6625,1091])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,8,11,12,13,14,15,16,17,18,19,20,31,47,88]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

def face112 : Ticket ledger :=
  PaidTree.finishCover rows112_0 309485009821485808362715611 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint162
