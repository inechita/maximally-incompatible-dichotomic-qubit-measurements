import QubitMeasurements.Seven.TenJoint731Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint731
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness104 : List (Row 7) := [(1,![2295,7868,-486,-4431,5559,8917,-2455]), (1,![2485,-5684,-7134,-6927,-670,1964,8745]), (1,![4686,-2378,5550,-285,-6636,-2932,1901]), (1,![-8160,-343,-4249,5682,4959,-2832,-3724])]

theorem check104_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,21,24,46,47]) witness104 := by
  decide +kernel

def rows104_0 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_0

theorem check104_1 :
    Thirteen.Loss.Test (select ledger ![48,50]) witness104 := by
  decide +kernel

def rows104_1 : PaidTree.Certified ledger witness104 :=
  PaidTree.certify check104_1

def face104 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows104_0 rows104_1) 1618481135481343 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![-4993,4041,8379,3196,-3315,-4240,-5364]), (1,![3202,-7364,2910,-2406,-8675,-5022,7972]), (1,![-903,-1218,-1226,6060,3291,-972,-2767]), (1,![-7999,-5285,-4450,6874,-1705,-7472,-48])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,13,14,15,16,17,18,21,24,25,28,47,48]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

theorem check106_1 :
    Thirteen.Loss.Test (select ledger ![50,51]) witness106 := by
  decide +kernel

def rows106_1 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_1

def face106 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows106_0 rows106_1) 3799912506975228 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![6252,-3264,8248,-1146,-6899,-2137,3313]), (1,![-1109,218,-2398,-2306,790,733,671]), (1,![-40,9233,5006,6108,4976,3186,-9254]), (1,![-7724,-2008,1069,7486,-5196,-9205,-1708])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,12,13,14,15,16,17,18,21,25,28,46,48]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

theorem check109_1 :
    Thirteen.Loss.Test (select ledger ![50]) witness109 := by
  decide +kernel

def rows109_1 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_1

def face109 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows109_0 rows109_1) 1477743932339070 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![1194,6532,187,5704,5018,4376,-6713]), (1,![8378,-6192,4960,-4448,-1820,4287,5786]), (1,![148,-3188,7036,4809,-8361,-6654,-1256]), (1,![-5323,-2967,-5083,-4953,-1258,-4264,4457])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,8,9,12,13,14,15,16,17,18,21,46,48]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

def face110 : Ticket ledger :=
  PaidTree.finishCover rows110_0 351843723506551 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![1538,-5941,-1815,-1681,-4820,-3193,5476]), (1,![-4269,6022,-5363,-3073,8491,4642,-2413]), (1,![-8647,-3571,-6056,5455,1290,-8157,-1046]), (1,![2150,-3958,-5590,-7613,-1726,1303,7942])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,10,12,13,14,15,16,17,18,22,24,46]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

theorem check111_1 :
    Thirteen.Loss.Test (select ledger ![47]) witness111 := by
  decide +kernel

def rows111_1 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_1

def face111 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows111_0 rows111_1) 211106254026239 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![-2670,7969,5492,3964,2766,1070,-8779]), (1,![-8346,-105,-4956,-6097,-7229,-6822,2347]), (1,![2608,-5577,6513,2724,-6043,-4584,4075]), (1,![-4049,-2315,-1685,6299,-1885,-5593,-892])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,12,13,14,15,16,17,18,25,47,49,50]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

def face112 : Ticket ledger :=
  PaidTree.finishCover rows112_0 1829587382695806 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![5304,-8429,323,-1105,-5992,-2950,8362]), (1,![7447,577,7203,265,4506,5252,-524]), (1,![-3346,-4429,-5424,-951,-6588,-5529,4477]), (1,![-2280,-2997,4309,9889,-609,-5756,-3120])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,25,47,49]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 703687475591166 (by decide +kernel)

def witness119 : List (Row 7) := [(1,![-4195,5140,4707,1694,130,-1114,-5814]), (1,![-266,-6728,609,-2973,-9962,-6942,8052]), (1,![8029,-1895,7589,2803,168,1718,1100]), (1,![4225,4970,4456,-8967,831,6899,-354])]

theorem check119_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,24,25,28,47]) witness119 := by
  decide +kernel

def rows119_0 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_0

theorem check119_1 :
    Thirteen.Loss.Test (select ledger ![49]) witness119 := by
  decide +kernel

def rows119_1 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_1

def face119 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows119_0 rows119_1) 703687761065980 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint731
