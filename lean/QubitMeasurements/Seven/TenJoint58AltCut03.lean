import QubitMeasurements.Seven.TenJoint58AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness344 : List (Row 7) := [(1,![6873,1396,-366,-5805,-6834,-5007,9494]), (1,![-600,5318,-6794,1372,-1038,6559,-2863]), (1,![-4665,-7968,1966,-5338,7224,-4251,-766]), (1,![5534,2504,7058,5992,-103,3718,-1030])]

theorem check344_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,77,79,81,92,103,104,106,108,110,115]) witness344 := by
  decide +kernel

def rows344_0 : PaidTree.Certified ledger witness344 :=
  PaidTree.certify check344_0

def face344 : Ticket ledger :=
  PaidTree.finishCover rows344_0 43272525844381094665295534980333568 (by decide +kernel)

def witness345 : List (Row 7) := [(1,![-906,2609,3187,9411,-19,4005,-5750]), (1,![5010,8257,-4442,1752,-9564,1564,4314]), (1,![2323,4993,-1921,2887,2306,8928,-4289]), (1,![8286,-265,8148,-91,-1785,-1333,5469])]

theorem check345_0 :
    Thirteen.Loss.Test (select ledger ![74,75,77,79,81,88,92,104,106,107,110]) witness345 := by
  decide +kernel

def rows345_0 : PaidTree.Certified ledger witness345 :=
  PaidTree.certify check345_0

def face345 : Ticket ledger :=
  PaidTree.finishCover rows345_0 1561750803956444259792943996469248 (by decide +kernel)

def witness346 : List (Row 7) := [(1,![2890,-4799,8948,-386,5400,-59,415]), (1,![-2864,-6517,-1463,-9509,3362,-5977,3195]), (1,![-9119,-4797,-1109,3045,6776,513,-8422]), (1,![-521,-3386,4067,379,-3687,-7999,4322])]

theorem check346_0 :
    Thirteen.Loss.Test (select ledger ![74,75,77,79,81,83,88,92,106,107,110]) witness346 := by
  decide +kernel

def rows346_0 : PaidTree.Certified ledger witness346 :=
  PaidTree.certify check346_0

def face346 : Ticket ledger :=
  PaidTree.finishCover rows346_0 1541468404024199146286030142832640 (by decide +kernel)

def witness347 : List (Row 7) := [(1,![3861,-5284,3669,-9201,1883,-4074,7258]), (1,![2387,-3270,9187,3095,501,-1949,1291]), (1,![-8882,-7577,-166,486,3435,-5744,-3932]), (1,![695,-1987,1442,-2343,9186,6825,-5493])]

theorem check347_0 :
    Thirteen.Loss.Test (select ledger ![74,75,77,78,79,81,83,85,92,107,110]) witness347 := by
  decide +kernel

def rows347_0 : PaidTree.Certified ledger witness347 :=
  PaidTree.certify check347_0

def face347 : Ticket ledger :=
  PaidTree.finishCover rows347_0 1460338495112440325816963297181696 (by decide +kernel)

def witness348 : List (Row 7) := [(1,![424,-1895,2915,1513,3964,1321,-2741]), (1,![1232,5654,-3996,224,-2571,3447,137]), (1,![-7738,-256,-5811,199,-8501,-7797,2751]), (1,![-6197,8022,-6462,9879,-2322,5056,-9213])]

theorem check348_0 :
    Thirteen.Loss.Test (select ledger ![74,75,77,78,79,85,88,92,104,107,110]) witness348 := by
  decide +kernel

def rows348_0 : PaidTree.Certified ledger witness348 :=
  PaidTree.certify check348_0

def face348 : Ticket ledger :=
  PaidTree.finishCover rows348_0 1480621202111843621439687526187008 (by decide +kernel)

def witness349 : List (Row 7) := [(1,![-768,-1419,6592,5947,251,-553,-2655]), (1,![-3830,1974,-6386,157,-5310,-3305,1354]), (1,![6783,9502,-1531,5591,-6818,6531,646]), (1,![6222,-1944,3660,-5772,-5024,-6790,9522])]

theorem check349_0 :
    Thirteen.Loss.Test (select ledger ![74,75,77,78,79,81,88,92,104,107,110]) witness349 := by
  decide +kernel

def rows349_0 : PaidTree.Certified ledger witness349 :=
  PaidTree.certify check349_0

def face349 : Ticket ledger :=
  PaidTree.finishCover rows349_0 1480621165844069033000812285001728 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
