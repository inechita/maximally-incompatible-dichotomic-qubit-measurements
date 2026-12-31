import QubitMeasurements.Seven.TenJoint3022Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3022
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness126 : List (Row 7) := [(1,![-5697,-7820,2905,-4917,4914,-4365,-3294]), (1,![4320,-3511,-4564,-126,-6968,-4678,1292]), (1,![-4674,-4265,-8401,7588,-523,4319,-8616]), (1,![-5194,2875,314,4267,5190,6353,-3631])]

theorem check126_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,11,13,14,15,16,17,18,21,49,64]) witness126 := by
  decide +kernel

def rows126_0 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_0

def face126 : Ticket ledger :=
  PaidTree.finishCover rows126_0 18447307023665588734 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![-3976,1265,6179,-1352,6386,1068,248]), (1,![4308,-9218,-3129,-5150,-4254,-4912,-4434]), (1,![-4154,1712,-7184,8070,550,7342,-5109]), (1,![6952,3234,615,-2547,-6386,-4559,7357])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,11,13,14,15,16,17,18,21,49,64,66]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

def face127 : Ticket ledger :=
  PaidTree.finishCover rows127_0 92234283318503795194 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3022
