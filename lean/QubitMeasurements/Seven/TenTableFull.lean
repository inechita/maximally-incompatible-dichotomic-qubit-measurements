import QubitMeasurements.Seven.TenTableTest0
import QubitMeasurements.Seven.TenTableTest2
import QubitMeasurements.Seven.TenTableTest12
import QubitMeasurements.Seven.TenTableTest22
import QubitMeasurements.Seven.TenTableTest32
import QubitMeasurements.Seven.TenTableTest42
import QubitMeasurements.Seven.TenTableTest52
import QubitMeasurements.Seven.TenTableTest62
import QubitMeasurements.Seven.TenTableTest72

namespace QubitSettings.Seven.Census.Deletion.Ten.Tensor.Traversal
open Hexagon.Joint.FlowCube
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

theorem checked : top.valid = true :=
  (merge (u:=top) (by decide +kernel)
    (merge (u:=top.left) (by decide +kernel)
    (merge (u:=top.left.left) (by decide +kernel)
    (merge (u:=top.left.left.left) (by decide +kernel)
    (merge (u:=top.left.left.left.left) (by decide +kernel)
    cut5
    cut20)
    (merge (u:=top.left.left.left.right) (by decide +kernel)
    (merge (u:=top.left.left.left.right.left) (by decide +kernel)
    cut41
    cut58)
    (merge (u:=top.left.left.left.right.right) (by decide +kernel)
    cut82
    (merge (u:=top.left.left.left.right.right.right) (by decide +kernel)
    (merge (u:=top.left.left.left.right.right.right.left) (by decide +kernel)
    cut105
    cut126)
    (merge (u:=top.left.left.left.right.right.right.right) (by decide +kernel)
    (merge (u:=top.left.left.left.right.right.right.right.left) (by decide +kernel)
    (merge (u:=top.left.left.left.right.right.right.right.left.left) (by decide +kernel)
    cut162
    (merge (u:=top.left.left.left.right.right.right.right.left.left.right) (by decide +kernel)
    cut176
    cut195))
    (merge (u:=top.left.left.left.right.right.right.right.left.right) (by decide +kernel)
    cut231
    cut272))
    cut289)))))
    (merge (u:=top.left.left.right) (by decide +kernel)
    (merge (u:=top.left.left.right.left) (by decide +kernel)
    cut354
    (merge (u:=top.left.left.right.left.right) (by decide +kernel)
    (merge (u:=top.left.left.right.left.right.left) (by decide +kernel)
    cut375
    (merge (u:=top.left.left.right.left.right.left.right) (by decide +kernel)
    (merge (u:=top.left.left.right.left.right.left.right.left) (by decide +kernel)
    cut394
    cut395)
    (merge (u:=top.left.left.right.left.right.left.right.right) (by decide +kernel)
    cut425
    cut426)))
    (merge (u:=top.left.left.right.left.right.right) (by decide +kernel)
    cut462
    (merge (u:=top.left.left.right.left.right.right.right) (by decide +kernel)
    cut484
    cut531))))
    (merge (u:=top.left.left.right.right) (by decide +kernel)
    (merge (u:=top.left.left.right.right.left) (by decide +kernel)
    cut554
    cut591)
    (merge (u:=top.left.left.right.right.right) (by decide +kernel)
    (merge (u:=top.left.left.right.right.right.left) (by decide +kernel)
    (merge (u:=top.left.left.right.right.right.left.left) (by decide +kernel)
    (merge (u:=top.left.left.right.right.right.left.left.left) (by decide +kernel)
    (merge (u:=top.left.left.right.right.right.left.left.left.left) (by decide +kernel)
    cut601
    cut618)
    cut653)
    cut694)
    cut735)
    cut736))))
    (merge (u:=top.left.right) (by decide +kernel)
    (merge (u:=top.left.right.left) (by decide +kernel)
    (merge (u:=top.left.right.left.left) (by decide +kernel)
    (merge (u:=top.left.right.left.left.left) (by decide +kernel)
    (merge (u:=top.left.right.left.left.left.left) (by decide +kernel)
    (merge (u:=top.left.right.left.left.left.left.left) (by decide +kernel)
    cut743
    cut752)
    cut779)
    cut780)
    cut801)
    cut814)
    cut835))
    (merge (u:=top.right) (by decide +kernel)
    (merge (u:=top.right.left) (by decide +kernel)
    (merge (u:=top.right.left.left) (by decide +kernel)
    (merge (u:=top.right.left.left.left) (by decide +kernel)
    (merge (u:=top.right.left.left.left.left) (by decide +kernel)
    (merge (u:=top.right.left.left.left.left.left) (by decide +kernel)
    cut876
    (merge (u:=top.right.left.left.left.left.left.right) (by decide +kernel)
    cut888
    cut899))
    (merge (u:=top.right.left.left.left.left.right) (by decide +kernel)
    (merge (u:=top.right.left.left.left.left.right.left) (by decide +kernel)
    cut932
    (merge (u:=top.right.left.left.left.left.right.left.right) (by decide +kernel)
    (merge (u:=top.right.left.left.left.left.right.left.right.left) (by decide +kernel)
    cut935
    (merge (u:=top.right.left.left.left.left.right.left.right.left.right) (by decide +kernel)
    cut951
    cut960))
    cut1003))
    cut1026))
    (merge (u:=top.right.left.left.left.right) (by decide +kernel)
    (merge (u:=top.right.left.left.left.right.left) (by decide +kernel)
    (merge (u:=top.right.left.left.left.right.left.left) (by decide +kernel)
    (merge (u:=top.right.left.left.left.right.left.left.left) (by decide +kernel)
    cut1065
    (merge (u:=top.right.left.left.left.right.left.left.left.right) (by decide +kernel)
    cut1081
    (merge (u:=top.right.left.left.left.right.left.left.left.right.right) (by decide +kernel)
    (merge (u:=top.right.left.left.left.right.left.left.left.right.right.left) (by decide +kernel)
    cut1120
    (merge (u:=top.right.left.left.left.right.left.left.left.right.right.left.right) (by decide +kernel)
    cut1122
    cut1139))
    cut1168)))
    cut1219)
    (merge (u:=top.right.left.left.left.right.left.right) (by decide +kernel)
    (merge (u:=top.right.left.left.left.right.left.right.left) (by decide +kernel)
    (merge (u:=top.right.left.left.left.right.left.right.left.left) (by decide +kernel)
    cut1253
    cut1270)
    (merge (u:=top.right.left.left.left.right.left.right.left.right) (by decide +kernel)
    cut1308
    cut1361))
    cut1372))
    (merge (u:=top.right.left.left.left.right.right) (by decide +kernel)
    (merge (u:=top.right.left.left.left.right.right.left) (by decide +kernel)
    (merge (u:=top.right.left.left.left.right.right.left.left) (by decide +kernel)
    (merge (u:=top.right.left.left.left.right.right.left.left.left) (by decide +kernel)
    (merge (u:=top.right.left.left.left.right.right.left.left.left.left) (by decide +kernel)
    cut1378
    cut1415)
    cut1428)
    cut1469)
    cut1470)
    cut1471)))
    (merge (u:=top.right.left.left.right) (by decide +kernel)
    (merge (u:=top.right.left.left.right.left) (by decide +kernel)
    (merge (u:=top.right.left.left.right.left.left) (by decide +kernel)
    (merge (u:=top.right.left.left.right.left.left.left) (by decide +kernel)
    cut1476
    (merge (u:=top.right.left.left.right.left.left.left.right) (by decide +kernel)
    cut1490
    cut1505))
    (merge (u:=top.right.left.left.right.left.left.right) (by decide +kernel)
    cut1537
    cut1564))
    cut1605)
    cut1620))
    cut1659)
    cut1670))

theorem certified : Plan.Residual := uniform checked

end QubitSettings.Seven.Census.Deletion.Ten.Tensor.Traversal
