import QubitMeasurements.Seven.TenTensorPilot
import QubitMeasurements.Seven.TenTableWalk

namespace QubitSettings.Seven.Census.Deletion.Ten.Tensor.Traversal
open Hexagon.Joint.FlowCube
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

theorem cut5 : top.left.left.left.left.left.valid = true := by decide +kernel

theorem cut20 : top.left.left.left.left.right.valid = true := by decide +kernel

end QubitSettings.Seven.Census.Deletion.Ten.Tensor.Traversal
