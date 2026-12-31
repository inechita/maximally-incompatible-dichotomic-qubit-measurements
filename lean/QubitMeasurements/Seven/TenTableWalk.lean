import QubitMeasurements.Seven.TenTensorPilot

namespace QubitSettings.Seven.Census.Deletion.Ten.Tensor.Traversal
open Hexagon.Joint.FlowCube
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

structure Node where
  box : Box
  plan : Plan

def top : Node := ⟨Plan.start, Plan.table⟩

def Node.left (u : Node) : Node :=
  match u.plan with
  | .join j a _ => ⟨(u.box.halve j).1,a⟩
  | _ => u

def Node.right (u : Node) : Node :=
  match u.plan with
  | .join j _ b => ⟨(u.box.halve j).2,b⟩
  | _ => u

def Node.branch (u : Node) : Bool :=
  match u.plan with
  | .join .. => true
  | _ => false

def Node.valid (u : Node) := verify u.box u.plan

theorem merge {u : Node} (g : u.branch = true)
    (hl : u.left.valid = true) (hr : u.right.valid = true) : u.valid = true := by
  rcases u with ⟨box,t⟩
  cases t with
  | cut | pay => contradiction
  | join j a b =>
    unfold Node.valid
    rw [verify,Bool.and_eq_true]
    exact ⟨hl,hr⟩

end QubitSettings.Seven.Census.Deletion.Ten.Tensor.Traversal
