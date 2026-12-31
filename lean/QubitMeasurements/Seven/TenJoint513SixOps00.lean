import QubitMeasurements.Seven.TenJoint513SixCut00
import QubitMeasurements.Seven.TenJoint513SixRule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint513Six
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 16 → Fin 28 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test0 : PaidTree.Plan ledger 16 :=
  (.fork r4 11 2 (.fork r1 7 3 (.fork r0 10 1 (.endCut face18) (.endCut face1)) (.fork r0 10 1 (.endCut face25) (.endCut face3))) (.fork r1 7 3 (.fork r3 11 0 (.fork r0 10 1 (.endCut face18) (.endCut face1)) (.fork r0 10 1 (.endCut face4) (.fork r2 13 11 (.endCut face20) (.endCut face20)))) (.fork r3 11 0 (.endCut face7) (.endCut face7))))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 16 → Fin 28 := ![20,0,1,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test1 : PaidTree.Plan ledger 16 :=
  (.fork r1 7 3 (.fork r3 11 1 (.fork r0 10 2 (.endCut face18) (.endCut face9)) (.fork r0 10 2 (.endCut face4) (.fork r5 14 3 (.endCut face20) (.endCut face20)))) (.endCut face12))

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 16 → Fin 28 := ![20,0,1,2,3,5,6,7,8,9,10,11,12,13,14,15]

def test2 : PaidTree.Plan ledger 16 :=
  (.fork r1 7 4 (.fork r4 11 3 (.fork r0 10 2 (.endCut face18) (.endCut face14)) (.fork r3 11 1 (.fork r0 10 2 (.endCut face18) (.endCut face14)) (.fork r0 10 2 (.endCut face4) (.endCut face20)))) (.fork r4 11 3 (.endCut face16) (.endCut face17)))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 16 → Fin 28 := ![20,0,1,2,3,4,5,6,8,9,10,11,12,13,14,15]

def test3 : PaidTree.Plan ledger 16 :=
  (.fork r4 11 3 (.fork r0 10 2 (.endCut face18) (.endCut face19)) (.fork r3 11 1 (.fork r0 10 2 (.endCut face18) (.endCut face19)) (.fork r0 10 2 (.endCut face4) (.endCut face20))))

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 16 → Fin 28 := ![20,0,1,2,3,4,5,6,7,9,10,11,12,13,14,15]

def test4 : PaidTree.Plan ledger 16 :=
  (.fork r4 11 3 (.fork r0 10 2 (.fork r1 8 4 (.endCut face18) (.endCut face25)) (.fork r1 8 4 (.endCut face22) (.endCut face23))) (.fork r1 8 4 (.fork r3 11 1 (.fork r0 10 2 (.endCut face18) (.endCut face22)) (.fork r0 10 2 (.endCut face4) (.endCut face20))) (.endCut face24)))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 16 → Fin 28 := ![20,0,1,2,3,4,5,6,7,8,9,11,12,13,14,15]

def test5 : PaidTree.Plan ledger 16 :=
  (.fork r4 11 3 (.fork r1 8 4 (.endCut face18) (.endCut face25)) (.fork r1 8 4 (.fork r3 11 1 (.endCut face18) (.endCut face4)) (.endCut face26)))

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 14 → Fin 28 := ![0,1,2,3,4,22,6,7,8,10,11,12,23,15]

def test6 : PaidTree.Plan ledger 14 :=
  (.fork r1 7 3 (.fork r4 10 2 (.fork r0 9 1 (.fork r7 13 1 (.fork r6 13 1 (.endCut face48) (.endCut face48)) (.endCut face48)) (.endCut face28)) (.endCut face29)) (.fork r4 10 2 (.fork r0 9 1 (.endCut face49) (.endCut face31)) (.endCut face32)))

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 14 → Fin 28 := ![20,0,1,3,4,22,6,7,8,10,11,12,23,15]

def test7 : PaidTree.Plan ledger 14 :=
  (.fork r1 7 3 (.endCut face33) (.endCut face34))

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 14 → Fin 28 := ![20,0,1,2,3,22,6,7,8,10,11,12,23,15]

def test8 : PaidTree.Plan ledger 14 :=
  (.fork r1 7 4 (.fork r4 10 3 (.endCut face35) (.endCut face36)) (.fork r4 10 3 (.endCut face37) (.endCut face38)))

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 14 → Fin 28 := ![20,0,1,2,3,4,22,6,8,10,11,12,23,15]

def test9 : PaidTree.Plan ledger 14 :=
  (.fork r4 10 3 (.fork r0 9 2 (.endCut face48) (.endCut face40)) (.endCut face41))

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 14 → Fin 28 := ![20,0,1,2,3,4,22,6,7,10,11,12,23,15]

def test10 : PaidTree.Plan ledger 14 :=
  (.fork r4 10 3 (.fork r0 9 2 (.fork r1 8 4 (.endCut face48) (.endCut face49)) (.fork r1 8 4 (.endCut face44) (.endCut face45))) (.fork r1 8 4 (.endCut face46) (.endCut face47)))

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 14 → Fin 28 := ![20,0,1,2,3,4,22,6,7,8,11,12,23,15]

def test11 : PaidTree.Plan ledger 14 :=
  (.fork r3 10 1 (.fork r1 8 4 (.fork r8 13 4 (.endCut face48) (.endCut face48)) (.endCut face49)) (.fork r1 8 4 (.fork r4 10 3 (.endCut face48) (.endCut face50)) (.fork r4 10 3 (.endCut face49) (.fork r9 11 10 (.endCut face51) (.endCut face49)))))

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint513Six
