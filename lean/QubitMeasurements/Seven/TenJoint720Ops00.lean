import QubitMeasurements.Seven.TenJoint720Cut00
import QubitMeasurements.Seven.TenJoint720Cut01
import QubitMeasurements.Seven.TenJoint720Cut02
import QubitMeasurements.Seven.TenJoint720Cut03
import QubitMeasurements.Seven.TenJoint720Cut04
import QubitMeasurements.Seven.TenJoint720Cut05
import QubitMeasurements.Seven.TenJoint720Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 15 → Fin 191 := ![20,1,2,3,19,5,6,7,8,9,10,11,12,13,14]

def test0 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 15 → Fin 191 := ![0,1,2,3,19,5,6,7,8,20,10,11,12,13,14]

def test1 : PaidTree.Plan ledger 15 :=
  (.endCut face1)

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 15 → Fin 191 := ![0,1,20,3,19,5,6,7,8,9,10,11,12,13,14]

def test2 : PaidTree.Plan ledger 15 :=
  (.fork r1 2 13 (.endCut face192) (.fork r0 2 12 (.endCut face192) (.endCut face103)))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 15 → Fin 191 := ![0,1,2,3,19,5,6,20,8,9,10,11,12,13,14]

def test3 : PaidTree.Plan ledger 15 :=
  (.fork r1 7 13 (.endCut face205) (.fork r2 7 13 (.endCut face205) (.endCut face6)))

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 15 → Fin 191 := ![0,1,2,3,20,5,6,7,8,9,10,11,12,13,14]

def test4 : PaidTree.Plan ledger 15 :=
  (.fork r1 4 13 (.fork r4 0 13 (.endCut face465) (.fork r3 0 13 (.endCut face465) (.endCut face9))) (.fork r2 4 13 (.endCut face9) (.endCut face203)))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 15 → Fin 191 := ![0,1,2,3,19,5,6,7,8,9,10,11,12,13,14]

theorem node5 : Proves ledger selector5 := by
  refine divide (g := {0,9,2,7,4}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node0 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node1 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node2 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node3 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node4 (by decide +kernel)

def selector6 : Fin 15 → Fin 191 := ![16,1,2,3,15,19,6,7,8,9,10,11,12,13,14]

def test6 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 15 → Fin 191 := ![0,1,2,3,15,19,6,7,8,16,10,11,12,13,14]

def test7 : PaidTree.Plan ledger 15 :=
  (.fork r5 9 1 (.endCut face694) (.endCut face13))

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 15 → Fin 191 := ![0,1,16,3,15,19,6,7,8,9,10,11,12,13,14]

def test8 : PaidTree.Plan ledger 15 :=
  (.fork r5 2 1 (.endCut face209) (.endCut face15))

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 15 → Fin 191 := ![20,1,2,3,16,19,6,7,8,9,10,11,12,18,14]

def test9 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 15 → Fin 191 := ![0,1,2,3,16,19,6,7,8,20,10,11,12,18,14]

def test10 : PaidTree.Plan ledger 15 :=
  (.fork r7 9 13 (.fork r6 4 13 (.endCut face694) (.endCut face515)) (.endCut face515))

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 15 → Fin 191 := ![0,1,20,3,16,19,6,7,8,9,10,11,12,18,14]

def test11 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.fork r7 2 13 (.endCut face209) (.endCut face103)) (.endCut face19))

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 15 → Fin 191 := ![0,1,2,3,16,19,6,20,8,9,10,11,12,18,14]

def test12 : PaidTree.Plan ledger 15 :=
  (.fork r7 7 13 (.fork r6 4 13 (.endCut face29) (.fork r11 4 11 (.endCut face29) (.fork r5 4 1 (.endCut face29) (.fork r10 4 6 (.endCut face29) (.fork r9 4 14 (.endCut face29) (.fork r8 4 12 (.endCut face29) (.endCut face121))))))) (.fork r13 7 11 (.fork r11 4 11 (.endCut face29) (.fork r5 4 1 (.endCut face29) (.fork r10 4 6 (.endCut face29) (.fork r9 4 14 (.endCut face29) (.fork r8 4 12 (.endCut face29) (.endCut face121)))))) (.fork r8 4 12 (.endCut face6) (.fork r9 4 14 (.endCut face6) (.fork r10 4 6 (.endCut face6) (.fork r12 4 8 (.endCut face6) (.fork r5 4 1 (.endCut face6) (.endCut face114))))))))

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 15 → Fin 191 := ![0,1,2,3,16,20,6,7,8,9,10,11,12,18,14]

def test13 : PaidTree.Plan ledger 15 :=
  (.fork r7 5 13 (.endCut face648) (.endCut face28))

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 15 → Fin 191 := ![0,1,2,3,16,19,6,7,8,9,10,11,12,18,14]

theorem node14 : Proves ledger selector14 := by
  refine divide (g := {0,9,2,7,5}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node9 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node10 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node11 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node12 (by decide +kernel)
  · exact take_child (i := 5) (t := 20) node13 (by decide +kernel)

def selector15 : Fin 15 → Fin 191 := ![0,1,2,3,16,19,6,7,8,9,10,11,12,13,14]

def test15 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.proved selector14 node14))

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 15 → Fin 191 := ![0,1,2,3,15,19,6,16,8,9,10,11,12,13,14]

def test16 : PaidTree.Plan ledger 15 :=
  (.fork r5 7 1 (.endCut face29) (.fork r11 7 11 (.endCut face29) (.fork r15 7 13 (.endCut face29) (.fork r10 7 6 (.endCut face29) (.fork r9 7 14 (.endCut face29) (.fork r8 7 12 (.endCut face29) (.fork r14 11 7 (.endCut face121) (.endCut face29))))))))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 15 → Fin 191 := ![0,1,2,3,15,19,6,7,8,9,10,11,12,13,14]

theorem node17 : Proves ledger selector17 := by
  refine divide (g := {0,9,2,4,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node6 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node7 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node8 (by decide +kernel)
  · exact take_child (i := 4) (t := 16) node15 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node16 (by decide +kernel)

def selector18 : Fin 15 → Fin 191 := ![16,1,2,15,4,5,6,7,8,9,10,11,12,13,14]

def test18 : PaidTree.Plan ledger 15 :=
  (.fork r5 0 1 (.endCut face402) (.fork r17 0 4 (.endCut face402) (.endCut face32)))

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 15 → Fin 191 := ![0,1,2,16,4,5,6,7,8,9,10,11,12,13,14]

def test19 : PaidTree.Plan ledger 15 :=
  (.fork r11 3 11 (.endCut face33) (.fork r5 3 1 (.endCut face443) (.fork r8 3 12 (.endCut face443) (.fork r15 3 13 (.endCut face490) (.fork r9 3 14 (.endCut face490) (.fork r17 3 4 (.endCut face490) (.endCut face34)))))))

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 15 → Fin 191 := ![0,1,2,15,4,5,6,7,8,16,10,11,12,13,14]

def test20 : PaidTree.Plan ledger 15 :=
  (.fork r11 9 11 (.endCut face38) (.fork r5 9 1 (.endCut face38) (.fork r21 9 11 (.endCut face38) (.fork r20 1 13 (.fork r17 9 4 (.endCut face38) (.fork r15 9 13 (.endCut face38) (.endCut face371))) (.fork r19 1 12 (.fork r8 9 12 (.endCut face38) (.fork r9 9 14 (.endCut face38) (.endCut face42))) (.fork r18 1 14 (.fork r9 9 14 (.endCut face38) (.endCut face42)) (.endCut face42)))))))

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 15 → Fin 191 := ![0,1,2,15,4,5,6,16,8,9,10,11,12,13,14]

def test21 : PaidTree.Plan ledger 15 :=
  (.fork r11 7 11 (.endCut face537) (.fork r12 7 8 (.endCut face537) (.fork r5 7 1 (.endCut face537) (.fork r21 7 11 (.endCut face537) (.fork r8 7 12 (.endCut face537) (.fork r15 7 13 (.endCut face537) (.fork r9 7 14 (.endCut face537) (.fork r23 1 10 (.fork r22 7 10 (.endCut face537) (.endCut face45)) (.endCut face45)))))))))

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 15 → Fin 191 := ![0,1,16,15,4,5,6,7,8,9,10,11,12,13,14]

def test22 : PaidTree.Plan ledger 15 :=
  (.fork r12 2 8 (.endCut face384) (.fork r26 5 3 (.fork r5 2 1 (.endCut face384) (.endCut face48)) (.fork r25 4 2 (.fork r15 2 13 (.endCut face384) (.fork r24 4 11 (.fork r8 2 12 (.endCut face384) (.fork r11 2 11 (.endCut face384) (.fork r5 2 1 (.endCut face384) (.endCut face51)))) (.fork r8 2 12 (.endCut face384) (.fork r5 2 1 (.endCut face384) (.endCut face51))))) (.endCut face384))))

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 15 → Fin 191 := ![0,1,2,15,4,5,6,7,8,9,10,11,12,13,14]

theorem node23 : Proves ledger selector23 := by
  refine divide (g := {0,3,9,7,2}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node18 (by decide +kernel)
  · exact take_child (i := 3) (t := 16) node19 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node20 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node21 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node22 (by decide +kernel)

def selector24 : Fin 15 → Fin 191 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def test24 : PaidTree.Plan ledger 15 :=
  (.fork r27 4 3 (.fork r16 4 5 (.proved selector5 node5) (.proved selector17 node17)) (.proved selector23 node23))

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 15 → Fin 191 := ![0,1,2,42,4,47,6,7,8,9,10,11,12,13,14]

def test25 : PaidTree.Plan ledger 15 :=
  (.endCut face341)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 15 → Fin 191 := ![0,1,47,42,4,43,6,7,8,9,10,11,12,13,14]

def test26 : PaidTree.Plan ledger 15 :=
  (.endCut face342)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 15 → Fin 191 := ![47,1,2,42,4,43,6,7,8,9,10,11,12,13,14]

def test27 : PaidTree.Plan ledger 15 :=
  (.endCut face343)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 15 → Fin 191 := ![0,1,2,42,4,43,6,47,8,9,10,11,12,13,14]

def test28 : PaidTree.Plan ledger 15 :=
  (.endCut face355)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 15 → Fin 191 := ![0,1,2,42,4,43,6,7,8,47,10,11,12,13,14]

def test29 : PaidTree.Plan ledger 15 :=
  (.endCut face695)

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 15 → Fin 191 := ![0,1,44,42,4,43,6,7,47,9,10,11,12,13,14]

def test30 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 15 → Fin 191 := ![44,1,2,42,4,43,6,7,47,9,10,11,12,13,14]

def test31 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 15 → Fin 191 := ![0,1,2,42,4,44,6,7,47,9,10,11,12,13,14]

def test32 : PaidTree.Plan ledger 15 :=
  (.endCut face341)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 15 → Fin 191 := ![0,1,2,42,4,43,6,44,47,9,10,11,12,13,14]

def test33 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 15 → Fin 191 := ![0,1,2,42,4,43,6,7,47,9,10,11,12,13,14]

theorem node34 : Proves ledger selector34 := by
  refine divide (g := {2,0,5,7}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 44) node30 (by decide +kernel)
  · exact take_child (i := 0) (t := 44) node31 (by decide +kernel)
  · exact take_child (i := 5) (t := 44) node32 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node33 (by decide +kernel)

def selector35 : Fin 15 → Fin 191 := ![0,47,44,42,4,43,6,7,8,9,10,11,12,13,14]

def test35 : PaidTree.Plan ledger 15 :=
  (.endCut face342)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 15 → Fin 191 := ![44,47,2,42,4,43,6,7,8,9,10,11,12,13,14]

def test36 : PaidTree.Plan ledger 15 :=
  (.endCut face396)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 15 → Fin 191 := ![0,47,2,42,4,44,6,7,8,9,10,11,12,13,14]

def test37 : PaidTree.Plan ledger 15 :=
  (.endCut face341)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 15 → Fin 191 := ![0,47,2,42,4,43,6,44,8,9,10,11,12,13,14]

def test38 : PaidTree.Plan ledger 15 :=
  (.endCut face397)

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 15 → Fin 191 := ![0,47,2,42,4,43,6,7,8,9,10,11,12,13,14]

theorem node39 : Proves ledger selector39 := by
  refine divide (g := {2,0,5,7}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 44) node35 (by decide +kernel)
  · exact take_child (i := 0) (t := 44) node36 (by decide +kernel)
  · exact take_child (i := 5) (t := 44) node37 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node38 (by decide +kernel)

def selector40 : Fin 15 → Fin 191 := ![0,1,2,42,4,43,6,7,8,9,10,11,12,13,14]

theorem node40 : Proves ledger selector40 := by
  refine divide (g := {5,2,0,7,9,8,1}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 47) node25 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node26 (by decide +kernel)
  · exact take_child (i := 0) (t := 47) node27 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node28 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node29 (by decide +kernel)
  · exact take_child (i := 8) (t := 47) node34 (by decide +kernel)
  · exact take_child (i := 1) (t := 47) node39 (by decide +kernel)

def selector41 : Fin 15 → Fin 191 := ![49,1,2,48,4,5,6,7,8,9,10,11,12,13,14]

def test41 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 15 → Fin 191 := ![0,1,2,48,4,5,6,7,8,49,10,11,12,13,14]

def test42 : PaidTree.Plan ledger 15 :=
  (.endCut face64)

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 15 → Fin 191 := ![0,1,2,48,4,5,6,49,8,9,10,11,12,13,14]

def test43 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 15 → Fin 191 := ![0,1,49,48,4,5,6,7,8,9,10,11,12,13,14]

def test44 : PaidTree.Plan ledger 15 :=
  (.fork r29 2 1 (.endCut face384) (.fork r28 2 11 (.endCut face384) (.endCut face68)))

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 15 → Fin 191 := ![0,1,2,49,4,5,6,7,8,9,10,11,12,13,14]

def test45 : PaidTree.Plan ledger 15 :=
  (.fork r28 3 11 (.endCut face33) (.fork r30 3 12 (.endCut face443) (.endCut face490)))

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 15 → Fin 191 := ![0,1,2,48,4,5,6,7,8,9,10,11,12,13,14]

theorem node46 : Proves ledger selector46 := by
  refine divide (g := {0,9,7,2,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node41 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node42 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node43 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node44 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node45 (by decide +kernel)

def selector47 : Fin 15 → Fin 191 := ![45,1,2,43,4,48,6,7,8,9,10,11,12,13,14]

def test47 : PaidTree.Plan ledger 15 :=
  (.endCut face71)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 15 → Fin 191 := ![0,1,2,43,4,48,6,7,8,45,10,11,12,13,14]

def test48 : PaidTree.Plan ledger 15 :=
  (.endCut face72)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 15 → Fin 191 := ![49,1,2,45,4,48,6,7,8,9,10,11,12,13,14]

def test49 : PaidTree.Plan ledger 15 :=
  (.endCut face73)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 15 → Fin 191 := ![0,1,2,45,4,48,6,7,8,49,10,11,12,13,14]

def test50 : PaidTree.Plan ledger 15 :=
  (.fork r28 9 11 (.endCut face72) (.endCut face74))

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 15 → Fin 191 := ![0,1,2,45,4,48,6,49,8,9,10,11,12,13,14]

def test51 : PaidTree.Plan ledger 15 :=
  (.fork r28 7 11 (.endCut face75) (.fork r31 3 1 (.endCut face65) (.endCut face401)))

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 15 → Fin 191 := ![0,1,49,45,4,48,6,7,8,9,10,11,12,13,14]

def test52 : PaidTree.Plan ledger 15 :=
  (.fork r33 3 5 (.fork r29 2 1 (.endCut face78) (.fork r28 2 11 (.endCut face403) (.endCut face403))) (.fork r32 5 1 (.fork r28 2 11 (.endCut face341) (.endCut face81)) (.endCut face403)))

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 15 → Fin 191 := ![0,1,2,45,4,49,6,7,8,9,10,11,12,13,14]

def test53 : PaidTree.Plan ledger 15 :=
  (.fork r28 5 11 (.endCut face341) (.fork r34 5 14 (.endCut face341) (.fork r30 5 12 (.endCut face341) (.endCut face84))))

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 15 → Fin 191 := ![0,1,2,45,4,48,6,7,8,9,10,11,12,13,14]

theorem node54 : Proves ledger selector54 := by
  refine divide (g := {0,9,7,2,5}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node49 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node50 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node51 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node52 (by decide +kernel)
  · exact take_child (i := 5) (t := 49) node53 (by decide +kernel)

def selector55 : Fin 15 → Fin 191 := ![0,1,2,43,4,48,6,45,8,9,10,11,12,13,14]

def test55 : PaidTree.Plan ledger 15 :=
  (.endCut face75)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 15 → Fin 191 := ![0,1,45,43,4,48,6,7,8,9,10,11,12,13,14]

def test56 : PaidTree.Plan ledger 15 :=
  (.fork r31 2 1 (.endCut face384) (.endCut face403))

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 15 → Fin 191 := ![0,1,2,43,4,48,6,7,8,9,10,11,12,13,14]

theorem node57 : Proves ledger selector57 := by
  refine divide (g := {0,9,3,7,2}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node47 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node48 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node54 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node55 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node56 (by decide +kernel)

def selector58 : Fin 15 → Fin 191 := ![0,1,2,42,4,5,6,7,8,9,10,11,12,13,14]

def test58 : PaidTree.Plan ledger 15 :=
  (.fork r36 5 3 (.proved selector40 node40) (.fork r35 3 5 (.proved selector46 node46) (.proved selector57 node57)))

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 15 → Fin 191 := ![0,1,2,42,3,16,47,7,8,9,10,11,12,13,14]

def test59 : PaidTree.Plan ledger 15 :=
  (.endCut face27)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 15 → Fin 191 := ![0,1,47,42,3,16,43,7,8,9,10,11,12,13,14]

def test60 : PaidTree.Plan ledger 15 :=
  (.endCut face87)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 15 → Fin 191 := ![47,1,2,42,3,16,43,7,8,9,10,11,12,13,14]

def test61 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 15 → Fin 191 := ![0,1,2,42,3,16,43,7,8,47,10,11,12,13,14]

def test62 : PaidTree.Plan ledger 15 :=
  (.fork r5 5 1 (.endCut face89) (.endCut face90))

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 15 → Fin 191 := ![0,1,2,42,3,16,43,47,8,9,10,11,12,13,14]

def test63 : PaidTree.Plan ledger 15 :=
  (.fork r37 8 5 (.endCut face93) (.endCut face92))

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 15 → Fin 191 := ![0,1,2,42,3,16,43,7,47,9,10,11,12,13,14]

def test64 : PaidTree.Plan ledger 15 :=
  (.endCut face93)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 15 → Fin 191 := ![0,47,72,42,3,16,43,7,8,9,10,11,12,13,14]

def test65 : PaidTree.Plan ledger 15 :=
  (.endCut face87)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 15 → Fin 191 := ![72,47,2,42,3,16,43,7,8,9,10,11,12,13,14]

def test66 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 15 → Fin 191 := ![0,47,2,42,3,16,72,7,8,9,10,11,12,13,14]

def test67 : PaidTree.Plan ledger 15 :=
  (.endCut face571)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 15 → Fin 191 := ![0,47,2,42,3,16,43,7,8,72,10,11,12,13,14]

def test68 : PaidTree.Plan ledger 15 :=
  (.endCut face90)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 15 → Fin 191 := ![0,47,2,42,3,16,43,72,8,9,10,11,12,13,14]

def test69 : PaidTree.Plan ledger 15 :=
  (.endCut face94)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 15 → Fin 191 := ![0,47,2,42,3,16,43,7,72,9,10,11,12,13,14]

def test70 : PaidTree.Plan ledger 15 :=
  (.endCut face93)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 15 → Fin 191 := ![0,47,2,42,3,16,43,7,8,9,10,11,12,13,14]

theorem node71 : Proves ledger selector71 := by
  refine divide (g := {2,0,6,9,7,8}) (t := 72) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 72) node65 (by decide +kernel)
  · exact take_child (i := 0) (t := 72) node66 (by decide +kernel)
  · exact take_child (i := 6) (t := 72) node67 (by decide +kernel)
  · exact take_child (i := 9) (t := 72) node68 (by decide +kernel)
  · exact take_child (i := 7) (t := 72) node69 (by decide +kernel)
  · exact take_child (i := 8) (t := 72) node70 (by decide +kernel)

def selector72 : Fin 15 → Fin 191 := ![0,1,2,42,3,16,43,7,8,9,10,11,12,13,14]

theorem node72 : Proves ledger selector72 := by
  refine divide (g := {6,2,0,9,7,8,1}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 47) node59 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node60 (by decide +kernel)
  · exact take_child (i := 0) (t := 47) node61 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node62 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node63 (by decide +kernel)
  · exact take_child (i := 8) (t := 47) node64 (by decide +kernel)
  · exact take_child (i := 1) (t := 47) node71 (by decide +kernel)

def selector73 : Fin 15 → Fin 191 := ![0,1,16,42,3,15,43,7,8,9,10,11,12,13,14]

def test73 : PaidTree.Plan ledger 15 :=
  (.endCut face87)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 15 → Fin 191 := ![16,1,2,42,3,15,43,7,8,9,10,11,12,13,14]

def test74 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 15 → Fin 191 := ![0,1,2,42,3,15,43,7,8,16,10,11,12,13,14]

def test75 : PaidTree.Plan ledger 15 :=
  (.fork r12 9 8 (.endCut face89) (.endCut face578))

theorem node75 : Proves ledger selector75 :=
  PaidTree.accepted (P := test75) (by decide +kernel)

def selector76 : Fin 15 → Fin 191 := ![0,1,2,42,3,15,43,16,8,9,10,11,12,13,14]

def test76 : PaidTree.Plan ledger 15 :=
  (.fork r12 7 8 (.endCut face92) (.endCut face96))

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 15 → Fin 191 := ![0,1,2,42,3,15,43,7,8,9,10,11,12,13,14]

theorem node77 : Proves ledger selector77 := by
  refine divide (g := {5,2,0,9,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 16) node72 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node73 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node74 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node75 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node76 (by decide +kernel)

def selector78 : Fin 15 → Fin 191 := ![16,1,2,79,3,15,19,7,8,9,10,11,12,13,14]

def test78 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 15 → Fin 191 := ![0,1,2,79,3,15,19,7,8,16,10,11,12,13,14]

def test79 : PaidTree.Plan ledger 15 :=
  (.fork r5 9 1 (.endCut face694) (.endCut face13))

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 15 → Fin 191 := ![0,1,16,79,3,15,19,7,8,9,10,11,12,13,14]

def test80 : PaidTree.Plan ledger 15 :=
  (.fork r12 2 8 (.endCut face192) (.endCut face101))

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 15 → Fin 191 := ![20,1,2,79,3,16,19,7,8,9,10,11,12,26,14]

def test81 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 15 → Fin 191 := ![0,1,2,79,3,16,19,7,8,20,10,11,12,26,14]

def test82 : PaidTree.Plan ledger 15 :=
  (.endCut face515)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 15 → Fin 191 := ![0,1,20,79,3,16,19,7,8,9,10,11,12,26,14]

def test83 : PaidTree.Plan ledger 15 :=
  (.fork r8 5 12 (.endCut face103) (.fork r5 5 1 (.endCut face103) (.endCut face19)))

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 15 → Fin 191 := ![0,1,2,79,3,16,20,7,8,9,10,11,12,26,14]

def test84 : PaidTree.Plan ledger 15 :=
  (.fork r41 6 13 (.fork r40 5 13 (.fork r39 0 13 (.endCut face465) (.fork r38 2 13 (.endCut face192) (.endCut face505))) (.fork r11 5 11 (.endCut face505) (.endCut face627))) (.fork r13 6 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.fork r5 5 1 (.endCut face109) (.endCut face167))))

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 15 → Fin 191 := ![0,1,2,79,3,16,19,20,8,9,10,11,12,26,14]

def test85 : PaidTree.Plan ledger 15 :=
  (.fork r46 11 7 (.fork r5 5 1 (.fork r41 7 13 (.endCut face29) (.endCut face6)) (.fork r9 5 14 (.fork r41 7 13 (.endCut face29) (.endCut face6)) (.fork r41 7 13 (.fork r8 5 12 (.endCut face29) (.endCut face121)) (.fork r0 7 12 (.fork r8 5 12 (.endCut face29) (.endCut face121)) (.endCut face114))))) (.fork r11 5 11 (.endCut face29) (.fork r45 5 6 (.fork r42 5 12 (.endCut face29) (.endCut face116)) (.fork r44 4 6 (.fork r43 6 14 (.endCut face117) (.fork r5 5 1 (.endCut face118) (.endCut face187))) (.endCut face117)))))

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 15 → Fin 191 := ![0,1,2,79,3,16,19,7,8,9,10,11,12,26,14]

theorem node86 : Proves ledger selector86 := by
  refine divide (g := {0,9,2,6,7}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node81 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node82 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node83 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node84 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node85 (by decide +kernel)

def selector87 : Fin 15 → Fin 191 := ![0,1,2,79,3,16,19,7,8,9,10,11,12,13,14]

def test87 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.fork r3 0 13 (.endCut face465) (.proved selector86 node86)))

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 15 → Fin 191 := ![0,1,2,79,3,15,19,16,8,9,10,11,12,13,14]

def test88 : PaidTree.Plan ledger 15 :=
  (.fork r47 1 7 (.fork r15 7 13 (.endCut face29) (.fork r11 7 11 (.endCut face29) (.fork r9 7 14 (.endCut face29) (.fork r8 7 12 (.endCut face29) (.endCut face121))))) (.endCut face29))

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 15 → Fin 191 := ![0,1,2,79,3,15,19,7,8,9,10,11,12,13,14]

theorem node89 : Proves ledger selector89 := by
  refine divide (g := {0,9,2,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node78 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node79 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node80 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node87 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node88 (by decide +kernel)

def selector90 : Fin 15 → Fin 191 := ![56,1,2,48,79,15,19,7,8,9,10,11,12,13,14]

def test90 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 15 → Fin 191 := ![49,1,2,48,79,56,19,7,8,9,10,11,12,18,14]

def test91 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 15 → Fin 191 := ![0,1,2,48,79,56,19,7,8,49,10,11,12,18,14]

def test92 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 15 → Fin 191 := ![0,1,49,48,79,56,19,7,8,9,10,11,12,18,14]

def test93 : PaidTree.Plan ledger 15 :=
  (.fork r30 2 12 (.endCut face192) (.endCut face125))

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 15 → Fin 191 := ![0,1,2,48,79,56,19,49,8,9,10,11,12,18,14]

def test94 : PaidTree.Plan ledger 15 :=
  (.fork r28 7 11 (.endCut face29) (.fork r30 7 12 (.endCut face29) (.endCut face296)))

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 15 → Fin 191 := ![20,1,2,49,79,56,19,7,8,9,10,11,12,26,14]

def test95 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 15 → Fin 191 := ![0,1,2,49,79,56,19,7,8,20,10,11,12,26,14]

def test96 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 15 → Fin 191 := ![0,1,20,49,79,56,19,7,8,9,10,11,12,26,14]

def test97 : PaidTree.Plan ledger 15 :=
  (.fork r30 3 12 (.endCut face103) (.endCut face127))

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 15 → Fin 191 := ![0,1,2,49,79,56,19,20,8,9,10,11,12,26,14]

def test98 : PaidTree.Plan ledger 15 :=
  (.fork r28 3 11 (.endCut face128) (.fork r29 3 1 (.endCut face128) (.endCut face187)))

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 15 → Fin 191 := ![0,1,2,49,79,56,20,7,8,9,10,11,12,26,14]

def test99 : PaidTree.Plan ledger 15 :=
  (.fork r48 3 13 (.fork r41 6 13 (.fork r39 0 13 (.endCut face465) (.fork r38 2 13 (.endCut face192) (.endCut face505))) (.fork r13 6 11 (.endCut face505) (.endCut face109))) (.fork r28 3 11 (.fork r13 6 11 (.endCut face505) (.endCut face109)) (.fork r30 3 12 (.endCut face109) (.fork r34 3 14 (.endCut face109) (.endCut face176)))))

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 15 → Fin 191 := ![0,1,2,49,79,56,19,7,8,9,10,11,12,26,14]

theorem node100 : Proves ledger selector100 := by
  refine divide (g := {0,9,2,7,6}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 20) node95 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node96 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node97 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node98 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node99 (by decide +kernel)

def selector101 : Fin 15 → Fin 191 := ![0,1,2,49,79,56,19,7,8,9,10,11,12,18,14]

def test101 : PaidTree.Plan ledger 15 :=
  (.fork r3 0 13 (.endCut face465) (.proved selector100 node100))

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 15 → Fin 191 := ![0,1,2,48,79,56,19,7,8,9,10,11,12,18,14]

theorem node102 : Proves ledger selector102 := by
  refine divide (g := {0,9,2,7,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node91 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node92 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node93 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node94 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node101 (by decide +kernel)

def selector103 : Fin 15 → Fin 191 := ![0,1,2,48,79,56,19,7,8,9,10,11,12,13,14]

def test103 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.proved selector102 node102))

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 15 → Fin 191 := ![0,1,2,48,79,15,19,7,8,56,10,11,12,13,14]

def test104 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 15 → Fin 191 := ![0,1,56,48,79,15,19,7,8,9,10,11,12,13,14]

def test105 : PaidTree.Plan ledger 15 :=
  (.endCut face192)

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 15 → Fin 191 := ![0,1,2,48,79,15,19,56,8,9,10,11,12,13,14]

def test106 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 15 → Fin 191 := ![16,56,2,73,79,15,61,7,8,9,10,11,12,13,14]

def test107 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 15 → Fin 191 := ![0,56,16,73,79,15,61,7,8,9,10,11,12,13,14]

def test108 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 15 → Fin 191 := ![0,56,2,73,79,15,61,7,8,16,10,11,12,13,14]

def test109 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
