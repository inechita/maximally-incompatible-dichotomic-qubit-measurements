import QubitMeasurements.Seven.TenJoint630Cut00
import QubitMeasurements.Seven.TenJoint630Cut01
import QubitMeasurements.Seven.TenJoint630Cut02
import QubitMeasurements.Seven.TenJoint630Rule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint630
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 13 → Fin 67 := ![0,1,2,3,4,5,6,7,8,9,10,11,12]

def test0 : PaidTree.Plan ledger 13 :=
  (.fork r2 3 0 (.fork r0 10 7 (.endCut face24) (.endCut face24)) (.fork r1 11 3 (.endCut face2) (.endCut face24)))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 13 → Fin 67 := ![16,1,2,3,4,5,6,7,8,9,10,11,12]

def test1 : PaidTree.Plan ledger 13 :=
  (.fork r4 7 0 (.endCut face4) (.fork r3 9 7 (.endCut face5) (.endCut face4)))

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 13 → Fin 67 := ![16,24,2,13,4,5,6,18,8,9,23,19,21]

def test2 : PaidTree.Plan ledger 13 :=
  (.endCut face8)

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 13 → Fin 67 := ![16,0,2,24,4,5,6,18,8,9,23,19,21]

def test3 : PaidTree.Plan ledger 13 :=
  (.endCut face13)

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 13 → Fin 67 := ![16,0,2,13,4,5,6,18,24,9,23,19,21]

def test4 : PaidTree.Plan ledger 13 :=
  (.endCut face10)

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 13 → Fin 67 := ![16,0,2,13,4,5,6,24,8,9,23,19,21]

def test5 : PaidTree.Plan ledger 13 :=
  (.endCut face11)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 13 → Fin 67 := ![16,0,2,13,24,5,6,18,8,9,23,19,21]

def test6 : PaidTree.Plan ledger 13 :=
  (.endCut face12)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 13 → Fin 67 := ![16,0,2,13,4,5,6,18,8,9,23,19,21]

theorem node7 : Proves ledger selector7 := by
  refine divide (g := {1,3,8,7,4}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 24) node2 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node3 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node4 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node5 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node6 (by decide +kernel)

def selector8 : Fin 13 → Fin 67 := ![25,0,2,13,4,5,6,7,8,9,15,19,12]

def test8 : PaidTree.Plan ledger 13 :=
  (.endCut face24)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 13 → Fin 67 := ![18,0,2,13,25,5,6,7,8,9,15,19,12]

def test9 : PaidTree.Plan ledger 13 :=
  (.endCut face16)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 13 → Fin 67 := ![27,0,2,25,4,5,6,7,8,9,15,19,12]

def test10 : PaidTree.Plan ledger 13 :=
  (.endCut face23)

theorem node10 : Proves ledger selector10 :=
  PaidTree.accepted (P := test10) (by decide +kernel)

def selector11 : Fin 13 → Fin 67 := ![18,0,2,25,27,5,6,7,8,9,15,19,12]

def test11 : PaidTree.Plan ledger 13 :=
  (.endCut face23)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 13 → Fin 67 := ![18,0,2,25,4,5,6,7,27,9,15,19,12]

def test12 : PaidTree.Plan ledger 13 :=
  (.endCut face23)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 13 → Fin 67 := ![18,0,2,25,4,5,6,7,8,9,15,19,12]

theorem node13 : Proves ledger selector13 := by
  refine divide (g := {0,4,8}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 27) node10 (by decide +kernel)
  · exact take_child (i := 4) (t := 27) node11 (by decide +kernel)
  · exact take_child (i := 8) (t := 27) node12 (by decide +kernel)

def selector14 : Fin 13 → Fin 67 := ![18,0,2,13,4,5,6,7,25,9,15,19,12]

def test14 : PaidTree.Plan ledger 13 :=
  (.endCut face55)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 13 → Fin 67 := ![18,0,2,13,4,5,6,7,8,9,15,19,12]

theorem node15 : Proves ledger selector15 := by
  refine divide (g := {0,4,3,8}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 25) node8 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node9 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node13 (by decide +kernel)
  · exact take_child (i := 8) (t := 25) node14 (by decide +kernel)

def selector16 : Fin 13 → Fin 67 := ![26,13,2,3,4,5,6,7,8,9,10,11,12]

def test16 : PaidTree.Plan ledger 13 :=
  (.fork r3 9 7 (.endCut face29) (.fork r11 12 3 (.endCut face27) (.endCut face24)))

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 13 → Fin 67 := ![18,13,2,3,26,5,6,7,8,9,10,11,12]

def test17 : PaidTree.Plan ledger 13 :=
  (.endCut face30)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 13 → Fin 67 := ![18,26,2,3,4,5,6,7,8,9,10,11,12]

def test18 : PaidTree.Plan ledger 13 :=
  (.fork r3 9 7 (.endCut face5) (.endCut face4))

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 13 → Fin 67 := ![18,13,2,3,4,26,6,7,8,9,10,11,12]

def test19 : PaidTree.Plan ledger 13 :=
  (.fork r3 9 7 (.fork r9 11 1 (.fork r12 11 3 (.endCut face51) (.endCut face51)) (.endCut face51)) (.fork r5 9 0 (.endCut face35) (.endCut face36)))

theorem node19 : Proves ledger selector19 :=
  PaidTree.accepted (P := test19) (by decide +kernel)

def selector20 : Fin 13 → Fin 67 := ![18,13,2,3,4,5,6,7,26,9,10,11,12]

def test20 : PaidTree.Plan ledger 13 :=
  (.fork r1 11 3 (.endCut face37) (.endCut face55))

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 13 → Fin 67 := ![18,13,2,3,4,5,6,7,8,9,10,11,12]

theorem node21 : Proves ledger selector21 := by
  refine divide (g := {0,4,1,5,8}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 26) node16 (by decide +kernel)
  · exact take_child (i := 4) (t := 26) node17 (by decide +kernel)
  · exact take_child (i := 1) (t := 26) node18 (by decide +kernel)
  · exact take_child (i := 5) (t := 26) node19 (by decide +kernel)
  · exact take_child (i := 8) (t := 26) node20 (by decide +kernel)

def selector22 : Fin 13 → Fin 67 := ![16,0,2,3,4,5,6,7,8,9,10,11,12]

def test22 : PaidTree.Plan ledger 13 :=
  (.fork r2 3 1 (.fork r4 7 0 (.fork r9 11 3 (.fork r8 12 10 (.fork r6 10 7 (.fork r5 9 7 (.endCut face6) (.endCut face11)) (.endCut face11)) (.fork r7 12 3 (.proved selector7 node7) (.endCut face13))) (.fork r6 10 7 (.endCut face13) (.endCut face14))) (.fork r9 11 3 (.fork r0 10 7 (.proved selector15 node15) (.fork r6 10 0 (.endCut face21) (.endCut face24))) (.fork r6 10 0 (.fork r10 10 0 (.endCut face23) (.endCut face24)) (.endCut face24)))) (.fork r4 7 0 (.fork r11 12 3 (.fork r5 9 7 (.fork r9 11 1 (.endCut face25) (.endCut face4)) (.endCut face27)) (.fork r9 11 1 (.fork r7 12 1 (.endCut face8) (.endCut face4)) (.endCut face4))) (.proved selector21 node21)))

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 13 → Fin 67 := ![16,0,1,2,3,5,6,7,8,9,10,11,12]

def test23 : PaidTree.Plan ledger 13 :=
  (.fork r4 7 0 (.fork r2 4 1 (.endCut face39) (.endCut face40)) (.fork r2 4 1 (.endCut face41) (.endCut face30)))

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 13 → Fin 67 := ![16,0,1,2,3,4,6,7,8,9,10,11,12]

def test24 : PaidTree.Plan ledger 13 :=
  (.fork r4 7 0 (.fork r2 4 1 (.fork r5 9 7 (.fork r13 4 1 (.fork r6 10 7 (.endCut face43) (.endCut face44)) (.fork r7 12 4 (.endCut face45) (.fork r8 12 10 (.endCut face45) (.endCut face43)))) (.fork r7 12 4 (.endCut face46) (.endCut face44))) (.fork r11 12 4 (.fork r5 9 7 (.endCut face47) (.endCut face48)) (.fork r14 12 9 (.fork r5 9 7 (.endCut face45) (.endCut face46)) (.fork r7 12 1 (.endCut face45) (.endCut face4))))) (.fork r2 4 1 (.fork r6 10 0 (.endCut face49) (.endCut face24)) (.fork r3 9 7 (.endCut face51) (.fork r5 9 0 (.fork r11 12 4 (.endCut face47) (.endCut face52)) (.endCut face36)))))

theorem node24 : Proves ledger selector24 :=
  PaidTree.accepted (P := test24) (by decide +kernel)

def selector25 : Fin 13 → Fin 67 := ![16,0,1,2,3,4,5,6,7,9,10,11,12]

def test25 : PaidTree.Plan ledger 13 :=
  (.fork r2 4 1 (.fork r4 8 0 (.endCut face54) (.endCut face55)) (.fork r4 8 0 (.fork r1 11 4 (.fork r11 12 4 (.endCut face56) (.endCut face54)) (.endCut face54)) (.fork r3 9 8 (.endCut face57) (.endCut face58))))

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 13 → Fin 67 := ![0,1,33,3,4,5,6,7,8,34,10,11,12]

def test26 : PaidTree.Plan ledger 13 :=
  (.fork r2 3 0 (.endCut face59) (.fork r15 9 7 (.endCut face60) (.endCut face61)))

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 13 → Fin 67 := ![16,1,33,3,4,5,6,7,8,34,10,11,12]

def test27 : PaidTree.Plan ledger 13 :=
  (.fork r4 7 0 (.endCut face62) (.fork r15 9 7 (.endCut face63) (.endCut face62)))

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 13 → Fin 67 := ![16,0,33,3,4,5,6,7,8,34,10,11,12]

def test28 : PaidTree.Plan ledger 13 :=
  (.fork r2 3 1 (.fork r4 7 0 (.fork r9 11 3 (.fork r8 12 10 (.fork r6 10 7 (.endCut face64) (.endCut face65)) (.fork r7 12 3 (.endCut face64) (.endCut face67))) (.fork r6 10 7 (.endCut face67) (.endCut face68))) (.fork r17 11 10 (.fork r0 10 7 (.endCut face69) (.fork r6 10 0 (.endCut face69) (.endCut face59))) (.fork r9 11 3 (.endCut face69) (.fork r16 10 0 (.endCut face70) (.endCut face59))))) (.fork r4 7 0 (.fork r11 12 3 (.endCut face71) (.fork r7 12 1 (.endCut face72) (.endCut face62))) (.fork r1 11 3 (.endCut face73) (.fork r9 11 1 (.endCut face74) (.endCut face75)))))

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 13 → Fin 67 := ![16,0,1,33,3,5,6,7,8,34,10,11,12]

def test29 : PaidTree.Plan ledger 13 :=
  (.fork r4 7 0 (.fork r2 4 1 (.endCut face76) (.fork r11 12 4 (.endCut face77) (.endCut face76))) (.fork r2 4 1 (.fork r0 10 7 (.fork r15 9 7 (.endCut face78) (.endCut face76)) (.endCut face76)) (.fork r15 9 7 (.endCut face79) (.endCut face80))))

theorem node29 : Proves ledger selector29 :=
  PaidTree.accepted (P := test29) (by decide +kernel)

def selector30 : Fin 13 → Fin 67 := ![16,0,1,33,3,4,6,7,8,34,10,11,12]

def test30 : PaidTree.Plan ledger 13 :=
  (.fork r2 4 1 (.fork r4 7 0 (.endCut face81) (.endCut face82)) (.fork r4 7 0 (.endCut face83) (.endCut face84)))

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 13 → Fin 67 := ![16,0,1,33,13,39,5,6,18,41,37,11,21]

def test31 : PaidTree.Plan ledger 13 :=
  (.endCut face86)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 13 → Fin 67 := ![16,0,1,33,13,4,39,6,18,41,37,11,21]

def test32 : PaidTree.Plan ledger 13 :=
  (.endCut face87)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 13 → Fin 67 := ![16,0,1,33,13,4,5,6,39,41,37,11,21]

def test33 : PaidTree.Plan ledger 13 :=
  (.endCut face88)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 13 → Fin 67 := ![16,39,1,33,13,4,5,6,18,41,37,11,21]

def test34 : PaidTree.Plan ledger 13 :=
  (.endCut face100)

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 13 → Fin 67 := ![16,0,1,33,39,4,5,6,18,41,37,11,21]

def test35 : PaidTree.Plan ledger 13 :=
  (.endCut face91)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 13 → Fin 67 := ![16,0,1,33,13,4,5,6,18,41,37,11,21]

theorem node36 : Proves ledger selector36 := by
  refine divide (g := {5,6,8,1,4}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 39) node31 (by decide +kernel)
  · exact take_child (i := 6) (t := 39) node32 (by decide +kernel)
  · exact take_child (i := 8) (t := 39) node33 (by decide +kernel)
  · exact take_child (i := 1) (t := 39) node34 (by decide +kernel)
  · exact take_child (i := 4) (t := 39) node35 (by decide +kernel)

def selector37 : Fin 13 → Fin 67 := ![16,0,1,33,3,4,5,6,7,34,10,11,12]

def test37 : PaidTree.Plan ledger 13 :=
  (.fork r22 9 4 (.fork r2 4 1 (.fork r4 8 0 (.fork r6 10 8 (.fork r7 12 4 (.fork r19 9 8 (.fork r18 11 10 (.endCut face85) (.proved selector36 node36)) (.endCut face88)) (.endCut face91)) (.fork r7 12 4 (.endCut face88) (.endCut face92))) (.fork r9 11 4 (.fork r0 10 8 (.endCut face93) (.endCut face94)) (.fork r0 10 8 (.endCut face95) (.fork r6 10 0 (.endCut face91) (.endCut face59))))) (.fork r4 8 0 (.fork r7 12 1 (.fork r19 9 8 (.endCut face100) (.endCut face100)) (.endCut face62)) (.fork r21 9 8 (.fork r1 11 4 (.endCut face98) (.fork r17 11 10 (.endCut face98) (.endCut face99))) (.fork r20 12 9 (.endCut face100) (.fork r1 11 4 (.endCut face98) (.endCut face101)))))) (.fork r4 8 0 (.fork r6 10 8 (.endCut face91) (.endCut face92)) (.fork r6 10 0 (.endCut face95) (.endCut face59))))

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 13 → Fin 67 := ![43,0,1,2,3,4,5,7,8,44,9,10,12]

def test38 : PaidTree.Plan ledger 13 :=
  (.fork r2 4 1 (.endCut face102) (.fork r23 9 4 (.endCut face103) (.endCut face102)))

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 13 → Fin 67 := ![16,43,1,2,3,4,5,7,8,44,9,10,12]

def test39 : PaidTree.Plan ledger 13 :=
  (.fork r4 7 0 (.endCut face104) (.fork r3 10 7 (.endCut face105) (.endCut face104)))

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 13 → Fin 67 := ![16,43,0,2,3,4,5,7,8,44,9,10,12]

def test40 : PaidTree.Plan ledger 13 :=
  (.fork r4 7 0 (.fork r2 4 2 (.endCut face106) (.endCut face107)) (.fork r2 4 2 (.fork r26 11 10 (.fork r3 10 7 (.fork r24 11 0 (.endCut face108) (.endCut face102)) (.endCut face106)) (.fork r0 11 7 (.fork r25 10 7 (.endCut face108) (.endCut face106)) (.endCut face106))) (.fork r3 10 7 (.endCut face109) (.endCut face107))))

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 13 → Fin 67 := ![16,43,0,1,2,3,5,7,8,44,9,10,12]

def test41 : PaidTree.Plan ledger 13 :=
  (.fork r2 5 2 (.fork r4 7 0 (.fork r8 12 11 (.fork r28 11 9 (.fork r27 9 5 (.endCut face112) (.endCut face111)) (.endCut face112)) (.fork r7 12 5 (.fork r27 9 5 (.endCut face112) (.endCut face111)) (.endCut face111))) (.fork r34 11 2 (.fork r33 11 9 (.fork r27 9 5 (.fork r29 11 7 (.endCut face113) (.endCut face114)) (.endCut face115)) (.fork r32 11 7 (.fork r30 9 0 (.endCut face113) (.endCut face102)) (.fork r31 11 0 (.endCut face114) (.endCut face102)))) (.fork r27 9 5 (.endCut face116) (.endCut face117)))) (.fork r4 7 0 (.fork r11 12 5 (.endCut face118) (.fork r7 12 2 (.endCut face119) (.endCut face104))) (.fork r23 9 5 (.endCut face120) (.fork r27 9 2 (.endCut face116) (.endCut face117)))))

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 13 → Fin 67 := ![16,43,13,1,2,3,4,59,8,44,9,10,12]

def test42 : PaidTree.Plan ledger 13 :=
  (.fork r11 12 5 (.endCut face125) (.endCut face124))

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 13 → Fin 67 := ![16,43,59,1,2,3,4,18,8,44,9,10,12]

def test43 : PaidTree.Plan ledger 13 :=
  (.endCut face104)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 13 → Fin 67 := ![16,43,13,59,2,3,4,18,8,44,9,10,12]

def test44 : PaidTree.Plan ledger 13 :=
  (.fork r7 12 2 (.endCut face107) (.endCut face104))

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 13 → Fin 67 := ![16,43,13,1,2,3,4,18,59,44,9,10,12]

def test45 : PaidTree.Plan ledger 13 :=
  (.endCut face128)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 13 → Fin 67 := ![16,43,13,1,2,59,4,18,8,44,9,10,12]

def test46 : PaidTree.Plan ledger 13 :=
  (.fork r6 11 7 (.fork r5 10 7 (.fork r7 12 2 (.endCut face129) (.endCut face104)) (.endCut face124)) (.endCut face124))

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 13 → Fin 67 := ![16,43,13,1,2,3,4,18,8,44,9,10,12]

theorem node47 : Proves ledger selector47 := by
  refine divide (g := {7,2,3,8,5}) (t := 59) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 59) node42 (by decide +kernel)
  · exact take_child (i := 2) (t := 59) node43 (by decide +kernel)
  · exact take_child (i := 3) (t := 59) node44 (by decide +kernel)
  · exact take_child (i := 8) (t := 59) node45 (by decide +kernel)
  · exact take_child (i := 5) (t := 59) node46 (by decide +kernel)

def selector48 : Fin 13 → Fin 67 := ![57,43,0,1,2,13,4,17,8,44,9,10,12]

def test48 : PaidTree.Plan ledger 13 :=
  (.endCut face124)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 13 → Fin 67 := ![18,43,0,1,2,57,4,17,8,44,9,10,12]

def test49 : PaidTree.Plan ledger 13 :=
  (.fork r6 11 0 (.endCut face122) (.endCut face124))

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 13 → Fin 67 := ![18,43,0,1,2,13,4,17,57,44,9,10,12]

def test50 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 13 → Fin 67 := ![18,43,0,57,2,13,4,17,8,44,9,10,12]

def test51 : PaidTree.Plan ledger 13 :=
  (.endCut face133)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 13 → Fin 67 := ![18,43,0,1,2,13,4,17,8,44,9,10,12]

theorem node52 : Proves ledger selector52 := by
  refine divide (g := {0,5,8,3}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 57) node48 (by decide +kernel)
  · exact take_child (i := 5) (t := 57) node49 (by decide +kernel)
  · exact take_child (i := 8) (t := 57) node50 (by decide +kernel)
  · exact take_child (i := 3) (t := 57) node51 (by decide +kernel)

def selector53 : Fin 13 → Fin 67 := ![25,43,13,1,2,3,4,17,8,44,9,10,12]

def test53 : PaidTree.Plan ledger 13 :=
  (.endCut face137)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 13 → Fin 67 := ![18,43,25,1,2,3,4,17,8,44,9,10,12]

def test54 : PaidTree.Plan ledger 13 :=
  (.endCut face104)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 13 → Fin 67 := ![60,43,13,1,2,3,25,17,8,44,9,10,12]

def test55 : PaidTree.Plan ledger 13 :=
  (.endCut face137)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 13 → Fin 67 := ![18,43,13,1,2,60,25,17,8,44,9,10,12]

def test56 : PaidTree.Plan ledger 13 :=
  (.fork r27 9 2 (.endCut face116) (.endCut face104))

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 13 → Fin 67 := ![18,43,13,1,2,3,25,17,8,44,60,10,12]

def test57 : PaidTree.Plan ledger 13 :=
  (.endCut face139)

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 13 → Fin 67 := ![18,43,13,1,2,3,25,17,8,44,9,10,12]

theorem node58 : Proves ledger selector58 := by
  refine divide (g := {0,5,10}) (t := 60) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 60) node55 (by decide +kernel)
  · exact take_child (i := 5) (t := 60) node56 (by decide +kernel)
  · exact take_child (i := 10) (t := 60) node57 (by decide +kernel)

def selector59 : Fin 13 → Fin 67 := ![18,43,13,1,2,3,4,17,25,44,9,10,12]

def test59 : PaidTree.Plan ledger 13 :=
  (.endCut face144)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 13 → Fin 67 := ![18,43,13,1,2,3,4,17,8,44,9,10,12]

theorem node60 : Proves ledger selector60 := by
  refine divide (g := {0,2,6,8}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 25) node53 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node54 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node58 (by decide +kernel)
  · exact take_child (i := 8) (t := 25) node59 (by decide +kernel)

def selector61 : Fin 13 → Fin 67 := ![16,43,0,1,2,3,4,7,8,44,9,10,12]

def test61 : PaidTree.Plan ledger 13 :=
  (.fork r4 7 0 (.fork r2 5 2 (.fork r27 9 5 (.fork r5 10 7 (.fork r6 11 7 (.fork r7 12 5 (.endCut face129) (.endCut face122)) (.fork r35 11 1 (.fork r7 12 5 (.endCut face124) (.endCut face124)) (.endCut face124))) (.endCut face124)) (.fork r6 11 7 (.endCut face122) (.endCut face124))) (.proved selector47 node47)) (.fork r2 5 2 (.fork r3 10 7 (.fork r28 11 9 (.endCut face130) (.fork r0 11 7 (.endCut face130) (.endCut face131))) (.proved selector52 node52)) (.fork r3 10 7 (.fork r23 9 5 (.endCut face134) (.fork r27 9 2 (.endCut face135) (.endCut face105))) (.proved selector60 node60))))

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 13 → Fin 67 := ![16,43,0,1,2,3,4,5,7,44,9,10,12]

def test62 : PaidTree.Plan ledger 13 :=
  (.fork r4 8 0 (.fork r2 5 2 (.endCut face141) (.endCut face128)) (.fork r2 5 2 (.endCut face143) (.endCut face144)))

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 13 → Fin 67 := ![43,0,1,33,3,4,5,7,8,44,34,10,12]

def test63 : PaidTree.Plan ledger 13 :=
  (.fork r2 4 1 (.endCut face145) (.fork r23 9 4 (.endCut face146) (.endCut face145)))

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 13 → Fin 67 := ![16,43,1,33,3,4,5,7,8,44,34,10,12]

def test64 : PaidTree.Plan ledger 13 :=
  (.fork r4 7 0 (.endCut face147) (.fork r23 9 4 (.endCut face148) (.endCut face149)))

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 13 → Fin 67 := ![16,43,0,33,3,4,5,7,8,44,34,10,12]

def test65 : PaidTree.Plan ledger 13 :=
  (.fork r4 7 0 (.fork r2 4 2 (.endCut face150) (.endCut face151)) (.fork r2 4 2 (.endCut face152) (.endCut face153)))

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 13 → Fin 67 := ![16,43,0,1,33,13,5,18,64,51,65,10,21]

def test66 : PaidTree.Plan ledger 13 :=
  (.endCut face154)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 13 → Fin 67 := ![16,43,64,1,33,13,5,18,8,51,65,10,21]

def test67 : PaidTree.Plan ledger 13 :=
  (.endCut face168)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 13 → Fin 67 := ![16,43,0,64,33,13,5,18,8,51,65,10,21]

def test68 : PaidTree.Plan ledger 13 :=
  (.endCut face156)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 13 → Fin 67 := ![16,43,0,1,33,13,5,64,8,51,65,10,21]

def test69 : PaidTree.Plan ledger 13 :=
  (.endCut face157)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 13 → Fin 67 := ![16,43,0,1,33,13,5,18,8,51,65,10,21]

theorem node70 : Proves ledger selector70 := by
  refine divide (g := {8,2,3,7}) (t := 64) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 64) node66 (by decide +kernel)
  · exact take_child (i := 2) (t := 64) node67 (by decide +kernel)
  · exact take_child (i := 3) (t := 64) node68 (by decide +kernel)
  · exact take_child (i := 7) (t := 64) node69 (by decide +kernel)

def selector71 : Fin 13 → Fin 67 := ![18,43,0,1,33,13,62,7,8,44,61,10,12]

def test71 : PaidTree.Plan ledger 13 :=
  (.fork r28 11 9 (.endCut face163) (.endCut face164))

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 13 → Fin 67 := ![62,43,0,1,33,13,5,7,8,44,61,10,12]

def test72 : PaidTree.Plan ledger 13 :=
  (.endCut face145)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 13 → Fin 67 := ![18,43,0,62,33,13,5,7,8,44,61,10,12]

def test73 : PaidTree.Plan ledger 13 :=
  (.endCut face165)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 13 → Fin 67 := ![18,43,0,1,33,62,5,7,8,44,61,10,12]

def test74 : PaidTree.Plan ledger 13 :=
  (.fork r0 11 7 (.endCut face166) (.fork r6 11 0 (.endCut face161) (.endCut face145)))

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 13 → Fin 67 := ![18,43,0,1,33,13,5,7,8,44,61,10,12]

theorem node75 : Proves ledger selector75 := by
  refine divide (g := {6,0,3,5}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 62) node71 (by decide +kernel)
  · exact take_child (i := 0) (t := 62) node72 (by decide +kernel)
  · exact take_child (i := 3) (t := 62) node73 (by decide +kernel)
  · exact take_child (i := 5) (t := 62) node74 (by decide +kernel)

def selector76 : Fin 13 → Fin 67 := ![16,43,0,1,33,3,5,7,8,44,34,10,12]

def test76 : PaidTree.Plan ledger 13 :=
  (.fork r2 5 2 (.fork r4 7 0 (.fork r27 9 5 (.fork r7 12 5 (.fork r37 10 1 (.proved selector70 node70) (.fork r36 9 5 (.endCut face158) (.fork r6 11 7 (.endCut face161) (.endCut face157)))) (.fork r8 12 11 (.fork r6 11 7 (.fork r10 11 7 (.endCut face161) (.endCut face161)) (.endCut face157)) (.endCut face161))) (.fork r6 11 7 (.endCut face161) (.endCut face162))) (.fork r38 10 0 (.proved selector75 node75) (.endCut face145))) (.fork r27 9 2 (.fork r4 7 0 (.fork r11 12 5 (.endCut face167) (.fork r7 12 2 (.endCut face168) (.endCut face147))) (.fork r15 10 7 (.endCut face169) (.fork r39 12 10 (.endCut face167) (.endCut face169)))) (.fork r4 7 0 (.endCut face147) (.fork r23 9 5 (.fork r15 10 7 (.endCut face169) (.endCut face147)) (.endCut face149)))))

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 13 → Fin 67 := ![16,43,0,1,33,3,4,7,8,44,34,10,12]

def test77 : PaidTree.Plan ledger 13 :=
  (.fork r2 5 2 (.fork r4 7 0 (.endCut face170) (.fork r0 11 7 (.endCut face171) (.endCut face170))) (.fork r4 7 0 (.fork r11 12 5 (.endCut face172) (.endCut face170)) (.fork r23 9 5 (.endCut face173) (.endCut face174))))

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 13 → Fin 67 := ![16,43,0,1,33,3,4,5,7,44,34,10,12]

def test78 : PaidTree.Plan ledger 13 :=
  (.fork r4 8 0 (.fork r2 5 2 (.fork r38 10 8 (.endCut face175) (.fork r7 12 5 (.endCut face176) (.endCut face177))) (.fork r38 10 8 (.fork r11 12 5 (.endCut face178) (.endCut face175)) (.fork r7 12 2 (.endCut face179) (.endCut face147)))) (.fork r2 5 2 (.fork r0 11 8 (.endCut face180) (.fork r6 11 0 (.endCut face181) (.endCut face145))) (.fork r15 10 8 (.endCut face182) (.fork r38 10 0 (.endCut face183) (.endCut face184)))))

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint630
