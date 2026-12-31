import QubitMeasurements.Seven.TenJoint1544AltCut00
import QubitMeasurements.Seven.TenJoint1544AltCut01
import QubitMeasurements.Seven.TenJoint1544AltCut02
import QubitMeasurements.Seven.TenJoint1544AltRule00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem take_child {n N : ℕ} {A : Data N} {r s : Fin n → Fin N} {i : Fin n} {t : Fin N}
    (h : Proves A s) (ok : ∀ k, Function.update r i t k = s k) :
    Proves A (Function.update r i t) := by
  rw [funext ok]
  exact h

def selector0 : Fin 14 → Fin 227 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13]

def test0 : PaidTree.Plan ledger 14 :=
  (.fork r1 0 9 (.fork r0 8 3 (.endCut face0) (.endCut face1)) (.fork r0 8 3 (.endCut face2) (.endCut face3)))

theorem node0 : Proves ledger selector0 :=
  PaidTree.accepted (P := test0) (by decide +kernel)

def selector1 : Fin 13 → Fin 227 := ![16,17,18,19,20,21,22,23,24,25,26,27,28]

def test1 : PaidTree.Plan ledger 13 :=
  (.fork r5 2 4 (.fork r4 8 3 (.endCut face4) (.fork r3 0 3 (.fork r2 2 0 (.endCut face70) (.endCut face6)) (.fork r2 2 3 (.endCut face70) (.endCut face7)))) (.fork r4 8 3 (.endCut face8) (.fork r3 0 3 (.fork r2 4 0 (.endCut face9) (.endCut face10)) (.fork r2 4 3 (.endCut face11) (.endCut face12)))))

theorem node1 : Proves ledger selector1 :=
  PaidTree.accepted (P := test1) (by decide +kernel)

def selector2 : Fin 13 → Fin 227 := ![33,34,35,36,37,38,39,40,41,42,43,44,45]

def test2 : PaidTree.Plan ledger 13 :=
  (.fork r15 3 5 (.fork r11 8 4 (.endCut face13) (.fork r10 1 9 (.fork r7 0 4 (.endCut face47) (.fork r6 3 4 (.endCut face15) (.endCut face16))) (.fork r7 0 4 (.fork r6 3 0 (.endCut face19) (.endCut face49)) (.fork r6 3 4 (.endCut face19) (.fork r9 2 12 (.endCut face7) (.fork r8 10 4 (.endCut face128) (.endCut face22))))))) (.fork r11 8 4 (.fork r13 9 1 (.fork r12 8 0 (.endCut face23) (.endCut face24)) (.endCut face432)) (.fork r7 0 4 (.fork r14 0 5 (.endCut face26) (.fork r8 10 5 (.endCut face27) (.endCut face28))) (.fork r6 5 4 (.fork r10 1 9 (.endCut face29) (.endCut face30)) (.fork r10 1 9 (.endCut face31) (.endCut face32))))))

theorem node2 : Proves ledger selector2 :=
  PaidTree.accepted (P := test2) (by decide +kernel)

def selector3 : Fin 13 → Fin 227 := ![0,53,2,3,4,5,6,7,8,9,11,12,13]

def test3 : PaidTree.Plan ledger 13 :=
  (.fork r20 2 4 (.fork r1 0 9 (.endCut face33) (.fork r17 1 9 (.fork r16 2 1 (.endCut face70) (.endCut face35)) (.fork r16 2 9 (.endCut face70) (.endCut face36)))) (.fork r1 0 9 (.endCut face37) (.fork r0 8 3 (.fork r17 1 9 (.endCut face38) (.fork r16 4 9 (.endCut face39) (.endCut face40))) (.fork r17 1 9 (.fork r16 4 1 (.endCut face9) (.endCut face10)) (.fork r16 4 9 (.endCut face43) (.fork r19 2 12 (.endCut face36) (.fork r18 6 9 (.endCut face216) (.endCut face46))))))))

theorem node3 : Proves ledger selector3 :=
  PaidTree.accepted (P := test3) (by decide +kernel)

def selector4 : Fin 13 → Fin 227 := ![59,60,61,62,63,64,65,66,67,68,69,70,71]

def test4 : PaidTree.Plan ledger 13 :=
  (.fork r26 3 5 (.fork r23 0 9 (.endCut face47) (.fork r22 1 9 (.fork r21 3 1 (.endCut face48) (.endCut face49)) (.fork r21 3 9 (.endCut face50) (.endCut face51)))) (.fork r23 0 9 (.fork r25 8 4 (.endCut face432) (.fork r24 0 1 (.endCut face53) (.endCut face54))) (.fork r25 8 4 (.fork r22 1 9 (.endCut face24) (.fork r21 5 9 (.endCut face56) (.endCut face57))) (.fork r22 1 9 (.fork r21 5 1 (.endCut face58) (.endCut face26)) (.fork r21 5 9 (.endCut face60) (.endCut face61))))))

theorem node4 : Proves ledger selector4 :=
  PaidTree.accepted (P := test4) (by decide +kernel)

def selector5 : Fin 13 → Fin 227 := ![77,78,79,95,96,82,101,84,85,93,87,88,98]

def test5 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node5 : Proves ledger selector5 :=
  PaidTree.accepted (P := test5) (by decide +kernel)

def selector6 : Fin 13 → Fin 227 := ![77,78,101,95,96,82,83,84,85,93,87,88,98]

def test6 : PaidTree.Plan ledger 13 :=
  (.endCut face80)

theorem node6 : Proves ledger selector6 :=
  PaidTree.accepted (P := test6) (by decide +kernel)

def selector7 : Fin 13 → Fin 227 := ![77,78,79,95,96,82,83,84,85,93,101,88,98]

def test7 : PaidTree.Plan ledger 13 :=
  (.endCut face111)

theorem node7 : Proves ledger selector7 :=
  PaidTree.accepted (P := test7) (by decide +kernel)

def selector8 : Fin 13 → Fin 227 := ![77,78,79,101,96,82,83,84,85,93,87,88,98]

def test8 : PaidTree.Plan ledger 13 :=
  (.endCut face70)

theorem node8 : Proves ledger selector8 :=
  PaidTree.accepted (P := test8) (by decide +kernel)

def selector9 : Fin 13 → Fin 227 := ![77,78,79,95,96,82,83,84,101,93,87,88,98]

def test9 : PaidTree.Plan ledger 13 :=
  (.endCut face110)

theorem node9 : Proves ledger selector9 :=
  PaidTree.accepted (P := test9) (by decide +kernel)

def selector10 : Fin 13 → Fin 227 := ![77,78,79,95,96,82,83,84,85,93,87,88,98]

theorem node10 : Proves ledger selector10 := by
  refine divide (g := {6,2,10,3,8}) (t := 101) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 101) node5 (by decide +kernel)
  · exact take_child (i := 2) (t := 101) node6 (by decide +kernel)
  · exact take_child (i := 10) (t := 101) node7 (by decide +kernel)
  · exact take_child (i := 3) (t := 101) node8 (by decide +kernel)
  · exact take_child (i := 8) (t := 101) node9 (by decide +kernel)

def selector11 : Fin 13 → Fin 227 := ![77,78,79,104,81,95,100,84,85,93,87,88,98]

def test11 : PaidTree.Plan ledger 13 :=
  (.endCut face76)

theorem node11 : Proves ledger selector11 :=
  PaidTree.accepted (P := test11) (by decide +kernel)

def selector12 : Fin 13 → Fin 227 := ![77,78,79,104,81,95,83,84,85,93,100,88,98]

def test12 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node12 : Proves ledger selector12 :=
  PaidTree.accepted (P := test12) (by decide +kernel)

def selector13 : Fin 13 → Fin 227 := ![77,78,79,104,81,100,83,84,85,93,105,88,98]

def test13 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node13 : Proves ledger selector13 :=
  PaidTree.accepted (P := test13) (by decide +kernel)

def selector14 : Fin 13 → Fin 227 := ![77,78,79,104,81,100,105,84,85,93,87,88,98]

def test14 : PaidTree.Plan ledger 13 :=
  (.endCut face76)

theorem node14 : Proves ledger selector14 :=
  PaidTree.accepted (P := test14) (by decide +kernel)

def selector15 : Fin 13 → Fin 227 := ![77,78,105,104,81,100,83,84,85,93,87,88,98]

def test15 : PaidTree.Plan ledger 13 :=
  (.endCut face80)

theorem node15 : Proves ledger selector15 :=
  PaidTree.accepted (P := test15) (by decide +kernel)

def selector16 : Fin 13 → Fin 227 := ![105,78,79,104,81,100,83,84,85,93,87,88,98]

def test16 : PaidTree.Plan ledger 13 :=
  (.endCut face81)

theorem node16 : Proves ledger selector16 :=
  PaidTree.accepted (P := test16) (by decide +kernel)

def selector17 : Fin 13 → Fin 227 := ![77,78,79,104,81,100,83,84,105,93,87,88,98]

def test17 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node17 : Proves ledger selector17 :=
  PaidTree.accepted (P := test17) (by decide +kernel)

def selector18 : Fin 13 → Fin 227 := ![77,105,79,104,81,100,83,84,85,93,87,88,98]

def test18 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node18 : Proves ledger selector18 :=
  PaidTree.accepted (P := test18) (by decide +kernel)

def selector19 : Fin 13 → Fin 227 := ![77,78,79,104,81,100,83,84,85,93,87,88,98]

theorem node19 : Proves ledger selector19 := by
  refine divide (g := {10,6,2,0,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node13 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node14 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node15 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node16 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node17 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node18 (by decide +kernel)

def selector20 : Fin 13 → Fin 227 := ![77,78,100,104,81,95,83,84,85,93,87,88,98]

def test20 : PaidTree.Plan ledger 13 :=
  (.endCut face80)

theorem node20 : Proves ledger selector20 :=
  PaidTree.accepted (P := test20) (by decide +kernel)

def selector21 : Fin 13 → Fin 227 := ![77,78,79,104,81,95,83,84,100,93,87,88,98]

def test21 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node21 : Proves ledger selector21 :=
  PaidTree.accepted (P := test21) (by decide +kernel)

def selector22 : Fin 13 → Fin 227 := ![100,78,79,104,81,95,83,84,85,93,87,88,98]

def test22 : PaidTree.Plan ledger 13 :=
  (.endCut face85)

theorem node22 : Proves ledger selector22 :=
  PaidTree.accepted (P := test22) (by decide +kernel)

def selector23 : Fin 13 → Fin 227 := ![77,100,79,104,81,95,83,84,85,93,87,88,98]

def test23 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node23 : Proves ledger selector23 :=
  PaidTree.accepted (P := test23) (by decide +kernel)

def selector24 : Fin 13 → Fin 227 := ![77,78,79,104,81,95,83,84,85,93,87,88,98]

theorem node24 : Proves ledger selector24 := by
  refine divide (g := {6,10,5,2,8,0,1}) (t := 100) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 100) node11 (by decide +kernel)
  · exact take_child (i := 10) (t := 100) node12 (by decide +kernel)
  · exact take_child (i := 5) (t := 100) node19 (by decide +kernel)
  · exact take_child (i := 2) (t := 100) node20 (by decide +kernel)
  · exact take_child (i := 8) (t := 100) node21 (by decide +kernel)
  · exact take_child (i := 0) (t := 100) node22 (by decide +kernel)
  · exact take_child (i := 1) (t := 100) node23 (by decide +kernel)

def selector25 : Fin 13 → Fin 227 := ![77,78,79,108,81,104,83,84,85,93,109,88,98]

def test25 : PaidTree.Plan ledger 13 :=
  (.endCut face111)

theorem node25 : Proves ledger selector25 :=
  PaidTree.accepted (P := test25) (by decide +kernel)

def selector26 : Fin 13 → Fin 227 := ![77,78,79,108,81,104,109,84,85,93,87,88,98]

def test26 : PaidTree.Plan ledger 13 :=
  (.endCut face76)

theorem node26 : Proves ledger selector26 :=
  PaidTree.accepted (P := test26) (by decide +kernel)

def selector27 : Fin 13 → Fin 227 := ![109,78,79,108,81,104,83,84,85,93,87,88,98]

def test27 : PaidTree.Plan ledger 13 :=
  (.endCut face81)

theorem node27 : Proves ledger selector27 :=
  PaidTree.accepted (P := test27) (by decide +kernel)

def selector28 : Fin 13 → Fin 227 := ![77,109,79,108,81,104,83,84,85,93,87,88,98]

def test28 : PaidTree.Plan ledger 13 :=
  (.endCut face89)

theorem node28 : Proves ledger selector28 :=
  PaidTree.accepted (P := test28) (by decide +kernel)

def selector29 : Fin 13 → Fin 227 := ![77,78,79,108,81,104,83,84,85,93,87,88,98]

theorem node29 : Proves ledger selector29 := by
  refine divide (g := {10,6,0,1}) (t := 109) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 109) node25 (by decide +kernel)
  · exact take_child (i := 6) (t := 109) node26 (by decide +kernel)
  · exact take_child (i := 0) (t := 109) node27 (by decide +kernel)
  · exact take_child (i := 1) (t := 109) node28 (by decide +kernel)

def selector30 : Fin 13 → Fin 227 := ![77,78,79,92,81,108,83,84,85,93,110,88,98]

def test30 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node30 : Proves ledger selector30 :=
  PaidTree.accepted (P := test30) (by decide +kernel)

def selector31 : Fin 13 → Fin 227 := ![77,78,79,92,81,108,110,84,85,93,87,88,98]

def test31 : PaidTree.Plan ledger 13 :=
  (.endCut face91)

theorem node31 : Proves ledger selector31 :=
  PaidTree.accepted (P := test31) (by decide +kernel)

def selector32 : Fin 13 → Fin 227 := ![77,78,79,110,81,108,83,84,85,93,105,88,98]

def test32 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node32 : Proves ledger selector32 :=
  PaidTree.accepted (P := test32) (by decide +kernel)

def selector33 : Fin 13 → Fin 227 := ![77,78,79,110,81,108,105,84,85,93,87,88,98]

def test33 : PaidTree.Plan ledger 13 :=
  (.endCut face76)

theorem node33 : Proves ledger selector33 :=
  PaidTree.accepted (P := test33) (by decide +kernel)

def selector34 : Fin 13 → Fin 227 := ![77,78,79,110,81,108,83,84,105,93,87,88,98]

def test34 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node34 : Proves ledger selector34 :=
  PaidTree.accepted (P := test34) (by decide +kernel)

def selector35 : Fin 13 → Fin 227 := ![77,105,79,110,81,108,83,84,85,93,87,88,98]

def test35 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 13 → Fin 227 := ![77,78,105,110,81,108,83,84,85,93,87,88,98]

def test36 : PaidTree.Plan ledger 13 :=
  (.endCut face80)

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 13 → Fin 227 := ![105,78,79,110,81,108,83,84,85,93,87,88,98]

def test37 : PaidTree.Plan ledger 13 :=
  (.endCut face81)

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 13 → Fin 227 := ![77,78,79,110,81,108,83,84,85,93,87,88,98]

theorem node38 : Proves ledger selector38 := by
  refine divide (g := {10,6,8,1,2,0}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node32 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node33 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node34 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node35 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node36 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node37 (by decide +kernel)

def selector39 : Fin 13 → Fin 227 := ![110,78,79,92,81,108,83,84,85,93,87,88,98]

def test39 : PaidTree.Plan ledger 13 :=
  (.endCut face81)

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 13 → Fin 227 := ![77,78,110,92,81,108,83,84,85,93,87,88,98]

def test40 : PaidTree.Plan ledger 13 :=
  (.endCut face94)

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 13 → Fin 227 := ![77,110,79,92,81,108,83,84,85,93,87,88,98]

def test41 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 13 → Fin 227 := ![77,78,79,92,81,108,83,84,85,93,87,88,98]

theorem node42 : Proves ledger selector42 := by
  refine divide (g := {10,6,3,0,2,1}) (t := 110) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 110) node30 (by decide +kernel)
  · exact take_child (i := 6) (t := 110) node31 (by decide +kernel)
  · exact take_child (i := 3) (t := 110) node38 (by decide +kernel)
  · exact take_child (i := 0) (t := 110) node39 (by decide +kernel)
  · exact take_child (i := 2) (t := 110) node40 (by decide +kernel)
  · exact take_child (i := 1) (t := 110) node41 (by decide +kernel)

def selector43 : Fin 13 → Fin 227 := ![77,78,79,97,108,104,83,84,85,93,105,88,98]

def test43 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 13 → Fin 227 := ![77,78,79,97,108,104,105,84,85,93,87,88,98]

def test44 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 13 → Fin 227 := ![105,78,79,97,108,104,83,84,85,93,87,88,98]

def test45 : PaidTree.Plan ledger 13 :=
  (.endCut face81)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 13 → Fin 227 := ![77,78,79,97,108,104,83,84,105,93,87,88,98]

def test46 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 13 → Fin 227 := ![77,105,79,97,108,104,83,84,85,93,87,88,98]

def test47 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 13 → Fin 227 := ![77,78,105,97,108,104,83,84,85,93,87,88,98]

def test48 : PaidTree.Plan ledger 13 :=
  (.endCut face80)

theorem node48 : Proves ledger selector48 :=
  PaidTree.accepted (P := test48) (by decide +kernel)

def selector49 : Fin 13 → Fin 227 := ![77,78,79,97,108,104,83,84,85,93,87,88,98]

theorem node49 : Proves ledger selector49 := by
  refine divide (g := {10,6,0,8,1,2}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node43 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node44 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node45 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node46 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node47 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node48 (by decide +kernel)

def selector50 : Fin 13 → Fin 227 := ![77,78,79,97,111,108,83,84,85,93,105,88,98]

def test50 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 13 → Fin 227 := ![77,78,79,97,111,108,105,84,85,93,87,88,98]

def test51 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 13 → Fin 227 := ![77,78,105,97,111,108,83,84,85,93,87,88,98]

def test52 : PaidTree.Plan ledger 13 :=
  (.endCut face80)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 13 → Fin 227 := ![105,78,79,97,111,108,83,84,85,93,87,88,98]

def test53 : PaidTree.Plan ledger 13 :=
  (.endCut face81)

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 13 → Fin 227 := ![77,78,79,97,111,108,83,84,105,93,87,88,98]

def test54 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node54 : Proves ledger selector54 :=
  PaidTree.accepted (P := test54) (by decide +kernel)

def selector55 : Fin 13 → Fin 227 := ![77,105,79,97,111,108,83,84,85,93,87,88,98]

def test55 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 13 → Fin 227 := ![77,78,79,97,111,108,83,84,85,93,87,88,98]

theorem node56 : Proves ledger selector56 := by
  refine divide (g := {10,6,2,0,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node50 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node51 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node52 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node53 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node54 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node55 (by decide +kernel)

def selector57 : Fin 13 → Fin 227 := ![77,78,79,97,92,111,83,84,85,93,105,88,98]

def test57 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 13 → Fin 227 := ![77,78,79,97,92,111,105,84,85,93,87,88,98]

def test58 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 13 → Fin 227 := ![105,78,79,97,92,111,83,84,85,93,87,88,98]

def test59 : PaidTree.Plan ledger 13 :=
  (.endCut face81)

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 13 → Fin 227 := ![77,78,105,97,92,111,83,84,85,93,87,88,98]

def test60 : PaidTree.Plan ledger 13 :=
  (.endCut face94)

theorem node60 : Proves ledger selector60 :=
  PaidTree.accepted (P := test60) (by decide +kernel)

def selector61 : Fin 13 → Fin 227 := ![77,78,79,97,92,111,83,84,105,93,87,88,98]

def test61 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 13 → Fin 227 := ![77,105,79,97,92,111,83,84,85,93,87,88,98]

def test62 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 13 → Fin 227 := ![77,78,79,97,92,111,83,84,85,93,87,88,98]

theorem node63 : Proves ledger selector63 := by
  refine divide (g := {10,6,0,2,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node57 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node58 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node59 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node60 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node61 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node62 (by decide +kernel)

def selector64 : Fin 13 → Fin 227 := ![77,78,79,97,104,106,105,84,85,93,87,88,98]

def test64 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 13 → Fin 227 := ![77,78,79,97,104,106,83,84,85,93,105,88,98]

def test65 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 13 → Fin 227 := ![105,78,79,97,104,106,83,84,85,93,87,88,98]

def test66 : PaidTree.Plan ledger 13 :=
  (.endCut face81)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 13 → Fin 227 := ![77,78,105,97,104,106,83,84,85,93,87,88,98]

def test67 : PaidTree.Plan ledger 13 :=
  (.endCut face80)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 13 → Fin 227 := ![77,105,79,97,104,106,83,84,85,93,87,88,98]

def test68 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 13 → Fin 227 := ![77,78,79,97,104,106,83,84,105,93,87,88,98]

def test69 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 13 → Fin 227 := ![77,78,79,97,104,106,83,84,85,93,87,88,98]

theorem node70 : Proves ledger selector70 := by
  refine divide (g := {6,10,0,2,1,8}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 105) node64 (by decide +kernel)
  · exact take_child (i := 10) (t := 105) node65 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node66 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node67 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node68 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node69 (by decide +kernel)

def selector71 : Fin 13 → Fin 227 := ![77,78,79,97,106,95,112,84,85,93,87,88,98]

def test71 : PaidTree.Plan ledger 13 :=
  (.endCut face76)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 13 → Fin 227 := ![77,78,79,97,106,95,83,84,112,93,87,88,98]

def test72 : PaidTree.Plan ledger 13 :=
  (.endCut face110)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 13 → Fin 227 := ![77,78,79,97,106,95,83,84,85,93,112,88,98]

def test73 : PaidTree.Plan ledger 13 :=
  (.endCut face111)

theorem node73 : Proves ledger selector73 :=
  PaidTree.accepted (P := test73) (by decide +kernel)

def selector74 : Fin 13 → Fin 227 := ![77,78,112,97,106,95,83,84,85,93,87,88,98]

def test74 : PaidTree.Plan ledger 13 :=
  (.endCut face80)

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 13 → Fin 227 := ![77,78,79,97,106,95,83,84,85,93,87,88,98]

theorem node75 : Proves ledger selector75 := by
  refine divide (g := {6,8,10,2}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 112) node71 (by decide +kernel)
  · exact take_child (i := 8) (t := 112) node72 (by decide +kernel)
  · exact take_child (i := 10) (t := 112) node73 (by decide +kernel)
  · exact take_child (i := 2) (t := 112) node74 (by decide +kernel)

def selector76 : Fin 13 → Fin 227 := ![77,78,79,114,92,104,83,84,85,97,117,88,98]

def test76 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 13 → Fin 227 := ![77,78,79,114,92,104,117,84,85,97,87,88,98]

def test77 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 13 → Fin 227 := ![77,78,117,114,92,104,83,84,85,97,87,88,98]

def test78 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 13 → Fin 227 := ![117,78,79,114,92,104,83,84,85,97,87,88,98]

def test79 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node79 : Proves ledger selector79 :=
  PaidTree.accepted (P := test79) (by decide +kernel)

def selector80 : Fin 13 → Fin 227 := ![77,117,79,114,92,104,83,84,85,97,87,88,98]

def test80 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)

def selector81 : Fin 13 → Fin 227 := ![77,78,79,117,108,104,83,84,85,97,105,88,98]

def test81 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node81 : Proves ledger selector81 :=
  PaidTree.accepted (P := test81) (by decide +kernel)

def selector82 : Fin 13 → Fin 227 := ![77,78,79,117,108,104,105,84,85,97,87,88,98]

def test82 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 13 → Fin 227 := ![77,78,105,117,108,104,83,84,85,97,87,88,98]

def test83 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 13 → Fin 227 := ![105,78,79,117,108,104,83,84,85,97,87,88,98]

def test84 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 13 → Fin 227 := ![77,105,79,117,108,104,83,84,85,97,87,88,98]

def test85 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 13 → Fin 227 := ![77,78,79,117,108,104,83,84,105,97,87,88,98]

def test86 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node86 : Proves ledger selector86 :=
  PaidTree.accepted (P := test86) (by decide +kernel)

def selector87 : Fin 13 → Fin 227 := ![77,78,79,117,108,104,83,84,85,97,87,88,98]

theorem node87 : Proves ledger selector87 := by
  refine divide (g := {10,6,2,0,1,8}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node81 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node82 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node83 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node84 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node85 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node86 (by decide +kernel)

def selector88 : Fin 13 → Fin 227 := ![77,78,79,117,92,108,83,84,85,97,103,88,98]

def test88 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 13 → Fin 227 := ![77,78,79,117,92,108,103,84,85,97,87,88,98]

def test89 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 13 → Fin 227 := ![103,78,79,117,92,108,83,84,85,97,87,88,98]

def test90 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 13 → Fin 227 := ![77,78,79,117,103,108,83,84,85,97,105,88,98]

def test91 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 13 → Fin 227 := ![77,78,79,117,103,108,105,84,85,97,87,88,98]

def test92 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 13 → Fin 227 := ![77,78,105,117,103,108,83,84,85,97,87,88,98]

def test93 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 13 → Fin 227 := ![105,78,79,117,103,108,83,84,85,97,87,88,98]

def test94 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 13 → Fin 227 := ![77,78,79,117,103,108,83,84,105,97,87,88,98]

def test95 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node95 : Proves ledger selector95 :=
  PaidTree.accepted (P := test95) (by decide +kernel)

def selector96 : Fin 13 → Fin 227 := ![77,105,79,117,103,108,83,84,85,97,87,88,98]

def test96 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 13 → Fin 227 := ![77,78,79,117,103,108,83,84,85,97,87,88,98]

theorem node97 : Proves ledger selector97 := by
  refine divide (g := {10,6,2,0,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node91 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node92 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node93 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node94 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node95 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node96 (by decide +kernel)

def selector98 : Fin 13 → Fin 227 := ![77,78,79,117,92,108,83,84,103,97,87,88,98]

def test98 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 13 → Fin 227 := ![77,78,103,117,92,108,83,84,85,97,87,88,98]

def test99 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node99 : Proves ledger selector99 :=
  PaidTree.accepted (P := test99) (by decide +kernel)

def selector100 : Fin 13 → Fin 227 := ![77,103,79,117,92,108,83,84,85,97,87,88,98]

def test100 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 13 → Fin 227 := ![77,78,79,117,92,108,83,84,85,97,87,88,98]

theorem node101 : Proves ledger selector101 := by
  refine divide (g := {10,6,0,4,8,2,1}) (t := 103) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 103) node88 (by decide +kernel)
  · exact take_child (i := 6) (t := 103) node89 (by decide +kernel)
  · exact take_child (i := 0) (t := 103) node90 (by decide +kernel)
  · exact take_child (i := 4) (t := 103) node97 (by decide +kernel)
  · exact take_child (i := 8) (t := 103) node98 (by decide +kernel)
  · exact take_child (i := 2) (t := 103) node99 (by decide +kernel)
  · exact take_child (i := 1) (t := 103) node100 (by decide +kernel)

def selector102 : Fin 13 → Fin 227 := ![77,78,79,117,92,104,83,84,85,97,87,88,98]

def test102 : PaidTree.Plan ledger 13 :=
  (.fork r32 4 5 (.proved selector87 node87) (.proved selector101 node101))

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 13 → Fin 227 := ![77,78,79,114,92,104,83,84,117,97,87,88,98]

def test103 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node103 : Proves ledger selector103 :=
  PaidTree.accepted (P := test103) (by decide +kernel)

def selector104 : Fin 13 → Fin 227 := ![77,78,79,114,92,104,83,84,85,97,87,88,98]

theorem node104 : Proves ledger selector104 := by
  refine divide (g := {10,6,2,0,1,3,8}) (t := 117) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 117) node76 (by decide +kernel)
  · exact take_child (i := 6) (t := 117) node77 (by decide +kernel)
  · exact take_child (i := 2) (t := 117) node78 (by decide +kernel)
  · exact take_child (i := 0) (t := 117) node79 (by decide +kernel)
  · exact take_child (i := 1) (t := 117) node80 (by decide +kernel)
  · exact take_child (i := 3) (t := 117) node102 (by decide +kernel)
  · exact take_child (i := 8) (t := 117) node103 (by decide +kernel)

def selector105 : Fin 13 → Fin 227 := ![77,78,79,119,92,114,83,84,85,97,120,88,115]

def test105 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node105 : Proves ledger selector105 :=
  PaidTree.accepted (P := test105) (by decide +kernel)

def selector106 : Fin 13 → Fin 227 := ![77,78,79,119,92,114,120,84,85,97,87,88,115]

def test106 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 13 → Fin 227 := ![77,78,120,119,92,114,83,84,85,97,87,88,115]

def test107 : PaidTree.Plan ledger 13 :=
  (.endCut face130)

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 13 → Fin 227 := ![124,78,79,121,92,114,83,84,85,97,87,88,115]

def test108 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 13 → Fin 227 := ![77,78,124,121,92,114,83,84,85,97,87,88,115]

def test109 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 13 → Fin 227 := ![77,78,79,121,92,114,83,84,124,97,87,88,115]

def test110 : PaidTree.Plan ledger 13 :=
  (.fork r38 1 8 (.endCut face162) (.endCut face200))

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 13 → Fin 227 := ![77,78,79,121,92,114,124,84,85,97,87,88,115]

def test111 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 13 → Fin 227 := ![77,78,79,123,92,125,83,84,85,97,103,88,115]

def test112 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node112 : Proves ledger selector112 :=
  PaidTree.accepted (P := test112) (by decide +kernel)

def selector113 : Fin 13 → Fin 227 := ![77,78,79,123,92,125,103,84,85,97,87,88,115]

def test113 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 13 → Fin 227 := ![77,78,79,123,103,125,83,84,85,97,87,88,115]

def test114 : PaidTree.Plan ledger 13 :=
  (.endCut face142)

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 13 → Fin 227 := ![103,78,79,123,92,125,83,84,85,97,87,88,115]

def test115 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node115 : Proves ledger selector115 :=
  PaidTree.accepted (P := test115) (by decide +kernel)

def selector116 : Fin 13 → Fin 227 := ![77,78,79,123,92,125,83,84,103,97,87,88,115]

def test116 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 13 → Fin 227 := ![77,78,103,123,92,125,83,84,85,97,87,88,115]

def test117 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node117 : Proves ledger selector117 :=
  PaidTree.accepted (P := test117) (by decide +kernel)

def selector118 : Fin 13 → Fin 227 := ![77,103,79,123,92,125,83,84,85,97,87,88,115]

def test118 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)

def selector119 : Fin 13 → Fin 227 := ![77,78,79,123,92,125,83,84,85,97,87,88,115]

theorem node119 : Proves ledger selector119 := by
  refine divide (g := {10,6,4,0,8,2,1}) (t := 103) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 103) node112 (by decide +kernel)
  · exact take_child (i := 6) (t := 103) node113 (by decide +kernel)
  · exact take_child (i := 4) (t := 103) node114 (by decide +kernel)
  · exact take_child (i := 0) (t := 103) node115 (by decide +kernel)
  · exact take_child (i := 8) (t := 103) node116 (by decide +kernel)
  · exact take_child (i := 2) (t := 103) node117 (by decide +kernel)
  · exact take_child (i := 1) (t := 103) node118 (by decide +kernel)

def selector120 : Fin 13 → Fin 227 := ![77,78,79,121,92,124,83,84,85,97,87,88,115]

def test120 : PaidTree.Plan ledger 13 :=
  (.fork r39 8 3 (.endCut face138) (.fork r38 1 5 (.endCut face132) (.proved selector119 node119)))

theorem node120 : Proves ledger selector120 :=
  PaidTree.accepted (P := test120) (by decide +kernel)

def selector121 : Fin 13 → Fin 227 := ![77,78,79,121,92,114,83,84,85,97,87,88,115]

theorem node121 : Proves ledger selector121 := by
  refine divide (g := {0,2,8,6,5}) (t := 124) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 124) node108 (by decide +kernel)
  · exact take_child (i := 2) (t := 124) node109 (by decide +kernel)
  · exact take_child (i := 8) (t := 124) node110 (by decide +kernel)
  · exact take_child (i := 6) (t := 124) node111 (by decide +kernel)
  · exact take_child (i := 5) (t := 124) node120 (by decide +kernel)

def selector122 : Fin 13 → Fin 227 := ![77,78,79,120,92,114,83,84,85,97,87,88,115]

def test122 : PaidTree.Plan ledger 13 :=
  (.fork r40 1 3 (.fork r37 0 1 (.endCut face36) (.endCut face132)) (.proved selector121 node121))

theorem node122 : Proves ledger selector122 :=
  PaidTree.accepted (P := test122) (by decide +kernel)

def selector123 : Fin 13 → Fin 227 := ![77,78,79,119,92,114,83,84,85,97,87,88,115]

theorem node123 : Proves ledger selector123 := by
  refine divide (g := {10,6,2,3}) (t := 120) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 120) node105 (by decide +kernel)
  · exact take_child (i := 6) (t := 120) node106 (by decide +kernel)
  · exact take_child (i := 2) (t := 120) node107 (by decide +kernel)
  · exact take_child (i := 3) (t := 120) node122 (by decide +kernel)

def selector124 : Fin 13 → Fin 227 := ![77,78,79,126,92,119,83,84,85,97,105,88,115]

def test124 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node124 : Proves ledger selector124 :=
  PaidTree.accepted (P := test124) (by decide +kernel)

def selector125 : Fin 13 → Fin 227 := ![77,78,79,126,92,119,105,84,85,97,87,88,115]

def test125 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node125 : Proves ledger selector125 :=
  PaidTree.accepted (P := test125) (by decide +kernel)

def selector126 : Fin 13 → Fin 227 := ![105,78,79,126,92,119,83,84,85,97,87,88,115]

def test126 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node126 : Proves ledger selector126 :=
  PaidTree.accepted (P := test126) (by decide +kernel)

def selector127 : Fin 13 → Fin 227 := ![77,78,105,126,92,119,83,84,85,97,87,88,115]

def test127 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node127 : Proves ledger selector127 :=
  PaidTree.accepted (P := test127) (by decide +kernel)

def selector128 : Fin 13 → Fin 227 := ![77,78,79,126,92,119,83,84,105,97,87,88,115]

def test128 : PaidTree.Plan ledger 13 :=
  (.endCut face163)

theorem node128 : Proves ledger selector128 :=
  PaidTree.accepted (P := test128) (by decide +kernel)

def selector129 : Fin 13 → Fin 227 := ![77,105,79,126,92,119,83,84,85,97,87,88,115]

def test129 : PaidTree.Plan ledger 13 :=
  (.endCut face157)

theorem node129 : Proves ledger selector129 :=
  PaidTree.accepted (P := test129) (by decide +kernel)

def selector130 : Fin 13 → Fin 227 := ![77,78,79,126,92,119,83,84,85,97,87,88,115]

theorem node130 : Proves ledger selector130 := by
  refine divide (g := {10,6,0,2,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node124 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node125 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node126 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node127 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node128 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node129 (by decide +kernel)

def selector131 : Fin 13 → Fin 227 := ![77,78,79,94,92,126,83,84,85,97,105,88,115]

def test131 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node131 : Proves ledger selector131 :=
  PaidTree.accepted (P := test131) (by decide +kernel)

def selector132 : Fin 13 → Fin 227 := ![77,78,79,94,92,126,105,84,85,97,87,88,115]

def test132 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node132 : Proves ledger selector132 :=
  PaidTree.accepted (P := test132) (by decide +kernel)

def selector133 : Fin 13 → Fin 227 := ![105,78,79,94,92,126,83,84,85,97,87,88,115]

def test133 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node133 : Proves ledger selector133 :=
  PaidTree.accepted (P := test133) (by decide +kernel)

def selector134 : Fin 13 → Fin 227 := ![77,78,105,94,92,126,83,84,85,97,87,88,115]

def test134 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node134 : Proves ledger selector134 :=
  PaidTree.accepted (P := test134) (by decide +kernel)

def selector135 : Fin 13 → Fin 227 := ![77,78,79,94,92,126,83,84,105,97,87,88,115]

def test135 : PaidTree.Plan ledger 13 :=
  (.endCut face163)

theorem node135 : Proves ledger selector135 :=
  PaidTree.accepted (P := test135) (by decide +kernel)

def selector136 : Fin 13 → Fin 227 := ![77,105,79,94,92,126,83,84,85,97,87,88,115]

def test136 : PaidTree.Plan ledger 13 :=
  (.endCut face157)

theorem node136 : Proves ledger selector136 :=
  PaidTree.accepted (P := test136) (by decide +kernel)

def selector137 : Fin 13 → Fin 227 := ![77,78,79,94,92,126,83,84,85,97,87,88,115]

theorem node137 : Proves ledger selector137 := by
  refine divide (g := {10,6,0,2,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node131 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node132 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node133 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node134 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node135 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node136 (by decide +kernel)

def selector138 : Fin 13 → Fin 227 := ![77,78,79,127,94,114,83,84,85,97,105,88,115]

def test138 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node138 : Proves ledger selector138 :=
  PaidTree.accepted (P := test138) (by decide +kernel)

def selector139 : Fin 13 → Fin 227 := ![77,78,79,127,94,114,105,84,85,97,87,88,115]

def test139 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node139 : Proves ledger selector139 :=
  PaidTree.accepted (P := test139) (by decide +kernel)

def selector140 : Fin 13 → Fin 227 := ![105,78,79,127,94,114,83,84,85,97,87,88,115]

def test140 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node140 : Proves ledger selector140 :=
  PaidTree.accepted (P := test140) (by decide +kernel)

def selector141 : Fin 13 → Fin 227 := ![77,78,105,127,94,114,83,84,85,97,87,88,115]

def test141 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node141 : Proves ledger selector141 :=
  PaidTree.accepted (P := test141) (by decide +kernel)

def selector142 : Fin 13 → Fin 227 := ![77,78,79,127,94,114,83,84,105,97,87,88,115]

def test142 : PaidTree.Plan ledger 13 :=
  (.endCut face163)

theorem node142 : Proves ledger selector142 :=
  PaidTree.accepted (P := test142) (by decide +kernel)

def selector143 : Fin 13 → Fin 227 := ![77,105,79,127,94,114,83,84,85,97,87,88,115]

def test143 : PaidTree.Plan ledger 13 :=
  (.endCut face157)

theorem node143 : Proves ledger selector143 :=
  PaidTree.accepted (P := test143) (by decide +kernel)

def selector144 : Fin 13 → Fin 227 := ![77,78,79,127,94,114,83,84,85,97,87,88,115]

theorem node144 : Proves ledger selector144 := by
  refine divide (g := {10,6,0,2,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node138 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node139 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node140 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node141 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node142 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node143 (by decide +kernel)

def selector145 : Fin 13 → Fin 227 := ![77,78,79,118,127,114,83,84,85,97,107,88,115]

def test145 : PaidTree.Plan ledger 13 :=
  (.endCut face111)

theorem node145 : Proves ledger selector145 :=
  PaidTree.accepted (P := test145) (by decide +kernel)

def selector146 : Fin 13 → Fin 227 := ![77,78,79,118,127,114,107,84,85,97,87,88,115]

def test146 : PaidTree.Plan ledger 13 :=
  (.endCut face159)

theorem node146 : Proves ledger selector146 :=
  PaidTree.accepted (P := test146) (by decide +kernel)

def selector147 : Fin 13 → Fin 227 := ![77,78,107,118,127,114,83,84,85,97,87,88,115]

def test147 : PaidTree.Plan ledger 13 :=
  (.endCut face160)

theorem node147 : Proves ledger selector147 :=
  PaidTree.accepted (P := test147) (by decide +kernel)

def selector148 : Fin 13 → Fin 227 := ![107,78,79,118,127,114,83,84,85,97,87,88,115]

def test148 : PaidTree.Plan ledger 13 :=
  (.endCut face161)

theorem node148 : Proves ledger selector148 :=
  PaidTree.accepted (P := test148) (by decide +kernel)

def selector149 : Fin 13 → Fin 227 := ![77,78,79,118,127,114,83,84,107,97,87,88,115]

def test149 : PaidTree.Plan ledger 13 :=
  (.fork r43 1 8 (.endCut face162) (.endCut face163))

theorem node149 : Proves ledger selector149 :=
  PaidTree.accepted (P := test149) (by decide +kernel)

def selector150 : Fin 13 → Fin 227 := ![77,78,79,118,127,114,83,84,85,97,87,88,115]

theorem node150 : Proves ledger selector150 := by
  refine divide (g := {10,6,2,0,8}) (t := 107) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 107) node145 (by decide +kernel)
  · exact take_child (i := 6) (t := 107) node146 (by decide +kernel)
  · exact take_child (i := 2) (t := 107) node147 (by decide +kernel)
  · exact take_child (i := 0) (t := 107) node148 (by decide +kernel)
  · exact take_child (i := 8) (t := 107) node149 (by decide +kernel)

def selector151 : Fin 13 → Fin 227 := ![77,78,79,90,94,118,99,84,85,97,87,88,115]

def test151 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node151 : Proves ledger selector151 :=
  PaidTree.accepted (P := test151) (by decide +kernel)

def selector152 : Fin 13 → Fin 227 := ![77,78,79,90,94,118,83,84,85,97,99,88,115]

def test152 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node152 : Proves ledger selector152 :=
  PaidTree.accepted (P := test152) (by decide +kernel)

def selector153 : Fin 13 → Fin 227 := ![77,78,79,99,94,127,83,84,85,97,105,88,115]

def test153 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node153 : Proves ledger selector153 :=
  PaidTree.accepted (P := test153) (by decide +kernel)

def selector154 : Fin 13 → Fin 227 := ![77,78,79,99,94,127,105,84,85,97,87,88,115]

def test154 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node154 : Proves ledger selector154 :=
  PaidTree.accepted (P := test154) (by decide +kernel)

def selector155 : Fin 13 → Fin 227 := ![105,78,79,99,94,127,83,84,85,97,87,88,115]

def test155 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node155 : Proves ledger selector155 :=
  PaidTree.accepted (P := test155) (by decide +kernel)

def selector156 : Fin 13 → Fin 227 := ![77,78,105,99,94,127,83,84,85,97,87,88,115]

def test156 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node156 : Proves ledger selector156 :=
  PaidTree.accepted (P := test156) (by decide +kernel)

def selector157 : Fin 13 → Fin 227 := ![77,78,79,99,94,127,83,84,105,97,87,88,115]

def test157 : PaidTree.Plan ledger 13 :=
  (.endCut face163)

theorem node157 : Proves ledger selector157 :=
  PaidTree.accepted (P := test157) (by decide +kernel)

def selector158 : Fin 13 → Fin 227 := ![77,105,79,99,94,127,83,84,85,97,87,88,115]

def test158 : PaidTree.Plan ledger 13 :=
  (.endCut face157)

theorem node158 : Proves ledger selector158 :=
  PaidTree.accepted (P := test158) (by decide +kernel)

def selector159 : Fin 13 → Fin 227 := ![77,78,79,99,94,127,83,84,85,97,87,88,115]

theorem node159 : Proves ledger selector159 := by
  refine divide (g := {10,6,0,2,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node153 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node154 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node155 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node156 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node157 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node158 (by decide +kernel)

def selector160 : Fin 13 → Fin 227 := ![77,78,79,99,127,118,83,84,85,97,105,88,115]

def test160 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node160 : Proves ledger selector160 :=
  PaidTree.accepted (P := test160) (by decide +kernel)

def selector161 : Fin 13 → Fin 227 := ![77,78,79,99,127,118,105,84,85,97,87,88,115]

def test161 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node161 : Proves ledger selector161 :=
  PaidTree.accepted (P := test161) (by decide +kernel)

def selector162 : Fin 13 → Fin 227 := ![105,78,79,99,127,118,83,84,85,97,87,88,115]

def test162 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node162 : Proves ledger selector162 :=
  PaidTree.accepted (P := test162) (by decide +kernel)

def selector163 : Fin 13 → Fin 227 := ![77,78,105,99,127,118,83,84,85,97,87,88,115]

def test163 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node163 : Proves ledger selector163 :=
  PaidTree.accepted (P := test163) (by decide +kernel)

def selector164 : Fin 13 → Fin 227 := ![77,78,79,99,127,118,83,84,105,97,87,88,115]

def test164 : PaidTree.Plan ledger 13 :=
  (.endCut face163)

theorem node164 : Proves ledger selector164 :=
  PaidTree.accepted (P := test164) (by decide +kernel)

def selector165 : Fin 13 → Fin 227 := ![77,105,79,99,127,118,83,84,85,97,87,88,115]

def test165 : PaidTree.Plan ledger 13 :=
  (.endCut face171)

theorem node165 : Proves ledger selector165 :=
  PaidTree.accepted (P := test165) (by decide +kernel)

def selector166 : Fin 13 → Fin 227 := ![77,78,79,99,127,118,83,84,85,97,87,88,115]

theorem node166 : Proves ledger selector166 := by
  refine divide (g := {10,6,0,2,8,1}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 105) node160 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node161 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node162 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node163 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node164 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node165 (by decide +kernel)

def selector167 : Fin 13 → Fin 227 := ![77,78,79,99,94,118,83,84,85,97,87,88,115]

def test167 : PaidTree.Plan ledger 13 :=
  (.fork r44 5 4 (.proved selector159 node159) (.proved selector166 node166))

theorem node167 : Proves ledger selector167 :=
  PaidTree.accepted (P := test167) (by decide +kernel)

def selector168 : Fin 13 → Fin 227 := ![99,78,79,90,94,118,83,84,85,97,87,88,115]

def test168 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node168 : Proves ledger selector168 :=
  PaidTree.accepted (P := test168) (by decide +kernel)

def selector169 : Fin 13 → Fin 227 := ![77,78,99,90,94,118,83,84,85,97,87,88,115]

def test169 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node169 : Proves ledger selector169 :=
  PaidTree.accepted (P := test169) (by decide +kernel)

def selector170 : Fin 13 → Fin 227 := ![77,99,79,90,94,118,83,84,85,97,87,88,115]

def test170 : PaidTree.Plan ledger 13 :=
  (.endCut face173)

theorem node170 : Proves ledger selector170 :=
  PaidTree.accepted (P := test170) (by decide +kernel)

def selector171 : Fin 13 → Fin 227 := ![77,78,79,90,94,118,83,84,99,97,87,88,115]

def test171 : PaidTree.Plan ledger 13 :=
  (.endCut face174)

theorem node171 : Proves ledger selector171 :=
  PaidTree.accepted (P := test171) (by decide +kernel)

def selector172 : Fin 13 → Fin 227 := ![77,78,79,90,94,118,83,84,85,97,87,88,115]

theorem node172 : Proves ledger selector172 := by
  refine divide (g := {6,10,3,0,2,1,8}) (t := 99) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 99) node151 (by decide +kernel)
  · exact take_child (i := 10) (t := 99) node152 (by decide +kernel)
  · exact take_child (i := 3) (t := 99) node167 (by decide +kernel)
  · exact take_child (i := 0) (t := 99) node168 (by decide +kernel)
  · exact take_child (i := 2) (t := 99) node169 (by decide +kernel)
  · exact take_child (i := 1) (t := 99) node170 (by decide +kernel)
  · exact take_child (i := 8) (t := 99) node171 (by decide +kernel)

def selector173 : Fin 13 → Fin 227 := ![77,78,79,130,104,95,105,84,85,97,87,88,98]

def test173 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node173 : Proves ledger selector173 :=
  PaidTree.accepted (P := test173) (by decide +kernel)

def selector174 : Fin 13 → Fin 227 := ![77,78,79,130,104,95,83,84,85,97,105,88,98]

def test174 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node174 : Proves ledger selector174 :=
  PaidTree.accepted (P := test174) (by decide +kernel)

def selector175 : Fin 13 → Fin 227 := ![77,78,105,130,104,95,83,84,85,97,87,88,98]

def test175 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node175 : Proves ledger selector175 :=
  PaidTree.accepted (P := test175) (by decide +kernel)

def selector176 : Fin 13 → Fin 227 := ![105,78,79,130,104,95,83,84,85,97,87,88,98]

def test176 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node176 : Proves ledger selector176 :=
  PaidTree.accepted (P := test176) (by decide +kernel)

def selector177 : Fin 13 → Fin 227 := ![77,105,79,130,104,95,83,84,85,97,87,88,98]

def test177 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node177 : Proves ledger selector177 :=
  PaidTree.accepted (P := test177) (by decide +kernel)

def selector178 : Fin 13 → Fin 227 := ![77,78,79,130,104,95,83,84,105,97,87,88,98]

def test178 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node178 : Proves ledger selector178 :=
  PaidTree.accepted (P := test178) (by decide +kernel)

def selector179 : Fin 13 → Fin 227 := ![77,78,79,130,104,95,83,84,85,97,87,88,98]

theorem node179 : Proves ledger selector179 := by
  refine divide (g := {6,10,2,0,1,8}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 105) node173 (by decide +kernel)
  · exact take_child (i := 10) (t := 105) node174 (by decide +kernel)
  · exact take_child (i := 2) (t := 105) node175 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node176 (by decide +kernel)
  · exact take_child (i := 1) (t := 105) node177 (by decide +kernel)
  · exact take_child (i := 8) (t := 105) node178 (by decide +kernel)

def selector180 : Fin 13 → Fin 227 := ![77,78,79,102,130,95,113,84,85,97,87,88,98]

def test180 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node180 : Proves ledger selector180 :=
  PaidTree.accepted (P := test180) (by decide +kernel)

def selector181 : Fin 13 → Fin 227 := ![77,78,79,102,130,95,83,84,85,97,113,88,98]

def test181 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node181 : Proves ledger selector181 :=
  PaidTree.accepted (P := test181) (by decide +kernel)

def selector182 : Fin 13 → Fin 227 := ![77,78,113,102,130,95,83,84,85,97,87,88,98]

def test182 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node182 : Proves ledger selector182 :=
  PaidTree.accepted (P := test182) (by decide +kernel)

def selector183 : Fin 13 → Fin 227 := ![113,78,79,102,130,95,83,84,85,97,87,88,98]

def test183 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node183 : Proves ledger selector183 :=
  PaidTree.accepted (P := test183) (by decide +kernel)

def selector184 : Fin 13 → Fin 227 := ![77,113,79,102,130,95,83,84,85,97,87,88,98]

def test184 : PaidTree.Plan ledger 13 :=
  (.endCut face220)

theorem node184 : Proves ledger selector184 :=
  PaidTree.accepted (P := test184) (by decide +kernel)

def selector185 : Fin 13 → Fin 227 := ![77,78,79,102,130,95,83,84,113,97,87,88,98]

def test185 : PaidTree.Plan ledger 13 :=
  (.endCut face221)

theorem node185 : Proves ledger selector185 :=
  PaidTree.accepted (P := test185) (by decide +kernel)

def selector186 : Fin 13 → Fin 227 := ![77,78,79,113,130,95,132,84,85,97,87,88,98]

def test186 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node186 : Proves ledger selector186 :=
  PaidTree.accepted (P := test186) (by decide +kernel)

def selector187 : Fin 13 → Fin 227 := ![77,78,132,113,130,95,83,84,85,97,87,88,98]

def test187 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node187 : Proves ledger selector187 :=
  PaidTree.accepted (P := test187) (by decide +kernel)

def selector188 : Fin 13 → Fin 227 := ![77,78,79,113,130,95,83,84,85,97,132,88,98]

def test188 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node188 : Proves ledger selector188 :=
  PaidTree.accepted (P := test188) (by decide +kernel)

def selector189 : Fin 13 → Fin 227 := ![132,78,79,113,130,95,83,84,85,97,87,88,98]

def test189 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node189 : Proves ledger selector189 :=
  PaidTree.accepted (P := test189) (by decide +kernel)

def selector190 : Fin 13 → Fin 227 := ![77,78,79,113,132,95,100,84,85,97,87,88,98]

def test190 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node190 : Proves ledger selector190 :=
  PaidTree.accepted (P := test190) (by decide +kernel)

def selector191 : Fin 13 → Fin 227 := ![77,78,79,113,132,95,83,84,85,97,100,88,98]

def test191 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node191 : Proves ledger selector191 :=
  PaidTree.accepted (P := test191) (by decide +kernel)

def selector192 : Fin 13 → Fin 227 := ![77,78,100,113,132,95,83,84,85,97,87,88,98]

def test192 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node192 : Proves ledger selector192 :=
  PaidTree.accepted (P := test192) (by decide +kernel)

def selector193 : Fin 13 → Fin 227 := ![77,78,79,113,132,100,83,84,85,97,87,88,98]

def test193 : PaidTree.Plan ledger 13 :=
  (.endCut face191)

theorem node193 : Proves ledger selector193 :=
  PaidTree.accepted (P := test193) (by decide +kernel)

def selector194 : Fin 13 → Fin 227 := ![77,100,79,113,132,95,83,84,85,97,87,88,98]

def test194 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node194 : Proves ledger selector194 :=
  PaidTree.accepted (P := test194) (by decide +kernel)

def selector195 : Fin 13 → Fin 227 := ![77,78,79,113,132,95,83,84,100,97,87,88,98]

def test195 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node195 : Proves ledger selector195 :=
  PaidTree.accepted (P := test195) (by decide +kernel)

def selector196 : Fin 13 → Fin 227 := ![100,78,79,113,132,95,83,84,85,97,87,88,98]

def test196 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node196 : Proves ledger selector196 :=
  PaidTree.accepted (P := test196) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
