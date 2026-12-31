import QubitMeasurements.Seven.TenJoint1528Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector35 : Fin 12 → Fin 76 := ![0,1,2,3,4,5,6,7,8,9,10,11]

def test35 : PaidTree.Plan ledger 12 :=
  (.fork r20 1 0 (.fork r19 11 0 (.fork r14 10 8 (.fork r6 10 0 (.fork r4 11 0 (.proved selector6 node6) (.proved selector13 node13)) (.proved selector20 node20)) (.fork r13 10 0 (.fork r9 10 1 (.fork r6 8 0 (.fork r4 11 0 (.fork r8 10 6 (.fork r1 8 0 (.fork r7 10 0 (.endCut face4) (.endCut face13)) (.fork r0 9 6 (.endCut face5) (.endCut face17))) (.endCut face0)) (.fork r3 2 1 (.endCut face11) (.endCut face12))) (.fork r5 8 1 (.fork r3 2 1 (.endCut face11) (.endCut face12)) (.endCut face26))) (.fork r4 11 0 (.endCut face25) (.endCut face26))) (.fork r12 10 1 (.fork r5 8 1 (.fork r11 1 0 (.endCut face26) (.fork r10 10 1 (.fork r3 2 1 (.endCut face11) (.endCut face12)) (.endCut face26))) (.endCut face26)) (.endCut face26)))) (.fork r2 0 1 (.proved selector27 node27) (.endCut face26))) (.proved selector34 node34))

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 12 → Fin 76 := ![33,0,2,3,4,5,6,7,8,9,10,11]

def test36 : PaidTree.Plan ledger 12 :=
  (.fork r19 11 1 (.fork r13 10 1 (.fork r4 11 1 (.endCut face25) (.endCut face26)) (.endCut face26)) (.endCut face26))

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 12 → Fin 76 := ![33,0,12,2,4,35,6,7,8,9,17,14]

def test37 : PaidTree.Plan ledger 12 :=
  (.fork r21 5 1 (.endCut face27) (.endCut face28))

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 12 → Fin 76 := ![33,0,35,2,4,5,6,7,8,9,17,14]

def test38 : PaidTree.Plan ledger 12 :=
  (.fork r4 11 1 (.endCut face44) (.endCut face30))

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 12 → Fin 76 := ![33,0,12,2,35,5,6,7,8,9,17,14]

def test39 : PaidTree.Plan ledger 12 :=
  (.fork r4 11 1 (.endCut face31) (.endCut face32))

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 12 → Fin 76 := ![33,0,12,2,4,5,6,35,8,9,17,14]

def test40 : PaidTree.Plan ledger 12 :=
  (.fork r4 11 1 (.fork r23 10 7 (.fork r22 8 7 (.endCut face33) (.endCut face120)) (.endCut face120)) (.fork r25 11 7 (.fork r24 7 0 (.endCut face122) (.endCut face36)) (.endCut face122)))

theorem node40 : Proves ledger selector40 :=
  PaidTree.accepted (P := test40) (by decide +kernel)

def selector41 : Fin 12 → Fin 76 := ![33,0,12,2,4,5,35,7,8,9,17,14]

def test41 : PaidTree.Plan ledger 12 :=
  (.fork r4 11 1 (.fork r26 11 2 (.endCut face38) (.endCut face44)) (.fork r25 11 6 (.endCut face39) (.fork r2 11 2 (.endCut face71) (.endCut face26))))

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 12 → Fin 76 := ![33,0,12,2,4,5,6,7,8,9,17,14]

theorem node42 : Proves ledger selector42 := by
  refine divide (g := {5,2,4,7,6}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 35) node37 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node38 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node39 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node40 (by decide +kernel)
  · exact take_child (i := 6) (t := 35) node41 (by decide +kernel)

def selector43 : Fin 12 → Fin 76 := ![33,0,12,16,4,35,6,7,17,9,40,14]

def test43 : PaidTree.Plan ledger 12 :=
  (.endCut face41)

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 12 → Fin 76 := ![33,0,12,16,35,5,6,7,17,9,40,14]

def test44 : PaidTree.Plan ledger 12 :=
  (.fork r4 11 1 (.endCut face42) (.endCut face32))

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 12 → Fin 76 := ![33,0,35,16,4,5,6,7,17,9,40,14]

def test45 : PaidTree.Plan ledger 12 :=
  (.fork r4 11 1 (.endCut face44) (.fork r27 11 3 (.endCut face45) (.endCut face30)))

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 12 → Fin 76 := ![33,0,12,16,4,5,35,7,17,9,40,14]

def test46 : PaidTree.Plan ledger 12 :=
  (.fork r4 11 1 (.endCut face46) (.fork r27 11 3 (.endCut face39) (.fork r25 11 6 (.endCut face39) (.endCut face47))))

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 12 → Fin 76 := ![33,0,12,16,4,5,6,35,17,9,40,14]

def test47 : PaidTree.Plan ledger 12 :=
  (.fork r4 11 1 (.fork r28 10 7 (.fork r23 8 7 (.endCut face33) (.endCut face120)) (.endCut face120)) (.fork r28 10 7 (.fork r29 7 3 (.endCut face49) (.endCut face50)) (.endCut face122)))

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 12 → Fin 76 := ![33,0,12,16,4,5,6,7,17,9,40,14]

theorem node48 : Proves ledger selector48 := by
  refine divide (g := {5,4,2,6,7}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 35) node43 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node44 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node45 (by decide +kernel)
  · exact take_child (i := 6) (t := 35) node46 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node47 (by decide +kernel)

def selector49 : Fin 12 → Fin 76 := ![33,40,12,2,4,35,6,7,17,9,24,14]

def test49 : PaidTree.Plan ledger 12 :=
  (.endCut face28)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 12 → Fin 76 := ![33,40,35,2,4,5,6,7,17,9,24,14]

def test50 : PaidTree.Plan ledger 12 :=
  (.endCut face30)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 12 → Fin 76 := ![33,40,12,2,4,5,35,7,17,9,24,14]

def test51 : PaidTree.Plan ledger 12 :=
  (.fork r25 11 6 (.endCut face39) (.fork r2 11 2 (.endCut face71) (.endCut face26)))

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 12 → Fin 76 := ![33,40,12,2,35,5,6,7,17,9,24,14]

def test52 : PaidTree.Plan ledger 12 :=
  (.endCut face32)

theorem node52 : Proves ledger selector52 :=
  PaidTree.accepted (P := test52) (by decide +kernel)

def selector53 : Fin 12 → Fin 76 := ![33,40,12,2,4,5,6,35,17,9,24,14]

def test53 : PaidTree.Plan ledger 12 :=
  (.fork r24 7 0 (.endCut face122) (.fork r25 11 7 (.endCut face52) (.endCut face122)))

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)

def selector54 : Fin 12 → Fin 76 := ![33,40,12,2,4,5,6,7,17,9,24,14]

theorem node54 : Proves ledger selector54 := by
  refine divide (g := {5,2,6,4,7}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 35) node49 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node50 (by decide +kernel)
  · exact take_child (i := 6) (t := 35) node51 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node52 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node53 (by decide +kernel)

def selector55 : Fin 12 → Fin 76 := ![33,23,35,2,4,5,6,7,8,9,10,14]

def test55 : PaidTree.Plan ledger 12 :=
  (.fork r24 2 0 (.endCut face26) (.endCut face54))

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 12 → Fin 76 := ![33,23,12,2,35,5,6,7,8,9,10,14]

def test56 : PaidTree.Plan ledger 12 :=
  (.fork r32 10 4 (.fork r24 4 0 (.endCut face8) (.endCut face61)) (.endCut face8))

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 12 → Fin 76 := ![33,23,12,2,4,35,6,7,8,9,10,14]

def test57 : PaidTree.Plan ledger 12 :=
  (.fork r24 5 0 (.endCut face59) (.endCut face60))

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 12 → Fin 76 := ![33,23,12,2,4,5,35,7,8,9,10,14]

def test58 : PaidTree.Plan ledger 12 :=
  (.fork r25 11 6 (.fork r32 10 6 (.endCut face39) (.endCut face71)) (.fork r2 11 2 (.endCut face71) (.endCut face26)))

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 12 → Fin 76 := ![33,23,12,2,4,5,6,35,8,9,10,14]

def test59 : PaidTree.Plan ledger 12 :=
  (.fork r32 10 7 (.fork r34 7 1 (.endCut face122) (.fork r24 7 0 (.endCut face122) (.fork r33 10 7 (.fork r25 11 7 (.endCut face36) (.endCut face122)) (.endCut face122)))) (.fork r12 10 2 (.endCut face122) (.endCut face26)))

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 12 → Fin 76 := ![33,23,12,2,4,5,6,7,8,9,10,14]

theorem node60 : Proves ledger selector60 := by
  refine divide (g := {2,4,5,6,7}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 35) node55 (by decide +kernel)
  · exact take_child (i := 4) (t := 35) node56 (by decide +kernel)
  · exact take_child (i := 5) (t := 35) node57 (by decide +kernel)
  · exact take_child (i := 6) (t := 35) node58 (by decide +kernel)
  · exact take_child (i := 7) (t := 35) node59 (by decide +kernel)

def selector61 : Fin 12 → Fin 76 := ![33,14,35,2,4,5,6,7,8,9,10,11]

def test61 : PaidTree.Plan ledger 12 :=
  (.fork r35 11 2 (.fork r24 2 0 (.endCut face26) (.endCut face54)) (.endCut face26))

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 12 → Fin 76 := ![33,14,12,2,4,35,6,7,8,9,10,11]

def test62 : PaidTree.Plan ledger 12 :=
  (.fork r24 5 0 (.endCut face59) (.endCut face60))

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 12 → Fin 76 := ![33,14,12,2,35,5,6,7,8,9,10,11]

def test63 : PaidTree.Plan ledger 12 :=
  (.fork r32 10 4 (.fork r24 4 0 (.endCut face8) (.endCut face61)) (.endCut face8))

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 12 → Fin 76 := ![33,14,12,2,4,5,35,7,8,9,10,11]

def test64 : PaidTree.Plan ledger 12 :=
  (.fork r35 11 6 (.fork r39 11 6 (.fork r24 6 0 (.fork r37 2 1 (.endCut face26) (.fork r36 11 2 (.endCut face71) (.endCut face26))) (.fork r37 2 1 (.endCut face54) (.fork r32 10 6 (.endCut face70) (.endCut face63)))) (.fork r38 11 2 (.fork r37 2 1 (.endCut face26) (.fork r36 6 2 (.endCut face71) (.endCut face26))) (.endCut face26))) (.fork r16 11 2 (.fork r40 11 2 (.fork r38 6 2 (.fork r37 2 1 (.endCut face26) (.endCut face71)) (.endCut face26)) (.endCut face26)) (.endCut face26)))

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
