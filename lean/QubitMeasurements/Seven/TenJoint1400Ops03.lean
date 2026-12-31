import QubitMeasurements.Seven.TenJoint1400Ops02

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1400
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector401 : Fin 14 → Fin 50 := ![38,20,14,28,3,4,5,15,7,9,10,22,12,13]

theorem node401 : Proves ledger selector401 := by
  refine divide (g := {6,4,2}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 23) node398 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node399 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node400 (by decide +kernel)

def selector402 : Fin 14 → Fin 50 := ![33,20,14,28,3,4,5,15,7,9,10,22,12,13]

theorem node402 : Proves ledger selector402 := by
  refine divide (g := {6,4,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node396 (by decide +kernel)
  · exact take_child (i := 4) (t := 38) node397 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node401 (by decide +kernel)

def selector403 : Fin 14 → Fin 50 := ![33,20,14,2,3,4,5,15,7,9,10,22,12,13]

theorem node403 : Proves ledger selector403 := by
  refine divide (g := {6,4,3}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 28) node394 (by decide +kernel)
  · exact take_child (i := 4) (t := 28) node395 (by decide +kernel)
  · exact take_child (i := 3) (t := 28) node402 (by decide +kernel)

def selector404 : Fin 14 → Fin 50 := ![33,29,14,15,3,4,38,6,7,9,10,22,12,13]

def test404 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node404 : Proves ledger selector404 :=
  PaidTree.accepted (P := test404) (by decide +kernel)

def selector405 : Fin 14 → Fin 50 := ![33,29,14,15,38,4,5,6,7,9,10,22,12,13]

def test405 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node405 : Proves ledger selector405 :=
  PaidTree.accepted (P := test405) (by decide +kernel)

def selector406 : Fin 14 → Fin 50 := ![38,29,14,15,3,4,5,6,7,9,10,22,12,13]

def test406 : PaidTree.Plan ledger 14 :=
  (.fork r20 6 11 (.endCut face133) (.endCut face147))

theorem node406 : Proves ledger selector406 :=
  PaidTree.accepted (P := test406) (by decide +kernel)

def selector407 : Fin 14 → Fin 50 := ![33,29,14,15,3,4,5,6,7,9,10,22,12,13]

theorem node407 : Proves ledger selector407 := by
  refine divide (g := {6,4,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node404 (by decide +kernel)
  · exact take_child (i := 4) (t := 38) node405 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node406 (by decide +kernel)

def selector408 : Fin 14 → Fin 50 := ![33,20,14,15,3,4,47,6,7,9,10,29,12,13]

def test408 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node408 : Proves ledger selector408 :=
  PaidTree.accepted (P := test408) (by decide +kernel)

def selector409 : Fin 14 → Fin 50 := ![33,20,14,15,47,4,5,6,7,9,10,29,12,13]

def test409 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node409 : Proves ledger selector409 :=
  PaidTree.accepted (P := test409) (by decide +kernel)

def selector410 : Fin 14 → Fin 50 := ![33,20,47,15,3,4,5,6,7,9,10,29,12,13]

def test410 : PaidTree.Plan ledger 14 :=
  (.endCut face150)

theorem node410 : Proves ledger selector410 :=
  PaidTree.accepted (P := test410) (by decide +kernel)

def selector411 : Fin 14 → Fin 50 := ![33,20,14,15,3,4,5,6,7,47,10,29,12,13]

def test411 : PaidTree.Plan ledger 14 :=
  (.fork r0 2 13 (.endCut face150) (.endCut face151))

theorem node411 : Proves ledger selector411 :=
  PaidTree.accepted (P := test411) (by decide +kernel)

def selector412 : Fin 14 → Fin 50 := ![33,20,14,15,3,4,5,6,7,9,10,29,12,13]

theorem node412 : Proves ledger selector412 := by
  refine divide (g := {6,4,2,9}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 47) node408 (by decide +kernel)
  · exact take_child (i := 4) (t := 47) node409 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node410 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node411 (by decide +kernel)

def selector413 : Fin 14 → Fin 50 := ![33,0,14,15,3,4,30,6,7,9,10,11,12,22]

def test413 : PaidTree.Plan ledger 14 :=
  (.fork r5 1 11 (.fork r13 7 11 (.endCut face154) (.endCut face133)) (.endCut face100))

theorem node413 : Proves ledger selector413 :=
  PaidTree.accepted (P := test413) (by decide +kernel)

def selector414 : Fin 14 → Fin 50 := ![33,29,14,15,3,4,38,30,7,9,10,11,12,22]

def test414 : PaidTree.Plan ledger 14 :=
  (.endCut face154)

theorem node414 : Proves ledger selector414 :=
  PaidTree.accepted (P := test414) (by decide +kernel)

def selector415 : Fin 14 → Fin 50 := ![33,29,14,15,38,4,5,30,7,9,10,11,12,22]

def test415 : PaidTree.Plan ledger 14 :=
  (.endCut face155)

theorem node415 : Proves ledger selector415 :=
  PaidTree.accepted (P := test415) (by decide +kernel)

def selector416 : Fin 14 → Fin 50 := ![38,29,14,15,3,4,23,30,7,9,10,11,12,22]

def test416 : PaidTree.Plan ledger 14 :=
  (.endCut face135)

theorem node416 : Proves ledger selector416 :=
  PaidTree.accepted (P := test416) (by decide +kernel)

def selector417 : Fin 14 → Fin 50 := ![38,29,14,15,23,4,5,30,7,9,10,11,12,22]

def test417 : PaidTree.Plan ledger 14 :=
  (.endCut face155)

theorem node417 : Proves ledger selector417 :=
  PaidTree.accepted (P := test417) (by decide +kernel)

def selector418 : Fin 14 → Fin 50 := ![38,29,23,15,3,4,5,30,7,9,10,11,12,22]

def test418 : PaidTree.Plan ledger 14 :=
  (.endCut face141)

theorem node418 : Proves ledger selector418 :=
  PaidTree.accepted (P := test418) (by decide +kernel)

def selector419 : Fin 14 → Fin 50 := ![38,29,14,15,3,4,5,30,7,9,10,11,12,22]

theorem node419 : Proves ledger selector419 := by
  refine divide (g := {6,4,2}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 23) node416 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node417 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node418 (by decide +kernel)

def selector420 : Fin 14 → Fin 50 := ![33,29,14,15,3,4,5,30,7,9,10,11,12,22]

theorem node420 : Proves ledger selector420 := by
  refine divide (g := {6,4,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node414 (by decide +kernel)
  · exact take_child (i := 4) (t := 38) node415 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node419 (by decide +kernel)

def selector421 : Fin 14 → Fin 50 := ![33,0,14,15,3,4,38,30,7,9,10,11,12,29]

def test421 : PaidTree.Plan ledger 14 :=
  (.endCut face154)

theorem node421 : Proves ledger selector421 :=
  PaidTree.accepted (P := test421) (by decide +kernel)

def selector422 : Fin 14 → Fin 50 := ![33,0,14,15,38,4,5,30,7,9,10,11,12,29]

def test422 : PaidTree.Plan ledger 14 :=
  (.endCut face155)

theorem node422 : Proves ledger selector422 :=
  PaidTree.accepted (P := test422) (by decide +kernel)

def selector423 : Fin 14 → Fin 50 := ![38,0,14,15,3,4,5,30,7,9,10,11,12,29]

def test423 : PaidTree.Plan ledger 14 :=
  (.endCut face35)

theorem node423 : Proves ledger selector423 :=
  PaidTree.accepted (P := test423) (by decide +kernel)

def selector424 : Fin 14 → Fin 50 := ![33,0,14,15,3,4,5,30,7,9,10,11,12,29]

theorem node424 : Proves ledger selector424 := by
  refine divide (g := {6,4,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node421 (by decide +kernel)
  · exact take_child (i := 4) (t := 38) node422 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node423 (by decide +kernel)

def selector425 : Fin 14 → Fin 50 := ![33,0,14,15,3,4,5,30,7,9,10,11,12,22]

def test425 : PaidTree.Plan ledger 14 :=
  (.fork r6 1 13 (.proved selector420 node420) (.proved selector424 node424))

theorem node425 : Proves ledger selector425 :=
  PaidTree.accepted (P := test425) (by decide +kernel)

def selector426 : Fin 14 → Fin 50 := ![33,0,14,15,30,4,5,6,7,9,10,11,12,22]

def test426 : PaidTree.Plan ledger 14 :=
  (.fork r4 6 11 (.fork r5 1 11 (.fork r13 7 11 (.endCut face155) (.endCut face133)) (.endCut face26)) (.endCut face26))

theorem node426 : Proves ledger selector426 :=
  PaidTree.accepted (P := test426) (by decide +kernel)

def selector427 : Fin 14 → Fin 50 := ![33,0,14,15,3,4,5,6,7,9,10,11,12,22]

theorem node427 : Proves ledger selector427 := by
  refine divide (g := {6,7,4}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 30) node413 (by decide +kernel)
  · exact take_child (i := 7) (t := 30) node425 (by decide +kernel)
  · exact take_child (i := 4) (t := 30) node426 (by decide +kernel)

def selector428 : Fin 14 → Fin 50 := ![33,0,1,2,3,4,5,6,7,9,10,11,12,13]

def test428 : PaidTree.Plan ledger 14 :=
  (.fork r29 1 2 (.fork r30 3 7 (.proved selector367 node367) (.proved selector386 node386)) (.fork r8 7 3 (.fork r1 1 13 (.fork r2 13 11 (.fork r4 6 11 (.endCut face140) (.proved selector393 node393)) (.proved selector403 node403)) (.fork r4 6 11 (.endCut face145) (.endCut face146))) (.fork r7 11 13 (.fork r6 1 11 (.proved selector407 node407) (.fork r1 1 13 (.proved selector412 node412) (.endCut face93))) (.proved selector427 node427))))

theorem node428 : Proves ledger selector428 :=
  PaidTree.accepted (P := test428) (by decide +kernel)

def selector429 : Fin 14 → Fin 50 := ![48,0,1,3,4,5,6,7,8,9,49,10,12,13]

def test429 : PaidTree.Plan ledger 14 :=
  (.fork r12 2 1 (.fork r15 5 3 (.endCut face158) (.endCut face159)) (.fork r15 5 3 (.endCut face160) (.endCut face161)))

theorem node429 : Proves ledger selector429 :=
  PaidTree.accepted (P := test429) (by decide +kernel)

def selector430 : Fin 14 → Fin 50 := ![33,48,0,3,4,5,6,7,8,9,49,10,12,13]

def test430 : PaidTree.Plan ledger 14 :=
  (.fork r23 3 5 (.endCut face159) (.endCut face162))

theorem node430 : Proves ledger selector430 :=
  PaidTree.accepted (P := test430) (by decide +kernel)

def selector431 : Fin 14 → Fin 50 := ![33,48,0,1,4,5,6,7,8,9,49,10,12,13]

def test431 : PaidTree.Plan ledger 14 :=
  (.fork r12 3 2 (.endCut face159) (.endCut face163))

theorem node431 : Proves ledger selector431 :=
  PaidTree.accepted (P := test431) (by decide +kernel)

def selector432 : Fin 14 → Fin 50 := ![33,48,0,1,3,5,6,7,8,9,49,10,12,13]

def test432 : PaidTree.Plan ledger 14 :=
  (.fork r23 4 5 (.fork r29 2 3 (.endCut face164) (.endCut face159)) (.fork r29 2 3 (.endCut face165) (.endCut face166)))

theorem node432 : Proves ledger selector432 :=
  PaidTree.accepted (P := test432) (by decide +kernel)

def selector433 : Fin 14 → Fin 50 := ![33,48,0,1,3,4,5,6,8,9,49,10,12,13]

def test433 : PaidTree.Plan ledger 14 :=
  (.fork r29 2 3 (.fork r15 6 4 (.endCut face167) (.endCut face168)) (.fork r15 6 4 (.endCut face169) (.endCut face159)))

theorem node433 : Proves ledger selector433 :=
  PaidTree.accepted (P := test433) (by decide +kernel)

def selector434 : Fin 14 → Fin 50 := ![33,48,0,1,3,4,5,6,7,9,49,10,12,13]

def test434 : PaidTree.Plan ledger 14 :=
  (.fork r29 2 3 (.fork r15 6 4 (.endCut face170) (.endCut face149)) (.fork r15 6 4 (.endCut face171) (.endCut face159)))

theorem node434 : Proves ledger selector434 :=
  PaidTree.accepted (P := test434) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1400
