import QubitMeasurements.Seven.TenJoint162Ops02

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint162
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector411 : Fin 19 → Fin 89 := ![66,0,81,2,3,4,5,6,65,56,10,11,12,13,14,15,16,17,18]

theorem node411 : Proves ledger selector411 := by
  refine divide (g := {7,6,4,3,2}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 57) node400 (by decide +kernel)
  · exact take_child (i := 6) (t := 57) node401 (by decide +kernel)
  · exact take_child (i := 4) (t := 57) node402 (by decide +kernel)
  · exact take_child (i := 3) (t := 57) node403 (by decide +kernel)
  · exact take_child (i := 2) (t := 57) node410 (by decide +kernel)

def selector412 : Fin 19 → Fin 89 := ![70,0,56,2,3,4,60,6,65,9,79,11,12,13,14,15,16,28,18]

def test412 : PaidTree.Plan ledger 19 :=
  (.endCut face98)

theorem node412 : Proves ledger selector412 :=
  PaidTree.accepted (P := test412) (by decide +kernel)

def selector413 : Fin 19 → Fin 89 := ![70,0,56,2,3,4,5,60,65,9,79,11,12,13,14,15,16,28,18]

def test413 : PaidTree.Plan ledger 19 :=
  (.endCut face103)

theorem node413 : Proves ledger selector413 :=
  PaidTree.accepted (P := test413) (by decide +kernel)

def selector414 : Fin 19 → Fin 89 := ![70,0,56,2,60,4,5,6,65,9,79,11,12,13,14,15,16,28,18]

def test414 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node414 : Proves ledger selector414 :=
  PaidTree.accepted (P := test414) (by decide +kernel)

def selector415 : Fin 19 → Fin 89 := ![70,0,56,60,3,4,5,6,65,9,79,11,12,13,14,15,16,28,18]

def test415 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node415 : Proves ledger selector415 :=
  PaidTree.accepted (P := test415) (by decide +kernel)

def selector416 : Fin 19 → Fin 89 := ![70,0,60,2,3,4,5,6,65,9,79,11,12,13,14,15,16,28,18]

def test416 : PaidTree.Plan ledger 19 :=
  (.fork r43 10 0 (.endCut face105) (.fork r45 10 1 (.endCut face105) (.endCut face94)))

theorem node416 : Proves ledger selector416 :=
  PaidTree.accepted (P := test416) (by decide +kernel)

def selector417 : Fin 19 → Fin 89 := ![70,60,56,2,3,4,5,6,65,9,79,11,12,13,14,15,16,28,18]

def test417 : PaidTree.Plan ledger 19 :=
  (.fork r43 10 0 (.endCut face100) (.endCut face89))

theorem node417 : Proves ledger selector417 :=
  PaidTree.accepted (P := test417) (by decide +kernel)

def selector418 : Fin 19 → Fin 89 := ![70,0,56,2,3,4,5,6,65,9,79,11,12,13,14,15,16,28,18]

theorem node418 : Proves ledger selector418 := by
  refine divide (g := {6,7,4,3,2,1}) (t := 60) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 60) node412 (by decide +kernel)
  · exact take_child (i := 7) (t := 60) node413 (by decide +kernel)
  · exact take_child (i := 4) (t := 60) node414 (by decide +kernel)
  · exact take_child (i := 3) (t := 60) node415 (by decide +kernel)
  · exact take_child (i := 2) (t := 60) node416 (by decide +kernel)
  · exact take_child (i := 1) (t := 60) node417 (by decide +kernel)

def selector419 : Fin 19 → Fin 89 := ![65,0,20,21,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18]

def test419 : PaidTree.Plan ledger 19 :=
  (.fork r5 8 3 (.fork r2 3 1 (.endCut face28) (.endCut face29)) (.endCut face28))

theorem node419 : Proves ledger selector419 :=
  PaidTree.accepted (P := test419) (by decide +kernel)

def selector420 : Fin 19 → Fin 89 := ![65,0,20,2,3,4,21,6,7,9,10,11,12,13,14,15,16,17,18]

def test420 : PaidTree.Plan ledger 19 :=
  (.endCut face6)

theorem node420 : Proves ledger selector420 :=
  PaidTree.accepted (P := test420) (by decide +kernel)

def selector421 : Fin 19 → Fin 89 := ![65,0,21,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18]

def test421 : PaidTree.Plan ledger 19 :=
  (.fork r2 2 1 (.endCut face105) (.fork r4 2 1 (.endCut face105) (.endCut face106)))

theorem node421 : Proves ledger selector421 :=
  PaidTree.accepted (P := test421) (by decide +kernel)

def selector422 : Fin 19 → Fin 89 := ![65,0,20,2,3,4,5,21,7,9,10,11,12,13,14,15,16,17,18]

def test422 : PaidTree.Plan ledger 19 :=
  (.fork r2 7 1 (.endCut face20) (.endCut face107))

theorem node422 : Proves ledger selector422 :=
  PaidTree.accepted (P := test422) (by decide +kernel)

def selector423 : Fin 19 → Fin 89 := ![65,0,20,2,21,4,5,6,7,9,10,11,12,13,14,15,16,17,18]

def test423 : PaidTree.Plan ledger 19 :=
  (.fork r2 4 1 (.endCut face26) (.endCut face108))

theorem node423 : Proves ledger selector423 :=
  PaidTree.accepted (P := test423) (by decide +kernel)

def selector424 : Fin 19 → Fin 89 := ![65,0,20,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18]

theorem node424 : Proves ledger selector424 := by
  refine divide (g := {3,6,2,7,4}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 21) node419 (by decide +kernel)
  · exact take_child (i := 6) (t := 21) node420 (by decide +kernel)
  · exact take_child (i := 2) (t := 21) node421 (by decide +kernel)
  · exact take_child (i := 7) (t := 21) node422 (by decide +kernel)
  · exact take_child (i := 4) (t := 21) node423 (by decide +kernel)

def selector425 : Fin 19 → Fin 89 := ![39,0,20,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18]

def test425 : PaidTree.Plan ledger 19 :=
  (.fork r25 8 0 (.fork r24 1 0 (.fork r36 9 1 (.fork r1 10 2 (.proved selector272 node272) (.fork r22 10 0 (.proved selector286 node286) (.proved selector296 node296))) (.fork r1 10 2 (.proved selector311 node311) (.fork r22 10 0 (.fork r34 9 2 (.proved selector328 node328) (.proved selector337 node337)) (.fork r35 9 0 (.proved selector353 node353) (.fork r34 9 2 (.proved selector359 node359) (.fork r0 17 3 (.endCut face94) (.endCut face28))))))) (.fork r49 9 2 (.fork r1 10 2 (.fork r38 10 9 (.proved selector370 node370) (.proved selector386 node386)) (.fork r48 9 2 (.proved selector399 node399) (.proved selector411 node411))) (.fork r23 7 0 (.endCut face103) (.fork r47 10 2 (.fork r0 17 3 (.proved selector418 node418) (.endCut face28)) (.fork r45 2 1 (.endCut face105) (.fork r43 2 0 (.endCut face105) (.fork r0 17 3 (.endCut face94) (.endCut face28)))))))) (.proved selector424 node424))

theorem node425 : Proves ledger selector425 :=
  PaidTree.accepted (P := test425) (by decide +kernel)

def selector426 : Fin 19 → Fin 89 := ![47,0,20,2,21,4,39,6,65,9,41,11,12,13,14,15,16,17,18]

def test426 : PaidTree.Plan ledger 19 :=
  (.fork r17 10 3 (.endCut face22) (.endCut face73))

theorem node426 : Proves ledger selector426 :=
  PaidTree.accepted (P := test426) (by decide +kernel)

def selector427 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,21,6,65,9,41,11,12,13,14,15,16,17,18]

def test427 : PaidTree.Plan ledger 19 :=
  (.fork r2 6 1 (.endCut face57) (.endCut face35))

theorem node427 : Proves ledger selector427 :=
  PaidTree.accepted (P := test427) (by decide +kernel)

def selector428 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,39,21,65,9,41,11,12,13,14,15,16,17,18]

def test428 : PaidTree.Plan ledger 19 :=
  (.endCut face72)

theorem node428 : Proves ledger selector428 :=
  PaidTree.accepted (P := test428) (by decide +kernel)

def selector429 : Fin 19 → Fin 89 := ![47,0,20,21,3,4,39,6,65,9,41,11,12,13,14,15,16,17,18]

def test429 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node429 : Proves ledger selector429 :=
  PaidTree.accepted (P := test429) (by decide +kernel)

def selector430 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,39,6,65,9,41,11,12,13,14,15,16,17,18]

theorem node430 : Proves ledger selector430 := by
  refine divide (g := {4,6,7,3}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 21) node426 (by decide +kernel)
  · exact take_child (i := 6) (t := 21) node427 (by decide +kernel)
  · exact take_child (i := 7) (t := 21) node428 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node429 (by decide +kernel)

def selector431 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,39,6,7,9,41,11,12,13,14,15,16,17,18]

def test431 : PaidTree.Plan ledger 19 :=
  (.fork r25 8 6 (.proved selector430 node430) (.endCut face57))

theorem node431 : Proves ledger selector431 :=
  PaidTree.accepted (P := test431) (by decide +kernel)

def selector432 : Fin 19 → Fin 89 := ![41,0,20,2,3,4,39,21,7,9,10,11,12,13,14,15,16,17,18]

def test432 : PaidTree.Plan ledger 19 :=
  (.fork r2 7 1 (.endCut face20) (.endCut face107))

theorem node432 : Proves ledger selector432 :=
  PaidTree.accepted (P := test432) (by decide +kernel)

def selector433 : Fin 19 → Fin 89 := ![41,0,20,2,3,4,21,6,7,9,10,11,12,13,14,15,16,17,18]

def test433 : PaidTree.Plan ledger 19 :=
  (.endCut face6)

theorem node433 : Proves ledger selector433 :=
  PaidTree.accepted (P := test433) (by decide +kernel)

def selector434 : Fin 19 → Fin 89 := ![41,0,20,2,21,4,39,6,7,9,10,11,12,13,14,15,16,17,18]

def test434 : PaidTree.Plan ledger 19 :=
  (.fork r2 4 1 (.fork r16 3 0 (.endCut face109) (.endCut face70)) (.endCut face91))

theorem node434 : Proves ledger selector434 :=
  PaidTree.accepted (P := test434) (by decide +kernel)

def selector435 : Fin 19 → Fin 89 := ![41,0,20,21,3,4,39,6,7,9,10,11,12,13,14,15,16,17,18]

def test435 : PaidTree.Plan ledger 19 :=
  (.fork r5 8 3 (.fork r2 3 1 (.endCut face28) (.endCut face29)) (.endCut face28))

theorem node435 : Proves ledger selector435 :=
  PaidTree.accepted (P := test435) (by decide +kernel)

def selector436 : Fin 19 → Fin 89 := ![41,0,20,2,3,4,39,6,7,9,10,11,12,13,14,15,16,17,18]

theorem node436 : Proves ledger selector436 := by
  refine divide (g := {7,6,4,3}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 21) node432 (by decide +kernel)
  · exact take_child (i := 6) (t := 21) node433 (by decide +kernel)
  · exact take_child (i := 4) (t := 21) node434 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node435 (by decide +kernel)

def selector437 : Fin 19 → Fin 89 := ![50,0,20,45,41,4,39,6,7,9,10,11,12,13,14,15,16,17,18]

def test437 : PaidTree.Plan ledger 19 :=
  (.endCut face109)

theorem node437 : Proves ledger selector437 :=
  PaidTree.accepted (P := test437) (by decide +kernel)

def selector438 : Fin 19 → Fin 89 := ![47,0,20,45,41,4,39,6,7,9,50,11,12,13,14,15,16,17,18]

def test438 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node438 : Proves ledger selector438 :=
  PaidTree.accepted (P := test438) (by decide +kernel)

def selector439 : Fin 19 → Fin 89 := ![47,0,20,45,41,4,39,6,50,9,62,11,12,13,14,15,16,17,18]

def test439 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node439 : Proves ledger selector439 :=
  PaidTree.accepted (P := test439) (by decide +kernel)

def selector440 : Fin 19 → Fin 89 := ![62,0,20,45,41,4,39,6,50,9,10,11,12,13,14,15,16,17,18]

def test440 : PaidTree.Plan ledger 19 :=
  (.endCut face109)

theorem node440 : Proves ledger selector440 :=
  PaidTree.accepted (P := test440) (by decide +kernel)

def selector441 : Fin 19 → Fin 89 := ![51,0,20,62,41,4,39,6,50,9,10,11,12,13,14,15,16,17,18]

def test441 : PaidTree.Plan ledger 19 :=
  (.endCut face109)

theorem node441 : Proves ledger selector441 :=
  PaidTree.accepted (P := test441) (by decide +kernel)

def selector442 : Fin 19 → Fin 89 := ![47,0,20,62,41,4,39,6,50,9,51,11,12,13,14,15,16,17,18]

def test442 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node442 : Proves ledger selector442 :=
  PaidTree.accepted (P := test442) (by decide +kernel)

def selector443 : Fin 19 → Fin 89 := ![47,0,20,62,41,4,51,6,50,9,10,11,12,13,14,15,16,17,18]

def test443 : PaidTree.Plan ledger 19 :=
  (.endCut face110)

theorem node443 : Proves ledger selector443 :=
  PaidTree.accepted (P := test443) (by decide +kernel)

def selector444 : Fin 19 → Fin 89 := ![47,0,20,62,41,4,39,6,50,9,10,11,12,13,14,15,16,17,18]

theorem node444 : Proves ledger selector444 := by
  refine divide (g := {0,10,6}) (t := 51) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 51) node441 (by decide +kernel)
  · exact take_child (i := 10) (t := 51) node442 (by decide +kernel)
  · exact take_child (i := 6) (t := 51) node443 (by decide +kernel)

def selector445 : Fin 19 → Fin 89 := ![47,0,20,45,41,4,39,6,50,9,10,11,12,13,14,15,16,17,18]

theorem node445 : Proves ledger selector445 := by
  refine divide (g := {10,0,3}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 62) node439 (by decide +kernel)
  · exact take_child (i := 0) (t := 62) node440 (by decide +kernel)
  · exact take_child (i := 3) (t := 62) node444 (by decide +kernel)

def selector446 : Fin 19 → Fin 89 := ![47,0,20,45,41,4,39,6,7,9,10,11,12,13,14,15,16,17,18]

theorem node446 : Proves ledger selector446 := by
  refine divide (g := {0,10,8}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 50) node437 (by decide +kernel)
  · exact take_child (i := 10) (t := 50) node438 (by decide +kernel)
  · exact take_child (i := 8) (t := 50) node445 (by decide +kernel)

def selector447 : Fin 19 → Fin 89 := ![47,0,20,2,41,4,39,6,7,9,10,11,12,13,14,15,16,17,18]

def test447 : PaidTree.Plan ledger 19 :=
  (.fork r17 4 3 (.endCut face70) (.proved selector446 node446))

theorem node447 : Proves ledger selector447 :=
  PaidTree.accepted (P := test447) (by decide +kernel)

def selector448 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,39,6,7,9,10,11,12,13,14,15,16,17,18]

theorem node448 : Proves ledger selector448 := by
  refine divide (g := {10,0,4}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 41) node431 (by decide +kernel)
  · exact take_child (i := 0) (t := 41) node436 (by decide +kernel)
  · exact take_child (i := 4) (t := 41) node447 (by decide +kernel)

def selector449 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18]

theorem node449 : Proves ledger selector449 := by
  refine divide (g := {10,0,6}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 39) node261 (by decide +kernel)
  · exact take_child (i := 0) (t := 39) node425 (by decide +kernel)
  · exact take_child (i := 6) (t := 39) node448 (by decide +kernel)

def selector450 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18]

def test450 : PaidTree.Plan ledger 19 :=
  (.fork r12 9 2 (.proved selector243 node243) (.proved selector449 node449))

theorem node450 : Proves ledger selector450 :=
  PaidTree.accepted (P := test450) (by decide +kernel)

def selector451 : Fin 19 → Fin 89 := ![47,31,1,2,3,4,5,6,19,8,20,11,12,13,14,15,16,17,18]

def test451 : PaidTree.Plan ledger 19 :=
  (.fork r11 12 10 (.endCut face37) (.endCut face111))

theorem node451 : Proves ledger selector451 :=
  PaidTree.accepted (P := test451) (by decide +kernel)

def selector452 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,6,19,31,20,11,12,13,14,15,16,17,18]

def test452 : PaidTree.Plan ledger 19 :=
  (.endCut face55)

theorem node452 : Proves ledger selector452 :=
  PaidTree.accepted (P := test452) (by decide +kernel)

def selector453 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,6,19,8,31,11,12,13,14,15,16,17,18]

def test453 : PaidTree.Plan ledger 19 :=
  (.endCut face111)

theorem node453 : Proves ledger selector453 :=
  PaidTree.accepted (P := test453) (by decide +kernel)

def selector454 : Fin 19 → Fin 89 := ![47,88,1,2,3,4,31,6,19,8,20,11,12,13,14,15,16,17,18]

def test454 : PaidTree.Plan ledger 19 :=
  (.fork r11 12 10 (.endCut face37) (.endCut face111))

theorem node454 : Proves ledger selector454 :=
  PaidTree.accepted (P := test454) (by decide +kernel)

def selector455 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,31,6,19,88,20,11,12,13,14,15,16,17,18]

def test455 : PaidTree.Plan ledger 19 :=
  (.endCut face55)

theorem node455 : Proves ledger selector455 :=
  PaidTree.accepted (P := test455) (by decide +kernel)

def selector456 : Fin 19 → Fin 89 := ![47,0,1,88,3,4,31,6,19,8,20,11,12,13,14,15,16,17,18]

def test456 : PaidTree.Plan ledger 19 :=
  (.endCut face112)

theorem node456 : Proves ledger selector456 :=
  PaidTree.accepted (P := test456) (by decide +kernel)

def selector457 : Fin 19 → Fin 89 := ![47,0,1,2,88,4,31,6,19,8,20,11,12,13,14,15,16,17,18]

def test457 : PaidTree.Plan ledger 19 :=
  (.endCut face43)

theorem node457 : Proves ledger selector457 :=
  PaidTree.accepted (P := test457) (by decide +kernel)

def selector458 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,31,88,19,8,20,11,12,13,14,15,16,17,18]

def test458 : PaidTree.Plan ledger 19 :=
  (.endCut face49)

theorem node458 : Proves ledger selector458 :=
  PaidTree.accepted (P := test458) (by decide +kernel)

def selector459 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,31,6,19,8,20,11,12,13,14,15,16,17,18]

theorem node459 : Proves ledger selector459 := by
  refine divide (g := {1,9,3,4,7}) (t := 88) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 88) node454 (by decide +kernel)
  · exact take_child (i := 9) (t := 88) node455 (by decide +kernel)
  · exact take_child (i := 3) (t := 88) node456 (by decide +kernel)
  · exact take_child (i := 4) (t := 88) node457 (by decide +kernel)
  · exact take_child (i := 7) (t := 88) node458 (by decide +kernel)

def selector460 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,6,19,8,20,11,12,13,14,15,16,17,18]

theorem node460 : Proves ledger selector460 := by
  refine divide (g := {1,9,10,6}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 31) node451 (by decide +kernel)
  · exact take_child (i := 9) (t := 31) node452 (by decide +kernel)
  · exact take_child (i := 10) (t := 31) node453 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node459 (by decide +kernel)

def selector461 : Fin 19 → Fin 89 := ![47,31,19,2,3,4,5,6,7,8,20,11,12,13,14,15,16,17,18]

def test461 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node461 : Proves ledger selector461 :=
  PaidTree.accepted (P := test461) (by decide +kernel)

def selector462 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,5,6,7,31,25,11,12,13,14,15,16,17,18]

def test462 : PaidTree.Plan ledger 19 :=
  (.endCut face71)

theorem node462 : Proves ledger selector462 :=
  PaidTree.accepted (P := test462) (by decide +kernel)

def selector463 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,25,6,7,31,20,11,12,13,14,15,16,17,18]

def test463 : PaidTree.Plan ledger 19 :=
  (.endCut face57)

theorem node463 : Proves ledger selector463 :=
  PaidTree.accepted (P := test463) (by decide +kernel)

def selector464 : Fin 19 → Fin 89 := ![47,0,19,2,25,4,5,6,7,31,20,11,12,13,14,15,16,17,18]

def test464 : PaidTree.Plan ledger 19 :=
  (.endCut face43)

theorem node464 : Proves ledger selector464 :=
  PaidTree.accepted (P := test464) (by decide +kernel)

def selector465 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,5,25,7,31,20,11,12,13,14,15,16,17,18]

def test465 : PaidTree.Plan ledger 19 :=
  (.endCut face72)

theorem node465 : Proves ledger selector465 :=
  PaidTree.accepted (P := test465) (by decide +kernel)

def selector466 : Fin 19 → Fin 89 := ![47,0,19,25,3,4,5,6,7,31,20,11,12,13,14,15,16,17,18]

def test466 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node466 : Proves ledger selector466 :=
  PaidTree.accepted (P := test466) (by decide +kernel)

def selector467 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,5,6,25,31,20,11,12,13,14,15,16,17,18]

def test467 : PaidTree.Plan ledger 19 :=
  (.endCut face55)

theorem node467 : Proves ledger selector467 :=
  PaidTree.accepted (P := test467) (by decide +kernel)

def selector468 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,5,6,7,31,20,11,12,13,14,15,16,17,18]

theorem node468 : Proves ledger selector468 := by
  refine divide (g := {10,6,4,7,3,8}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 25) node462 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node463 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node464 (by decide +kernel)
  · exact take_child (i := 7) (t := 25) node465 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node466 (by decide +kernel)
  · exact take_child (i := 8) (t := 25) node467 (by decide +kernel)

def selector469 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,5,6,7,8,31,11,12,13,14,15,16,17,18]

def test469 : PaidTree.Plan ledger 19 :=
  (.endCut face111)

theorem node469 : Proves ledger selector469 :=
  PaidTree.accepted (P := test469) (by decide +kernel)

def selector470 : Fin 19 → Fin 89 := ![47,88,19,2,3,4,31,6,7,8,20,11,12,13,14,15,16,17,18]

def test470 : PaidTree.Plan ledger 19 :=
  (.endCut face35)

theorem node470 : Proves ledger selector470 :=
  PaidTree.accepted (P := test470) (by decide +kernel)

def selector471 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,31,6,7,88,20,11,12,13,14,15,16,17,18]

def test471 : PaidTree.Plan ledger 19 :=
  (.endCut face57)

theorem node471 : Proves ledger selector471 :=
  PaidTree.accepted (P := test471) (by decide +kernel)

def selector472 : Fin 19 → Fin 89 := ![47,0,19,2,88,4,31,6,7,8,20,11,12,13,14,15,16,17,18]

def test472 : PaidTree.Plan ledger 19 :=
  (.endCut face43)

theorem node472 : Proves ledger selector472 :=
  PaidTree.accepted (P := test472) (by decide +kernel)

def selector473 : Fin 19 → Fin 89 := ![47,0,19,88,3,4,31,6,7,8,20,11,12,13,14,15,16,17,18]

def test473 : PaidTree.Plan ledger 19 :=
  (.endCut face112)

theorem node473 : Proves ledger selector473 :=
  PaidTree.accepted (P := test473) (by decide +kernel)

def selector474 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,31,88,7,8,20,11,12,13,14,15,16,17,18]

def test474 : PaidTree.Plan ledger 19 :=
  (.endCut face49)

theorem node474 : Proves ledger selector474 :=
  PaidTree.accepted (P := test474) (by decide +kernel)

def selector475 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,31,6,7,8,20,11,12,13,14,15,16,17,18]

theorem node475 : Proves ledger selector475 := by
  refine divide (g := {1,9,4,3,7}) (t := 88) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 88) node470 (by decide +kernel)
  · exact take_child (i := 9) (t := 88) node471 (by decide +kernel)
  · exact take_child (i := 4) (t := 88) node472 (by decide +kernel)
  · exact take_child (i := 3) (t := 88) node473 (by decide +kernel)
  · exact take_child (i := 7) (t := 88) node474 (by decide +kernel)

def selector476 : Fin 19 → Fin 89 := ![47,0,19,2,3,4,5,6,7,8,20,11,12,13,14,15,16,17,18]

theorem node476 : Proves ledger selector476 := by
  refine divide (g := {1,9,10,6}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 31) node461 (by decide +kernel)
  · exact take_child (i := 9) (t := 31) node468 (by decide +kernel)
  · exact take_child (i := 10) (t := 31) node469 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node475 (by decide +kernel)

def selector477 : Fin 19 → Fin 89 := ![47,0,25,2,3,4,5,6,7,19,9,11,12,13,14,15,16,17,18]

def test477 : PaidTree.Plan ledger 19 :=
  (.endCut face71)

theorem node477 : Proves ledger selector477 :=
  PaidTree.accepted (P := test477) (by decide +kernel)

def selector478 : Fin 19 → Fin 89 := ![47,0,20,2,25,4,5,6,7,19,9,11,12,13,14,15,16,17,18]

def test478 : PaidTree.Plan ledger 19 :=
  (.endCut face23)

theorem node478 : Proves ledger selector478 :=
  PaidTree.accepted (P := test478) (by decide +kernel)

def selector479 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,25,6,7,19,9,11,12,13,14,15,16,17,18]

def test479 : PaidTree.Plan ledger 19 :=
  (.endCut face57)

theorem node479 : Proves ledger selector479 :=
  PaidTree.accepted (P := test479) (by decide +kernel)

def selector480 : Fin 19 → Fin 89 := ![47,0,20,25,3,4,5,6,7,19,9,11,12,13,14,15,16,17,18]

def test480 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node480 : Proves ledger selector480 :=
  PaidTree.accepted (P := test480) (by decide +kernel)

def selector481 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,5,25,7,19,9,11,12,13,14,15,16,17,18]

def test481 : PaidTree.Plan ledger 19 :=
  (.endCut face72)

theorem node481 : Proves ledger selector481 :=
  PaidTree.accepted (P := test481) (by decide +kernel)

def selector482 : Fin 19 → Fin 89 := ![47,0,20,2,21,4,5,6,25,19,9,11,12,13,14,15,16,17,18]

def test482 : PaidTree.Plan ledger 19 :=
  (.endCut face22)

theorem node482 : Proves ledger selector482 :=
  PaidTree.accepted (P := test482) (by decide +kernel)

def selector483 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,21,6,25,19,9,11,12,13,14,15,16,17,18]

def test483 : PaidTree.Plan ledger 19 :=
  (.fork r2 6 1 (.endCut face57) (.endCut face35))

theorem node483 : Proves ledger selector483 :=
  PaidTree.accepted (P := test483) (by decide +kernel)

def selector484 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,5,21,25,19,9,11,12,13,14,15,16,17,18]

def test484 : PaidTree.Plan ledger 19 :=
  (.endCut face72)

theorem node484 : Proves ledger selector484 :=
  PaidTree.accepted (P := test484) (by decide +kernel)

def selector485 : Fin 19 → Fin 89 := ![47,0,20,21,3,4,5,6,25,19,9,11,12,13,14,15,16,17,18]

def test485 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node485 : Proves ledger selector485 :=
  PaidTree.accepted (P := test485) (by decide +kernel)

def selector486 : Fin 19 → Fin 89 := ![47,0,21,2,3,4,5,6,25,19,9,11,12,13,14,15,16,17,18]

def test486 : PaidTree.Plan ledger 19 :=
  (.endCut face71)

theorem node486 : Proves ledger selector486 :=
  PaidTree.accepted (P := test486) (by decide +kernel)

def selector487 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,5,6,25,19,9,11,12,13,14,15,16,17,18]

theorem node487 : Proves ledger selector487 := by
  refine divide (g := {4,6,7,3,2}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 21) node482 (by decide +kernel)
  · exact take_child (i := 6) (t := 21) node483 (by decide +kernel)
  · exact take_child (i := 7) (t := 21) node484 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node485 (by decide +kernel)
  · exact take_child (i := 2) (t := 21) node486 (by decide +kernel)

def selector488 : Fin 19 → Fin 89 := ![47,0,20,2,3,4,5,6,7,19,9,11,12,13,14,15,16,17,18]

theorem node488 : Proves ledger selector488 := by
  refine divide (g := {2,4,6,3,7,8}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 25) node477 (by decide +kernel)
  · exact take_child (i := 4) (t := 25) node478 (by decide +kernel)
  · exact take_child (i := 6) (t := 25) node479 (by decide +kernel)
  · exact take_child (i := 3) (t := 25) node480 (by decide +kernel)
  · exact take_child (i := 7) (t := 25) node481 (by decide +kernel)
  · exact take_child (i := 8) (t := 25) node487 (by decide +kernel)

def selector489 : Fin 19 → Fin 89 := ![47,0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18]

def test489 : PaidTree.Plan ledger 19 :=
  (.fork r12 10 2 (.fork r19 8 2 (.proved selector460 node460) (.proved selector476 node476)) (.fork r3 9 1 (.proved selector488 node488) (.endCut face35)))

theorem node489 : Proves ledger selector489 :=
  PaidTree.accepted (P := test489) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint162
