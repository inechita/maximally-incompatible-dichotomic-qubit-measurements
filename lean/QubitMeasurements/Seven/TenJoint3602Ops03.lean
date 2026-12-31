import QubitMeasurements.Seven.TenJoint3602Ops02

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector410 : Fin 15 → Fin 81 := ![0,51,1,2,16,4,5,7,15,66,54,11,12,13,14]

theorem node410 : Proves ledger selector410 := by
  refine divide (g := {3,5,0,1,4}) (t := 59) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 59) node405 (by decide +kernel)
  · exact take_child (i := 5) (t := 59) node406 (by decide +kernel)
  · exact take_child (i := 0) (t := 59) node407 (by decide +kernel)
  · exact take_child (i := 1) (t := 59) node408 (by decide +kernel)
  · exact take_child (i := 4) (t := 59) node409 (by decide +kernel)

def selector411 : Fin 15 → Fin 81 := ![0,51,1,2,16,4,5,7,15,18,10,11,12,13,14]

def test411 : PaidTree.Plan ledger 15 :=
  (.fork r29 1 10 (.endCut face171) (.fork r27 1 9 (.endCut face171) (.proved selector410 node410)))

theorem node411 : Proves ledger selector411 :=
  PaidTree.accepted (P := test411) (by decide +kernel)

def selector412 : Fin 15 → Fin 81 := ![0,51,1,2,16,4,5,7,15,9,10,11,12,13,14]

theorem node412 : Proves ledger selector412 := by
  refine divide (g := {6,5,9}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 18) node400 (by decide +kernel)
  · exact take_child (i := 5) (t := 18) node404 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node411 (by decide +kernel)

def selector413 : Fin 15 → Fin 81 := ![0,51,1,2,3,37,20,7,15,58,16,11,12,13,14]

def test413 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node413 : Proves ledger selector413 :=
  PaidTree.accepted (P := test413) (by decide +kernel)

def selector414 : Fin 15 → Fin 81 := ![0,51,1,37,3,4,20,7,15,58,16,11,12,13,14]

def test414 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node414 : Proves ledger selector414 :=
  PaidTree.accepted (P := test414) (by decide +kernel)

def selector415 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,20,37,15,58,16,11,12,13,14]

def test415 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node415 : Proves ledger selector415 :=
  PaidTree.accepted (P := test415) (by decide +kernel)

def selector416 : Fin 15 → Fin 81 := ![0,37,1,2,3,4,20,7,15,58,16,11,12,13,14]

def test416 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node416 : Proves ledger selector416 :=
  PaidTree.accepted (P := test416) (by decide +kernel)

def selector417 : Fin 15 → Fin 81 := ![37,51,1,2,3,4,20,7,15,58,16,11,12,13,14]

def test417 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node417 : Proves ledger selector417 :=
  PaidTree.accepted (P := test417) (by decide +kernel)

def selector418 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,20,7,15,58,37,11,12,13,14]

def test418 : PaidTree.Plan ledger 15 :=
  (.endCut face175)

theorem node418 : Proves ledger selector418 :=
  PaidTree.accepted (P := test418) (by decide +kernel)

def selector419 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,20,7,15,58,16,11,12,13,14]

theorem node419 : Proves ledger selector419 := by
  refine divide (g := {5,3,7,1,0,10}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 37) node413 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node414 (by decide +kernel)
  · exact take_child (i := 7) (t := 37) node415 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node416 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node417 (by decide +kernel)
  · exact take_child (i := 10) (t := 37) node418 (by decide +kernel)

def selector420 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,20,7,15,9,16,11,12,13,14]

def test420 : PaidTree.Plan ledger 15 :=
  (.fork r30 9 1 (.proved selector419 node419) (.endCut face263))

theorem node420 : Proves ledger selector420 :=
  PaidTree.accepted (P := test420) (by decide +kernel)

def selector421 : Fin 15 → Fin 81 := ![0,51,1,20,3,4,5,7,15,9,16,11,12,13,14]

def test421 : PaidTree.Plan ledger 15 :=
  (.endCut face176)

theorem node421 : Proves ledger selector421 :=
  PaidTree.accepted (P := test421) (by decide +kernel)

def selector422 : Fin 15 → Fin 81 := ![0,51,1,2,3,20,5,7,15,9,16,11,12,13,14]

def test422 : PaidTree.Plan ledger 15 :=
  (.endCut face177)

theorem node422 : Proves ledger selector422 :=
  PaidTree.accepted (P := test422) (by decide +kernel)

def selector423 : Fin 15 → Fin 81 := ![0,51,1,2,57,59,5,7,15,20,16,11,12,13,14]

def test423 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node423 : Proves ledger selector423 :=
  PaidTree.accepted (P := test423) (by decide +kernel)

def selector424 : Fin 15 → Fin 81 := ![0,51,1,59,57,4,5,7,15,20,16,11,12,13,14]

def test424 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node424 : Proves ledger selector424 :=
  PaidTree.accepted (P := test424) (by decide +kernel)

def selector425 : Fin 15 → Fin 81 := ![59,51,1,2,57,4,5,7,15,20,16,11,12,13,14]

def test425 : PaidTree.Plan ledger 15 :=
  (.endCut face211)

theorem node425 : Proves ledger selector425 :=
  PaidTree.accepted (P := test425) (by decide +kernel)

def selector426 : Fin 15 → Fin 81 := ![0,51,1,2,57,4,5,7,15,20,59,11,12,13,14]

def test426 : PaidTree.Plan ledger 15 :=
  (.endCut face166)

theorem node426 : Proves ledger selector426 :=
  PaidTree.accepted (P := test426) (by decide +kernel)

def selector427 : Fin 15 → Fin 81 := ![0,59,1,2,57,4,5,7,15,20,16,11,12,13,14]

def test427 : PaidTree.Plan ledger 15 :=
  (.endCut face171)

theorem node427 : Proves ledger selector427 :=
  PaidTree.accepted (P := test427) (by decide +kernel)

def selector428 : Fin 15 → Fin 81 := ![0,51,1,2,57,4,5,7,15,20,16,11,12,13,14]

theorem node428 : Proves ledger selector428 := by
  refine divide (g := {5,3,0,10,1}) (t := 59) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 59) node423 (by decide +kernel)
  · exact take_child (i := 3) (t := 59) node424 (by decide +kernel)
  · exact take_child (i := 0) (t := 59) node425 (by decide +kernel)
  · exact take_child (i := 10) (t := 59) node426 (by decide +kernel)
  · exact take_child (i := 1) (t := 59) node427 (by decide +kernel)

def selector429 : Fin 15 → Fin 81 := ![0,51,1,2,52,4,5,7,15,20,16,11,12,13,14]

def test429 : PaidTree.Plan ledger 15 :=
  (.fork r31 10 4 (.endCut face166) (.proved selector428 node428))

theorem node429 : Proves ledger selector429 :=
  PaidTree.accepted (P := test429) (by decide +kernel)

def selector430 : Fin 15 → Fin 81 := ![0,51,1,52,3,4,5,7,15,20,16,11,12,13,14]

def test430 : PaidTree.Plan ledger 15 :=
  (.endCut face178)

theorem node430 : Proves ledger selector430 :=
  PaidTree.accepted (P := test430) (by decide +kernel)

def selector431 : Fin 15 → Fin 81 := ![0,51,1,2,3,55,5,7,57,20,16,11,12,13,14]

def test431 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node431 : Proves ledger selector431 :=
  PaidTree.accepted (P := test431) (by decide +kernel)

def selector432 : Fin 15 → Fin 81 := ![0,51,1,55,3,4,5,7,57,20,16,11,12,13,14]

def test432 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node432 : Proves ledger selector432 :=
  PaidTree.accepted (P := test432) (by decide +kernel)

def selector433 : Fin 15 → Fin 81 := ![0,55,1,2,3,4,5,7,57,20,16,11,12,13,14]

def test433 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node433 : Proves ledger selector433 :=
  PaidTree.accepted (P := test433) (by decide +kernel)

def selector434 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,55,57,20,16,11,12,13,14]

def test434 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node434 : Proves ledger selector434 :=
  PaidTree.accepted (P := test434) (by decide +kernel)

def selector435 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,7,57,20,55,11,12,13,14]

def test435 : PaidTree.Plan ledger 15 :=
  (.endCut face45)

theorem node435 : Proves ledger selector435 :=
  PaidTree.accepted (P := test435) (by decide +kernel)

def selector436 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,7,57,20,16,11,12,13,14]

theorem node436 : Proves ledger selector436 := by
  refine divide (g := {5,3,1,7,10}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 55) node431 (by decide +kernel)
  · exact take_child (i := 3) (t := 55) node432 (by decide +kernel)
  · exact take_child (i := 1) (t := 55) node433 (by decide +kernel)
  · exact take_child (i := 7) (t := 55) node434 (by decide +kernel)
  · exact take_child (i := 10) (t := 55) node435 (by decide +kernel)

def selector437 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,7,52,20,16,11,12,13,14]

def test437 : PaidTree.Plan ledger 15 :=
  (.fork r32 8 10 (.proved selector436 node436) (.endCut face45))

theorem node437 : Proves ledger selector437 :=
  PaidTree.accepted (P := test437) (by decide +kernel)

def selector438 : Fin 15 → Fin 81 := ![0,51,1,2,3,52,5,7,15,20,16,11,12,13,14]

def test438 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node438 : Proves ledger selector438 :=
  PaidTree.accepted (P := test438) (by decide +kernel)

def selector439 : Fin 15 → Fin 81 := ![0,51,1,2,3,55,57,7,15,20,16,11,12,13,14]

def test439 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node439 : Proves ledger selector439 :=
  PaidTree.accepted (P := test439) (by decide +kernel)

def selector440 : Fin 15 → Fin 81 := ![0,51,1,55,3,4,57,7,15,20,16,11,12,13,14]

def test440 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node440 : Proves ledger selector440 :=
  PaidTree.accepted (P := test440) (by decide +kernel)

def selector441 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,57,55,15,20,16,11,12,13,14]

def test441 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node441 : Proves ledger selector441 :=
  PaidTree.accepted (P := test441) (by decide +kernel)

def selector442 : Fin 15 → Fin 81 := ![0,55,1,2,3,4,57,7,15,20,16,11,12,13,14]

def test442 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node442 : Proves ledger selector442 :=
  PaidTree.accepted (P := test442) (by decide +kernel)

def selector443 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,57,7,15,20,55,11,12,13,14]

def test443 : PaidTree.Plan ledger 15 :=
  (.endCut face175)

theorem node443 : Proves ledger selector443 :=
  PaidTree.accepted (P := test443) (by decide +kernel)

def selector444 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,57,7,15,20,16,11,12,13,14]

theorem node444 : Proves ledger selector444 := by
  refine divide (g := {5,3,7,1,10}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 55) node439 (by decide +kernel)
  · exact take_child (i := 3) (t := 55) node440 (by decide +kernel)
  · exact take_child (i := 7) (t := 55) node441 (by decide +kernel)
  · exact take_child (i := 1) (t := 55) node442 (by decide +kernel)
  · exact take_child (i := 10) (t := 55) node443 (by decide +kernel)

def selector445 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,52,7,15,20,16,11,12,13,14]

def test445 : PaidTree.Plan ledger 15 :=
  (.fork r31 10 6 (.endCut face175) (.proved selector444 node444))

theorem node445 : Proves ledger selector445 :=
  PaidTree.accepted (P := test445) (by decide +kernel)

def selector446 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,7,15,20,16,11,12,13,14]

theorem node446 : Proves ledger selector446 := by
  refine divide (g := {4,3,8,5,6}) (t := 52) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 52) node429 (by decide +kernel)
  · exact take_child (i := 3) (t := 52) node430 (by decide +kernel)
  · exact take_child (i := 8) (t := 52) node437 (by decide +kernel)
  · exact take_child (i := 5) (t := 52) node438 (by decide +kernel)
  · exact take_child (i := 6) (t := 52) node445 (by decide +kernel)

def selector447 : Fin 15 → Fin 81 := ![0,51,1,2,3,67,66,7,20,58,16,11,12,13,14]

def test447 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node447 : Proves ledger selector447 :=
  PaidTree.accepted (P := test447) (by decide +kernel)

def selector448 : Fin 15 → Fin 81 := ![67,51,1,2,3,4,66,7,20,58,16,11,12,13,14]

def test448 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node448 : Proves ledger selector448 :=
  PaidTree.accepted (P := test448) (by decide +kernel)

def selector449 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,66,67,20,58,16,11,12,13,14]

def test449 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node449 : Proves ledger selector449 :=
  PaidTree.accepted (P := test449) (by decide +kernel)

def selector450 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,66,7,20,58,67,11,12,13,14]

def test450 : PaidTree.Plan ledger 15 :=
  (.endCut face175)

theorem node450 : Proves ledger selector450 :=
  PaidTree.accepted (P := test450) (by decide +kernel)

def selector451 : Fin 15 → Fin 81 := ![0,67,1,2,3,4,66,7,20,58,16,11,12,13,14]

def test451 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node451 : Proves ledger selector451 :=
  PaidTree.accepted (P := test451) (by decide +kernel)

def selector452 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,66,7,20,58,16,11,12,13,14]

theorem node452 : Proves ledger selector452 := by
  refine divide (g := {5,0,7,10,1}) (t := 67) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 67) node447 (by decide +kernel)
  · exact take_child (i := 0) (t := 67) node448 (by decide +kernel)
  · exact take_child (i := 7) (t := 67) node449 (by decide +kernel)
  · exact take_child (i := 10) (t := 67) node450 (by decide +kernel)
  · exact take_child (i := 1) (t := 67) node451 (by decide +kernel)

def selector453 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,18,7,20,9,16,11,12,13,14]

def test453 : PaidTree.Plan ledger 15 :=
  (.fork r28 1 9 (.endCut face263) (.fork r27 1 6 (.endCut face263) (.proved selector452 node452)))

theorem node453 : Proves ledger selector453 :=
  PaidTree.accepted (P := test453) (by decide +kernel)

def selector454 : Fin 15 → Fin 81 := ![0,51,1,2,3,57,5,7,20,66,16,11,12,13,14]

def test454 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node454 : Proves ledger selector454 :=
  PaidTree.accepted (P := test454) (by decide +kernel)

def selector455 : Fin 15 → Fin 81 := ![0,51,1,57,3,4,5,7,20,66,16,11,12,13,14]

def test455 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node455 : Proves ledger selector455 :=
  PaidTree.accepted (P := test455) (by decide +kernel)

def selector456 : Fin 15 → Fin 81 := ![0,57,1,2,3,4,5,7,20,66,16,11,12,13,14]

def test456 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node456 : Proves ledger selector456 :=
  PaidTree.accepted (P := test456) (by decide +kernel)

def selector457 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,7,20,66,57,11,12,13,14]

def test457 : PaidTree.Plan ledger 15 :=
  (.endCut face45)

theorem node457 : Proves ledger selector457 :=
  PaidTree.accepted (P := test457) (by decide +kernel)

def selector458 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,7,20,66,16,11,12,13,14]

theorem node458 : Proves ledger selector458 := by
  refine divide (g := {5,3,1,10}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 57) node454 (by decide +kernel)
  · exact take_child (i := 3) (t := 57) node455 (by decide +kernel)
  · exact take_child (i := 1) (t := 57) node456 (by decide +kernel)
  · exact take_child (i := 10) (t := 57) node457 (by decide +kernel)

def selector459 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,7,20,18,16,11,12,13,14]

def test459 : PaidTree.Plan ledger 15 :=
  (.fork r27 1 9 (.endCut face33) (.proved selector458 node458))

theorem node459 : Proves ledger selector459 :=
  PaidTree.accepted (P := test459) (by decide +kernel)

def selector460 : Fin 15 → Fin 81 := ![0,51,1,2,3,18,5,7,20,9,16,11,12,13,14]

def test460 : PaidTree.Plan ledger 15 :=
  (.endCut face187)

theorem node460 : Proves ledger selector460 :=
  PaidTree.accepted (P := test460) (by decide +kernel)

def selector461 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,7,20,9,16,11,12,13,14]

theorem node461 : Proves ledger selector461 := by
  refine divide (g := {6,9,5}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 18) node453 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node459 (by decide +kernel)
  · exact take_child (i := 5) (t := 18) node460 (by decide +kernel)

def selector462 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,7,15,9,16,11,12,13,14]

theorem node462 : Proves ledger selector462 := by
  refine divide (g := {6,3,5,9,8}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 20) node420 (by decide +kernel)
  · exact take_child (i := 3) (t := 20) node421 (by decide +kernel)
  · exact take_child (i := 5) (t := 20) node422 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node446 (by decide +kernel)
  · exact take_child (i := 8) (t := 20) node461 (by decide +kernel)

def selector463 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,7,15,9,10,11,12,13,14]

def test463 : PaidTree.Plan ledger 15 :=
  (.fork r7 4 10 (.proved selector412 node412) (.proved selector462 node462))

theorem node463 : Proves ledger selector463 :=
  PaidTree.accepted (P := test463) (by decide +kernel)

def selector464 : Fin 15 → Fin 81 := ![0,64,1,2,51,37,16,7,15,58,54,11,12,13,14]

def test464 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node464 : Proves ledger selector464 :=
  PaidTree.accepted (P := test464) (by decide +kernel)

def selector465 : Fin 15 → Fin 81 := ![0,64,1,37,51,4,16,7,15,58,54,11,12,13,14]

def test465 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node465 : Proves ledger selector465 :=
  PaidTree.accepted (P := test465) (by decide +kernel)

def selector466 : Fin 15 → Fin 81 := ![0,64,1,2,37,4,16,7,15,58,54,11,12,13,14]

def test466 : PaidTree.Plan ledger 15 :=
  (.endCut face189)

theorem node466 : Proves ledger selector466 :=
  PaidTree.accepted (P := test466) (by decide +kernel)

def selector467 : Fin 15 → Fin 81 := ![0,64,1,2,51,4,16,37,15,58,54,11,12,13,14]

def test467 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node467 : Proves ledger selector467 :=
  PaidTree.accepted (P := test467) (by decide +kernel)

def selector468 : Fin 15 → Fin 81 := ![37,64,1,2,51,4,16,7,15,58,54,11,12,13,14]

def test468 : PaidTree.Plan ledger 15 :=
  (.endCut face211)

theorem node468 : Proves ledger selector468 :=
  PaidTree.accepted (P := test468) (by decide +kernel)

def selector469 : Fin 15 → Fin 81 := ![0,64,1,2,51,4,37,7,15,58,54,11,12,13,14]

def test469 : PaidTree.Plan ledger 15 :=
  (.fork r26 5 9 (.endCut face41) (.endCut face166))

theorem node469 : Proves ledger selector469 :=
  PaidTree.accepted (P := test469) (by decide +kernel)

def selector470 : Fin 15 → Fin 81 := ![0,64,1,2,51,4,16,7,15,58,54,11,12,13,14]

theorem node470 : Proves ledger selector470 := by
  refine divide (g := {5,3,4,7,0,6}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 37) node464 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node465 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node466 (by decide +kernel)
  · exact take_child (i := 7) (t := 37) node467 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node468 (by decide +kernel)
  · exact take_child (i := 6) (t := 37) node469 (by decide +kernel)

def selector471 : Fin 15 → Fin 81 := ![0,30,1,2,68,4,16,50,15,9,10,11,12,13,14]

def test471 : PaidTree.Plan ledger 15 :=
  (.endCut face153)

theorem node471 : Proves ledger selector471 :=
  PaidTree.accepted (P := test471) (by decide +kernel)

def selector472 : Fin 15 → Fin 81 := ![0,50,1,2,68,4,16,7,15,9,10,11,12,13,14]

def test472 : PaidTree.Plan ledger 15 :=
  (.fork r33 7 4 (.endCut face153) (.endCut face189))

theorem node472 : Proves ledger selector472 :=
  PaidTree.accepted (P := test472) (by decide +kernel)

def selector473 : Fin 15 → Fin 81 := ![0,30,1,2,68,50,16,7,15,9,10,11,12,13,14]

def test473 : PaidTree.Plan ledger 15 :=
  (.endCut face191)

theorem node473 : Proves ledger selector473 :=
  PaidTree.accepted (P := test473) (by decide +kernel)

def selector474 : Fin 15 → Fin 81 := ![0,30,1,2,68,4,16,7,15,9,10,11,12,13,14]

theorem node474 : Proves ledger selector474 := by
  refine divide (g := {7,1,5}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 50) node471 (by decide +kernel)
  · exact take_child (i := 1) (t := 50) node472 (by decide +kernel)
  · exact take_child (i := 5) (t := 50) node473 (by decide +kernel)

def selector475 : Fin 15 → Fin 81 := ![0,30,1,2,51,4,5,32,15,16,10,11,12,13,14]

def test475 : PaidTree.Plan ledger 15 :=
  (.endCut face154)

theorem node475 : Proves ledger selector475 :=
  PaidTree.accepted (P := test475) (by decide +kernel)

def selector476 : Fin 15 → Fin 81 := ![0,32,1,2,51,59,5,7,15,16,54,11,12,13,14]

def test476 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node476 : Proves ledger selector476 :=
  PaidTree.accepted (P := test476) (by decide +kernel)

def selector477 : Fin 15 → Fin 81 := ![0,32,1,59,51,4,5,7,15,16,54,11,12,13,14]

def test477 : PaidTree.Plan ledger 15 :=
  (.endCut face193)

theorem node477 : Proves ledger selector477 :=
  PaidTree.accepted (P := test477) (by decide +kernel)

def selector478 : Fin 15 → Fin 81 := ![59,32,1,2,51,4,5,7,15,16,54,11,12,13,14]

def test478 : PaidTree.Plan ledger 15 :=
  (.endCut face211)

theorem node478 : Proves ledger selector478 :=
  PaidTree.accepted (P := test478) (by decide +kernel)

def selector479 : Fin 15 → Fin 81 := ![0,32,1,2,51,4,5,7,15,59,54,11,12,13,14]

def test479 : PaidTree.Plan ledger 15 :=
  (.endCut face166)

theorem node479 : Proves ledger selector479 :=
  PaidTree.accepted (P := test479) (by decide +kernel)

def selector480 : Fin 15 → Fin 81 := ![0,32,1,2,59,4,5,7,15,16,54,11,12,13,14]

def test480 : PaidTree.Plan ledger 15 :=
  (.endCut face171)

theorem node480 : Proves ledger selector480 :=
  PaidTree.accepted (P := test480) (by decide +kernel)

def selector481 : Fin 15 → Fin 81 := ![0,32,1,2,51,4,5,7,15,16,54,11,12,13,14]

theorem node481 : Proves ledger selector481 := by
  refine divide (g := {5,3,0,9,4}) (t := 59) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 59) node476 (by decide +kernel)
  · exact take_child (i := 3) (t := 59) node477 (by decide +kernel)
  · exact take_child (i := 0) (t := 59) node478 (by decide +kernel)
  · exact take_child (i := 9) (t := 59) node479 (by decide +kernel)
  · exact take_child (i := 4) (t := 59) node480 (by decide +kernel)

def selector482 : Fin 15 → Fin 81 := ![0,32,1,2,51,4,5,7,15,16,10,11,12,13,14]

def test482 : PaidTree.Plan ledger 15 :=
  (.fork r29 4 10 (.endCut face171) (.proved selector481 node481))

theorem node482 : Proves ledger selector482 :=
  PaidTree.accepted (P := test482) (by decide +kernel)

def selector483 : Fin 15 → Fin 81 := ![0,30,1,32,51,4,5,7,15,16,10,11,12,13,14]

def test483 : PaidTree.Plan ledger 15 :=
  (.endCut face193)

theorem node483 : Proves ledger selector483 :=
  PaidTree.accepted (P := test483) (by decide +kernel)

def selector484 : Fin 15 → Fin 81 := ![0,30,1,2,51,4,5,7,15,16,10,11,12,13,14]

theorem node484 : Proves ledger selector484 := by
  refine divide (g := {7,1,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 32) node475 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node482 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node483 (by decide +kernel)

def selector485 : Fin 15 → Fin 81 := ![0,30,1,2,51,4,5,7,15,9,10,11,12,13,14]

def test485 : PaidTree.Plan ledger 15 :=
  (.fork r1 6 9 (.fork r34 1 4 (.fork r28 4 9 (.fork r33 7 1 (.endCut face153) (.endCut face189)) (.fork r29 4 10 (.fork r33 7 1 (.endCut face153) (.endCut face189)) (.fork r33 7 1 (.endCut face158) (.proved selector470 node470)))) (.proved selector474 node474)) (.proved selector484 node484))

theorem node485 : Proves ledger selector485 :=
  PaidTree.accepted (P := test485) (by decide +kernel)

def selector486 : Fin 15 → Fin 81 := ![0,64,1,2,16,59,51,7,15,69,54,11,12,13,14]

def test486 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node486 : Proves ledger selector486 :=
  PaidTree.accepted (P := test486) (by decide +kernel)

def selector487 : Fin 15 → Fin 81 := ![0,64,1,59,16,4,51,7,15,69,54,11,12,13,14]

def test487 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node487 : Proves ledger selector487 :=
  PaidTree.accepted (P := test487) (by decide +kernel)

def selector488 : Fin 15 → Fin 81 := ![0,64,1,2,16,4,59,7,15,69,54,11,12,13,14]

def test488 : PaidTree.Plan ledger 15 :=
  (.endCut face189)

theorem node488 : Proves ledger selector488 :=
  PaidTree.accepted (P := test488) (by decide +kernel)

def selector489 : Fin 15 → Fin 81 := ![59,64,1,2,16,4,51,7,15,69,54,11,12,13,14]

def test489 : PaidTree.Plan ledger 15 :=
  (.endCut face211)

theorem node489 : Proves ledger selector489 :=
  PaidTree.accepted (P := test489) (by decide +kernel)

def selector490 : Fin 15 → Fin 81 := ![0,64,1,2,59,4,51,7,15,69,54,11,12,13,14]

def test490 : PaidTree.Plan ledger 15 :=
  (.endCut face166)

theorem node490 : Proves ledger selector490 :=
  PaidTree.accepted (P := test490) (by decide +kernel)

def selector491 : Fin 15 → Fin 81 := ![0,64,1,2,16,4,51,7,15,69,54,11,12,13,14]

theorem node491 : Proves ledger selector491 := by
  refine divide (g := {5,3,6,0,4}) (t := 59) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 59) node486 (by decide +kernel)
  · exact take_child (i := 3) (t := 59) node487 (by decide +kernel)
  · exact take_child (i := 6) (t := 59) node488 (by decide +kernel)
  · exact take_child (i := 0) (t := 59) node489 (by decide +kernel)
  · exact take_child (i := 4) (t := 59) node490 (by decide +kernel)

def selector492 : Fin 15 → Fin 81 := ![0,68,1,2,16,4,51,7,15,69,10,11,12,13,14]

def test492 : PaidTree.Plan ledger 15 :=
  (.fork r33 7 1 (.endCut face153) (.fork r29 6 10 (.endCut face189) (.proved selector491 node491)))

theorem node492 : Proves ledger selector492 :=
  PaidTree.accepted (P := test492) (by decide +kernel)

def selector493 : Fin 15 → Fin 81 := ![0,68,1,69,16,4,51,7,15,9,10,11,12,13,14]

def test493 : PaidTree.Plan ledger 15 :=
  (.endCut face176)

theorem node493 : Proves ledger selector493 :=
  PaidTree.accepted (P := test493) (by decide +kernel)

def selector494 : Fin 15 → Fin 81 := ![0,64,69,2,16,37,51,7,15,58,54,11,12,13,14]

def test494 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node494 : Proves ledger selector494 :=
  PaidTree.accepted (P := test494) (by decide +kernel)

def selector495 : Fin 15 → Fin 81 := ![0,64,69,37,16,4,51,7,15,58,54,11,12,13,14]

def test495 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node495 : Proves ledger selector495 :=
  PaidTree.accepted (P := test495) (by decide +kernel)

def selector496 : Fin 15 → Fin 81 := ![0,64,69,2,37,4,51,7,15,58,54,11,12,13,14]

def test496 : PaidTree.Plan ledger 15 :=
  (.endCut face203)

theorem node496 : Proves ledger selector496 :=
  PaidTree.accepted (P := test496) (by decide +kernel)

def selector497 : Fin 15 → Fin 81 := ![0,64,69,2,16,4,51,37,15,58,54,11,12,13,14]

def test497 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node497 : Proves ledger selector497 :=
  PaidTree.accepted (P := test497) (by decide +kernel)

def selector498 : Fin 15 → Fin 81 := ![37,64,69,2,16,4,51,7,15,58,54,11,12,13,14]

def test498 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node498 : Proves ledger selector498 :=
  PaidTree.accepted (P := test498) (by decide +kernel)

def selector499 : Fin 15 → Fin 81 := ![0,64,69,2,16,4,37,7,15,58,54,11,12,13,14]

def test499 : PaidTree.Plan ledger 15 :=
  (.endCut face189)

theorem node499 : Proves ledger selector499 :=
  PaidTree.accepted (P := test499) (by decide +kernel)

def selector500 : Fin 15 → Fin 81 := ![0,64,69,2,16,4,51,7,15,58,54,11,12,13,14]

theorem node500 : Proves ledger selector500 := by
  refine divide (g := {5,3,4,7,0,6}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 37) node494 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node495 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node496 (by decide +kernel)
  · exact take_child (i := 7) (t := 37) node497 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node498 (by decide +kernel)
  · exact take_child (i := 6) (t := 37) node499 (by decide +kernel)

def selector501 : Fin 15 → Fin 81 := ![0,68,69,2,16,4,51,7,15,9,10,11,12,13,14]

def test501 : PaidTree.Plan ledger 15 :=
  (.fork r29 6 10 (.fork r33 7 1 (.endCut face153) (.endCut face189)) (.fork r28 6 9 (.fork r33 7 1 (.endCut face153) (.endCut face189)) (.fork r33 7 1 (.endCut face158) (.proved selector500 node500))))

theorem node501 : Proves ledger selector501 :=
  PaidTree.accepted (P := test501) (by decide +kernel)

def selector502 : Fin 15 → Fin 81 := ![0,64,1,2,16,57,51,7,15,58,69,11,12,13,14]

def test502 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node502 : Proves ledger selector502 :=
  PaidTree.accepted (P := test502) (by decide +kernel)

def selector503 : Fin 15 → Fin 81 := ![0,64,1,57,16,4,51,7,15,58,69,11,12,13,14]

def test503 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node503 : Proves ledger selector503 :=
  PaidTree.accepted (P := test503) (by decide +kernel)

def selector504 : Fin 15 → Fin 81 := ![0,64,1,2,16,4,57,7,15,58,69,11,12,13,14]

def test504 : PaidTree.Plan ledger 15 :=
  (.endCut face189)

theorem node504 : Proves ledger selector504 :=
  PaidTree.accepted (P := test504) (by decide +kernel)

def selector505 : Fin 15 → Fin 81 := ![0,64,1,2,57,4,51,7,15,58,69,11,12,13,14]

def test505 : PaidTree.Plan ledger 15 :=
  (.endCut face175)

theorem node505 : Proves ledger selector505 :=
  PaidTree.accepted (P := test505) (by decide +kernel)

def selector506 : Fin 15 → Fin 81 := ![0,64,1,2,16,4,51,7,15,58,69,11,12,13,14]

theorem node506 : Proves ledger selector506 := by
  refine divide (g := {5,3,6,4}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 57) node502 (by decide +kernel)
  · exact take_child (i := 3) (t := 57) node503 (by decide +kernel)
  · exact take_child (i := 6) (t := 57) node504 (by decide +kernel)
  · exact take_child (i := 4) (t := 57) node505 (by decide +kernel)

def selector507 : Fin 15 → Fin 81 := ![0,68,1,2,16,4,51,7,15,9,69,11,12,13,14]

def test507 : PaidTree.Plan ledger 15 :=
  (.fork r28 6 9 (.fork r33 7 1 (.endCut face153) (.endCut face189)) (.fork r33 7 1 (.endCut face158) (.proved selector506 node506)))

theorem node507 : Proves ledger selector507 :=
  PaidTree.accepted (P := test507) (by decide +kernel)

def selector508 : Fin 15 → Fin 81 := ![0,68,1,2,16,69,51,7,15,9,10,11,12,13,14]

def test508 : PaidTree.Plan ledger 15 :=
  (.endCut face177)

theorem node508 : Proves ledger selector508 :=
  PaidTree.accepted (P := test508) (by decide +kernel)

def selector509 : Fin 15 → Fin 81 := ![69,68,1,2,16,56,51,7,15,9,10,11,12,13,14]

def test509 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node509 : Proves ledger selector509 :=
  PaidTree.accepted (P := test509) (by decide +kernel)

def selector510 : Fin 15 → Fin 81 := ![69,68,1,2,16,4,51,56,15,9,10,11,12,13,14]

def test510 : PaidTree.Plan ledger 15 :=
  (.endCut face153)

theorem node510 : Proves ledger selector510 :=
  PaidTree.accepted (P := test510) (by decide +kernel)

def selector511 : Fin 15 → Fin 81 := ![69,68,1,56,16,4,51,7,15,9,10,11,12,13,14]

def test511 : PaidTree.Plan ledger 15 :=
  (.endCut face176)

theorem node511 : Proves ledger selector511 :=
  PaidTree.accepted (P := test511) (by decide +kernel)

def selector512 : Fin 15 → Fin 81 := ![69,56,1,2,16,4,51,7,15,9,10,11,12,13,14]

def test512 : PaidTree.Plan ledger 15 :=
  (.fork r28 6 9 (.endCut face189) (.endCut face211))

theorem node512 : Proves ledger selector512 :=
  PaidTree.accepted (P := test512) (by decide +kernel)

def selector513 : Fin 15 → Fin 81 := ![69,68,1,2,16,4,51,7,15,56,10,11,12,13,14]

def test513 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node513 : Proves ledger selector513 :=
  PaidTree.accepted (P := test513) (by decide +kernel)

def selector514 : Fin 15 → Fin 81 := ![69,68,1,2,16,4,51,7,15,9,10,11,12,13,14]

theorem node514 : Proves ledger selector514 := by
  refine divide (g := {5,7,3,1,9}) (t := 56) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 56) node509 (by decide +kernel)
  · exact take_child (i := 7) (t := 56) node510 (by decide +kernel)
  · exact take_child (i := 3) (t := 56) node511 (by decide +kernel)
  · exact take_child (i := 1) (t := 56) node512 (by decide +kernel)
  · exact take_child (i := 9) (t := 56) node513 (by decide +kernel)

def selector515 : Fin 15 → Fin 81 := ![0,68,1,2,16,4,69,7,15,9,10,11,12,13,14]

def test515 : PaidTree.Plan ledger 15 :=
  (.fork r33 7 1 (.endCut face153) (.endCut face189))

theorem node515 : Proves ledger selector515 :=
  PaidTree.accepted (P := test515) (by decide +kernel)

def selector516 : Fin 15 → Fin 81 := ![0,68,1,2,16,4,51,7,15,9,10,11,12,13,14]

theorem node516 : Proves ledger selector516 := by
  refine divide (g := {9,3,2,10,5,0,6}) (t := 69) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 69) node492 (by decide +kernel)
  · exact take_child (i := 3) (t := 69) node493 (by decide +kernel)
  · exact take_child (i := 2) (t := 69) node501 (by decide +kernel)
  · exact take_child (i := 10) (t := 69) node507 (by decide +kernel)
  · exact take_child (i := 5) (t := 69) node508 (by decide +kernel)
  · exact take_child (i := 0) (t := 69) node514 (by decide +kernel)
  · exact take_child (i := 6) (t := 69) node515 (by decide +kernel)

def selector517 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,68,50,15,9,10,11,12,13,14]

def test517 : PaidTree.Plan ledger 15 :=
  (.endCut face153)

theorem node517 : Proves ledger selector517 :=
  PaidTree.accepted (P := test517) (by decide +kernel)

def selector518 : Fin 15 → Fin 81 := ![0,50,1,2,16,4,68,7,15,9,10,11,12,13,14]

def test518 : PaidTree.Plan ledger 15 :=
  (.fork r33 7 6 (.endCut face153) (.endCut face189))

theorem node518 : Proves ledger selector518 :=
  PaidTree.accepted (P := test518) (by decide +kernel)

def selector519 : Fin 15 → Fin 81 := ![0,30,1,2,16,50,68,7,15,9,10,11,12,13,14]

def test519 : PaidTree.Plan ledger 15 :=
  (.endCut face191)

theorem node519 : Proves ledger selector519 :=
  PaidTree.accepted (P := test519) (by decide +kernel)

def selector520 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,68,7,15,9,10,11,12,13,14]

theorem node520 : Proves ledger selector520 := by
  refine divide (g := {7,1,5}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 50) node517 (by decide +kernel)
  · exact take_child (i := 1) (t := 50) node518 (by decide +kernel)
  · exact take_child (i := 5) (t := 50) node519 (by decide +kernel)

def selector521 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,51,50,15,9,16,11,12,13,14]

def test521 : PaidTree.Plan ledger 15 :=
  (.endCut face215)

theorem node521 : Proves ledger selector521 :=
  PaidTree.accepted (P := test521) (by decide +kernel)

def selector522 : Fin 15 → Fin 81 := ![0,50,1,37,3,4,51,65,15,60,16,11,12,13,14]

def test522 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node522 : Proves ledger selector522 :=
  PaidTree.accepted (P := test522) (by decide +kernel)

def selector523 : Fin 15 → Fin 81 := ![0,50,1,2,3,37,51,65,15,60,16,11,12,13,14]

def test523 : PaidTree.Plan ledger 15 :=
  (.endCut face218)

theorem node523 : Proves ledger selector523 :=
  PaidTree.accepted (P := test523) (by decide +kernel)

def selector524 : Fin 15 → Fin 81 := ![37,50,1,2,3,4,51,65,15,60,16,11,12,13,14]

def test524 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node524 : Proves ledger selector524 :=
  PaidTree.accepted (P := test524) (by decide +kernel)

def selector525 : Fin 15 → Fin 81 := ![0,50,1,2,3,4,51,37,15,60,16,11,12,13,14]

def test525 : PaidTree.Plan ledger 15 :=
  (.endCut face215)

theorem node525 : Proves ledger selector525 :=
  PaidTree.accepted (P := test525) (by decide +kernel)

def selector526 : Fin 15 → Fin 81 := ![0,50,1,2,3,4,51,65,15,60,37,11,12,13,14]

def test526 : PaidTree.Plan ledger 15 :=
  (.endCut face175)

theorem node526 : Proves ledger selector526 :=
  PaidTree.accepted (P := test526) (by decide +kernel)

def selector527 : Fin 15 → Fin 81 := ![0,50,1,2,3,4,51,65,15,60,16,11,12,13,14]

theorem node527 : Proves ledger selector527 := by
  refine divide (g := {3,5,0,7,10}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 37) node522 (by decide +kernel)
  · exact take_child (i := 5) (t := 37) node523 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node524 (by decide +kernel)
  · exact take_child (i := 7) (t := 37) node525 (by decide +kernel)
  · exact take_child (i := 10) (t := 37) node526 (by decide +kernel)

def selector528 : Fin 15 → Fin 81 := ![0,50,1,55,3,4,65,7,15,9,16,11,12,13,14]

def test528 : PaidTree.Plan ledger 15 :=
  (.endCut face176)

theorem node528 : Proves ledger selector528 :=
  PaidTree.accepted (P := test528) (by decide +kernel)

def selector529 : Fin 15 → Fin 81 := ![0,50,1,2,3,55,65,7,15,9,16,11,12,13,14]

def test529 : PaidTree.Plan ledger 15 :=
  (.endCut face218)

theorem node529 : Proves ledger selector529 :=
  PaidTree.accepted (P := test529) (by decide +kernel)

def selector530 : Fin 15 → Fin 81 := ![0,50,1,2,3,4,55,7,15,9,16,11,12,13,14]

def test530 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node530 : Proves ledger selector530 :=
  PaidTree.accepted (P := test530) (by decide +kernel)

def selector531 : Fin 15 → Fin 81 := ![0,50,1,2,3,4,65,7,15,9,55,11,12,13,14]

def test531 : PaidTree.Plan ledger 15 :=
  (.fork r35 6 9 (.endCut face263) (.endCut face175))

theorem node531 : Proves ledger selector531 :=
  PaidTree.accepted (P := test531) (by decide +kernel)

def selector532 : Fin 15 → Fin 81 := ![0,50,1,2,3,4,65,7,15,9,16,11,12,13,14]

theorem node532 : Proves ledger selector532 := by
  refine divide (g := {3,5,6,10}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 55) node528 (by decide +kernel)
  · exact take_child (i := 5) (t := 55) node529 (by decide +kernel)
  · exact take_child (i := 6) (t := 55) node530 (by decide +kernel)
  · exact take_child (i := 10) (t := 55) node531 (by decide +kernel)

def selector533 : Fin 15 → Fin 81 := ![0,50,1,2,3,4,51,7,15,9,16,11,12,13,14]

def test533 : PaidTree.Plan ledger 15 :=
  (.fork r36 7 6 (.fork r35 7 9 (.endCut face215) (.proved selector527 node527)) (.proved selector532 node532))

theorem node533 : Proves ledger selector533 :=
  PaidTree.accepted (P := test533) (by decide +kernel)

def selector534 : Fin 15 → Fin 81 := ![0,30,1,2,3,50,51,32,15,9,16,11,12,13,14]

def test534 : PaidTree.Plan ledger 15 :=
  (.endCut face215)

theorem node534 : Proves ledger selector534 :=
  PaidTree.accepted (P := test534) (by decide +kernel)

def selector535 : Fin 15 → Fin 81 := ![0,32,1,2,3,50,51,7,15,9,16,11,12,13,14]

def test535 : PaidTree.Plan ledger 15 :=
  (.endCut face218)

theorem node535 : Proves ledger selector535 :=
  PaidTree.accepted (P := test535) (by decide +kernel)

def selector536 : Fin 15 → Fin 81 := ![0,30,1,32,3,50,51,7,15,9,16,11,12,13,14]

def test536 : PaidTree.Plan ledger 15 :=
  (.endCut face219)

theorem node536 : Proves ledger selector536 :=
  PaidTree.accepted (P := test536) (by decide +kernel)

def selector537 : Fin 15 → Fin 81 := ![0,30,1,2,3,50,51,7,15,9,16,11,12,13,14]

theorem node537 : Proves ledger selector537 := by
  refine divide (g := {7,1,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 32) node534 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node535 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node536 (by decide +kernel)

def selector538 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,51,7,15,9,16,11,12,13,14]

theorem node538 : Proves ledger selector538 := by
  refine divide (g := {7,1,5}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 50) node521 (by decide +kernel)
  · exact take_child (i := 1) (t := 50) node533 (by decide +kernel)
  · exact take_child (i := 5) (t := 50) node537 (by decide +kernel)

def selector539 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,51,7,15,9,10,11,12,13,14]

def test539 : PaidTree.Plan ledger 15 :=
  (.fork r7 4 10 (.fork r34 1 6 (.proved selector516 node516) (.proved selector520 node520)) (.proved selector538 node538))

theorem node539 : Proves ledger selector539 :=
  PaidTree.accepted (P := test539) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
