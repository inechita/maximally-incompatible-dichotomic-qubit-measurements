import QubitMeasurements.Seven.TenJoint2926Ops02

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector405 : Fin 16 → Fin 121 := ![0,1,75,83,16,4,5,6,8,9,10,11,12,13,14,15]

theorem node405 : Proves ledger selector405 := by
  refine divide (g := {4,9,10}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 24) node402 (by decide +kernel)
  · exact take_child (i := 9) (t := 24) node403 (by decide +kernel)
  · exact take_child (i := 10) (t := 24) node404 (by decide +kernel)

def selector406 : Fin 16 → Fin 121 := ![0,1,32,73,16,4,5,6,8,9,10,11,12,13,14,15]

def test406 : PaidTree.Plan ledger 16 :=
  (.fork r50 10 3 (.endCut face154) (.fork r49 1 2 (.endCut face153) (.proved selector405 node405)))

theorem node406 : Proves ledger selector406 :=
  PaidTree.accepted (P := test406) (by decide +kernel)

def selector407 : Fin 16 → Fin 121 := ![0,1,30,73,16,4,5,6,8,9,10,11,12,13,14,15]

theorem node407 : Proves ledger selector407 := by
  refine divide (g := {9,7,4,10,0,1,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 32) node390 (by decide +kernel)
  · exact take_child (i := 7) (t := 32) node391 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node392 (by decide +kernel)
  · exact take_child (i := 10) (t := 32) node399 (by decide +kernel)
  · exact take_child (i := 0) (t := 32) node400 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node401 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node406 (by decide +kernel)

def selector408 : Fin 16 → Fin 121 := ![0,1,83,24,16,4,5,43,8,9,10,11,12,13,14,15]

def test408 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node408 : Proves ledger selector408 :=
  PaidTree.accepted (P := test408) (by decide +kernel)

def selector409 : Fin 16 → Fin 121 := ![0,1,83,24,16,4,5,6,8,43,10,11,12,13,14,15]

def test409 : PaidTree.Plan ledger 16 :=
  (.endCut face161)

theorem node409 : Proves ledger selector409 :=
  PaidTree.accepted (P := test409) (by decide +kernel)

def selector410 : Fin 16 → Fin 121 := ![0,1,83,24,43,4,5,6,8,9,10,11,12,13,14,15]

def test410 : PaidTree.Plan ledger 16 :=
  (.endCut face151)

theorem node410 : Proves ledger selector410 :=
  PaidTree.accepted (P := test410) (by decide +kernel)

def selector411 : Fin 16 → Fin 121 := ![0,1,83,24,16,4,5,6,8,9,43,11,12,13,14,15]

def test411 : PaidTree.Plan ledger 16 :=
  (.endCut face160)

theorem node411 : Proves ledger selector411 :=
  PaidTree.accepted (P := test411) (by decide +kernel)

def selector412 : Fin 16 → Fin 121 := ![0,1,83,24,16,4,5,6,8,9,10,11,12,13,14,15]

theorem node412 : Proves ledger selector412 := by
  refine divide (g := {7,9,4,10}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 43) node408 (by decide +kernel)
  · exact take_child (i := 9) (t := 43) node409 (by decide +kernel)
  · exact take_child (i := 4) (t := 43) node410 (by decide +kernel)
  · exact take_child (i := 10) (t := 43) node411 (by decide +kernel)

def selector413 : Fin 16 → Fin 121 := ![0,1,73,17,16,4,5,6,8,9,10,11,12,13,14,15]

def test413 : PaidTree.Plan ledger 16 :=
  (.fork r50 10 2 (.endCut face154) (.fork r2 10 3 (.endCut face160) (.proved selector412 node412)))

theorem node413 : Proves ledger selector413 :=
  PaidTree.accepted (P := test413) (by decide +kernel)

def selector414 : Fin 16 → Fin 121 := ![0,1,30,17,16,4,5,6,8,9,10,11,12,13,14,15]

theorem node414 : Proves ledger selector414 := by
  refine divide (g := {7,4,0,9,1,3,2}) (t := 73) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 73) node370 (by decide +kernel)
  · exact take_child (i := 4) (t := 73) node381 (by decide +kernel)
  · exact take_child (i := 0) (t := 73) node382 (by decide +kernel)
  · exact take_child (i := 9) (t := 73) node388 (by decide +kernel)
  · exact take_child (i := 1) (t := 73) node389 (by decide +kernel)
  · exact take_child (i := 3) (t := 73) node407 (by decide +kernel)
  · exact take_child (i := 2) (t := 73) node413 (by decide +kernel)

def selector415 : Fin 16 → Fin 121 := ![0,1,94,2,16,4,17,68,8,9,24,11,12,13,14,15]

def test415 : PaidTree.Plan ledger 16 :=
  (.endCut face164)

theorem node415 : Proves ledger selector415 :=
  PaidTree.accepted (P := test415) (by decide +kernel)

def selector416 : Fin 16 → Fin 121 := ![0,1,30,94,16,4,17,68,8,9,24,11,12,13,14,15]

def test416 : PaidTree.Plan ledger 16 :=
  (.endCut face165)

theorem node416 : Proves ledger selector416 :=
  PaidTree.accepted (P := test416) (by decide +kernel)

def selector417 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,17,94,8,9,24,11,12,13,14,15]

def test417 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node417 : Proves ledger selector417 :=
  PaidTree.accepted (P := test417) (by decide +kernel)

def selector418 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,17,68,8,9,24,11,12,13,14,15]

theorem node418 : Proves ledger selector418 := by
  refine divide (g := {2,3,7}) (t := 94) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 94) node415 (by decide +kernel)
  · exact take_child (i := 3) (t := 94) node416 (by decide +kernel)
  · exact take_child (i := 7) (t := 94) node417 (by decide +kernel)

def selector419 : Fin 16 → Fin 121 := ![0,68,30,2,16,4,17,6,8,9,24,11,12,13,14,15]

def test419 : PaidTree.Plan ledger 16 :=
  (.fork r52 2 1 (.fork r51 3 2 (.endCut face167) (.endCut face172)) (.endCut face93))

theorem node419 : Proves ledger selector419 :=
  PaidTree.accepted (P := test419) (by decide +kernel)

def selector420 : Fin 16 → Fin 121 := ![68,1,30,2,16,4,17,6,8,9,24,11,12,13,14,15]

def test420 : PaidTree.Plan ledger 16 :=
  (.fork r52 2 0 (.endCut face170) (.endCut face91))

theorem node420 : Proves ledger selector420 :=
  PaidTree.accepted (P := test420) (by decide +kernel)

def selector421 : Fin 16 → Fin 121 := ![0,82,81,2,68,4,17,6,8,9,24,11,12,13,14,15]

def test421 : PaidTree.Plan ledger 16 :=
  (.endCut face172)

theorem node421 : Proves ledger selector421 :=
  PaidTree.accepted (P := test421) (by decide +kernel)

def selector422 : Fin 16 → Fin 121 := ![0,1,81,2,68,4,82,6,8,9,24,11,12,13,14,15]

def test422 : PaidTree.Plan ledger 16 :=
  (.endCut face173)

theorem node422 : Proves ledger selector422 :=
  PaidTree.accepted (P := test422) (by decide +kernel)

def selector423 : Fin 16 → Fin 121 := ![82,1,81,2,68,4,17,6,8,9,24,11,12,13,14,15]

def test423 : PaidTree.Plan ledger 16 :=
  (.fork r5 6 5 (.endCut face174) (.endCut face175))

theorem node423 : Proves ledger selector423 :=
  PaidTree.accepted (P := test423) (by decide +kernel)

def selector424 : Fin 16 → Fin 121 := ![0,1,81,2,68,4,17,6,8,9,24,11,12,13,14,15]

theorem node424 : Proves ledger selector424 := by
  refine divide (g := {1,6,0}) (t := 82) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 82) node421 (by decide +kernel)
  · exact take_child (i := 6) (t := 82) node422 (by decide +kernel)
  · exact take_child (i := 0) (t := 82) node423 (by decide +kernel)

def selector425 : Fin 16 → Fin 121 := ![81,1,30,2,68,4,17,6,8,9,24,11,12,13,14,15]

def test425 : PaidTree.Plan ledger 16 :=
  (.fork r54 4 2 (.fork r53 1 0 (.endCut face91) (.endCut face91)) (.fork r5 6 5 (.endCut face174) (.endCut face175)))

theorem node425 : Proves ledger selector425 :=
  PaidTree.accepted (P := test425) (by decide +kernel)

def selector426 : Fin 16 → Fin 121 := ![0,46,30,2,68,4,17,6,8,9,81,11,12,13,14,15]

def test426 : PaidTree.Plan ledger 16 :=
  (.fork r54 4 2 (.fork r55 2 1 (.endCut face176) (.endCut face93)) (.fork r56 4 3 (.endCut face176) (.endCut face167)))

theorem node426 : Proves ledger selector426 :=
  PaidTree.accepted (P := test426) (by decide +kernel)

def selector427 : Fin 16 → Fin 121 := ![0,1,30,2,68,4,46,6,8,9,81,11,12,13,14,15]

def test427 : PaidTree.Plan ledger 16 :=
  (.fork r57 6 2 (.fork r54 4 2 (.endCut face29) (.endCut face173)) (.endCut face173))

theorem node427 : Proves ledger selector427 :=
  PaidTree.accepted (P := test427) (by decide +kernel)

def selector428 : Fin 16 → Fin 121 := ![0,1,30,2,94,4,17,31,8,9,81,11,12,13,14,15]

def test428 : PaidTree.Plan ledger 16 :=
  (.endCut face88)

theorem node428 : Proves ledger selector428 :=
  PaidTree.accepted (P := test428) (by decide +kernel)

def selector429 : Fin 16 → Fin 121 := ![0,1,30,94,68,4,17,31,8,9,81,11,12,13,14,15]

def test429 : PaidTree.Plan ledger 16 :=
  (.endCut face165)

theorem node429 : Proves ledger selector429 :=
  PaidTree.accepted (P := test429) (by decide +kernel)

def selector430 : Fin 16 → Fin 121 := ![0,1,94,2,68,4,17,31,8,9,81,11,12,13,14,15]

def test430 : PaidTree.Plan ledger 16 :=
  (.endCut face164)

theorem node430 : Proves ledger selector430 :=
  PaidTree.accepted (P := test430) (by decide +kernel)

def selector431 : Fin 16 → Fin 121 := ![0,1,30,2,68,4,17,31,8,9,81,11,12,13,14,15]

theorem node431 : Proves ledger selector431 := by
  refine divide (g := {4,3,2}) (t := 94) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 94) node428 (by decide +kernel)
  · exact take_child (i := 3) (t := 94) node429 (by decide +kernel)
  · exact take_child (i := 2) (t := 94) node430 (by decide +kernel)

def selector432 : Fin 16 → Fin 121 := ![0,1,30,2,68,4,17,46,8,9,81,11,12,13,14,15]

def test432 : PaidTree.Plan ledger 16 :=
  (.fork r55 2 7 (.endCut face164) (.proved selector431 node431))

theorem node432 : Proves ledger selector432 :=
  PaidTree.accepted (P := test432) (by decide +kernel)

def selector433 : Fin 16 → Fin 121 := ![46,1,30,2,68,4,17,6,8,9,81,11,12,13,14,15]

def test433 : PaidTree.Plan ledger 16 :=
  (.fork r59 10 1 (.fork r55 2 0 (.endCut face170) (.fork r52 2 4 (.endCut face170) (.endCut face91))) (.fork r58 5 4 (.endCut face179) (.endCut face180)))

theorem node433 : Proves ledger selector433 :=
  PaidTree.accepted (P := test433) (by decide +kernel)

def selector434 : Fin 16 → Fin 121 := ![0,1,30,2,68,4,17,6,8,9,81,11,12,13,14,15]

theorem node434 : Proves ledger selector434 := by
  refine divide (g := {1,6,7,0}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 46) node426 (by decide +kernel)
  · exact take_child (i := 6) (t := 46) node427 (by decide +kernel)
  · exact take_child (i := 7) (t := 46) node432 (by decide +kernel)
  · exact take_child (i := 0) (t := 46) node433 (by decide +kernel)

def selector435 : Fin 16 → Fin 121 := ![0,1,30,2,68,4,17,6,8,9,24,11,12,13,14,15]

theorem node435 : Proves ledger selector435 := by
  refine divide (g := {2,0,10}) (t := 81) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 81) node424 (by decide +kernel)
  · exact take_child (i := 0) (t := 81) node425 (by decide +kernel)
  · exact take_child (i := 10) (t := 81) node434 (by decide +kernel)

def selector436 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,17,6,8,9,24,11,12,13,14,15]

theorem node436 : Proves ledger selector436 := by
  refine divide (g := {7,1,0,4}) (t := 68) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 68) node418 (by decide +kernel)
  · exact take_child (i := 1) (t := 68) node419 (by decide +kernel)
  · exact take_child (i := 0) (t := 68) node420 (by decide +kernel)
  · exact take_child (i := 4) (t := 68) node435 (by decide +kernel)

def selector437 : Fin 16 → Fin 121 := ![0,1,30,2,18,4,24,6,8,9,10,11,12,13,14,15]

def test437 : PaidTree.Plan ledger 16 :=
  (.fork r3 15 5 (.endCut face188) (.endCut face189))

theorem node437 : Proves ledger selector437 :=
  PaidTree.accepted (P := test437) (by decide +kernel)

def selector438 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,24,18,8,9,10,11,12,13,14,15]

def test438 : PaidTree.Plan ledger 16 :=
  (.endCut face30)

theorem node438 : Proves ledger selector438 :=
  PaidTree.accepted (P := test438) (by decide +kernel)

def selector439 : Fin 16 → Fin 121 := ![0,18,30,2,16,4,24,6,8,9,10,11,12,13,14,15]

def test439 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node439 : Proves ledger selector439 :=
  PaidTree.accepted (P := test439) (by decide +kernel)

def selector440 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,24,6,8,18,10,11,12,13,14,15]

def test440 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node440 : Proves ledger selector440 :=
  PaidTree.accepted (P := test440) (by decide +kernel)

def selector441 : Fin 16 → Fin 121 := ![18,1,30,2,16,4,24,6,8,9,10,11,12,13,14,15]

def test441 : PaidTree.Plan ledger 16 :=
  (.fork r60 2 0 (.endCut face91) (.endCut face91))

theorem node441 : Proves ledger selector441 :=
  PaidTree.accepted (P := test441) (by decide +kernel)

def selector442 : Fin 16 → Fin 121 := ![0,84,30,2,20,96,24,6,8,9,18,11,12,13,14,97]

def test442 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node442 : Proves ledger selector442 :=
  PaidTree.accepted (P := test442) (by decide +kernel)

def selector443 : Fin 16 → Fin 121 := ![84,1,30,2,20,96,24,6,8,9,18,11,12,13,14,97]

def test443 : PaidTree.Plan ledger 16 :=
  (.endCut face187)

theorem node443 : Proves ledger selector443 :=
  PaidTree.accepted (P := test443) (by decide +kernel)

def selector444 : Fin 16 → Fin 121 := ![0,1,30,2,84,96,24,6,8,9,18,11,12,13,14,97]

def test444 : PaidTree.Plan ledger 16 :=
  (.endCut face188)

theorem node444 : Proves ledger selector444 :=
  PaidTree.accepted (P := test444) (by decide +kernel)

def selector445 : Fin 16 → Fin 121 := ![0,1,30,2,20,96,24,6,8,9,18,11,12,13,14,97]

theorem node445 : Proves ledger selector445 := by
  refine divide (g := {1,0,4}) (t := 84) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 84) node442 (by decide +kernel)
  · exact take_child (i := 0) (t := 84) node443 (by decide +kernel)
  · exact take_child (i := 4) (t := 84) node444 (by decide +kernel)

def selector446 : Fin 16 → Fin 121 := ![0,98,30,20,31,4,24,6,8,9,18,11,12,13,14,15]

def test446 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node446 : Proves ledger selector446 :=
  PaidTree.accepted (P := test446) (by decide +kernel)

def selector447 : Fin 16 → Fin 121 := ![98,1,30,20,31,4,24,6,8,9,18,11,12,13,14,15]

def test447 : PaidTree.Plan ledger 16 :=
  (.endCut face91)

theorem node447 : Proves ledger selector447 :=
  PaidTree.accepted (P := test447) (by decide +kernel)

def selector448 : Fin 16 → Fin 121 := ![0,1,30,20,31,4,24,98,8,9,18,11,12,13,14,15]

def test448 : PaidTree.Plan ledger 16 :=
  (.endCut face88)

theorem node448 : Proves ledger selector448 :=
  PaidTree.accepted (P := test448) (by decide +kernel)

def selector449 : Fin 16 → Fin 121 := ![0,1,98,20,31,4,24,6,8,9,18,11,12,13,14,15]

def test449 : PaidTree.Plan ledger 16 :=
  (.endCut face191)

theorem node449 : Proves ledger selector449 :=
  PaidTree.accepted (P := test449) (by decide +kernel)

def selector450 : Fin 16 → Fin 121 := ![0,1,30,20,31,98,24,6,8,9,18,11,12,13,14,15]

def test450 : PaidTree.Plan ledger 16 :=
  (.endCut face189)

theorem node450 : Proves ledger selector450 :=
  PaidTree.accepted (P := test450) (by decide +kernel)

def selector451 : Fin 16 → Fin 121 := ![0,1,30,98,31,4,24,6,8,9,18,11,12,13,14,15]

def test451 : PaidTree.Plan ledger 16 :=
  (.endCut face192)

theorem node451 : Proves ledger selector451 :=
  PaidTree.accepted (P := test451) (by decide +kernel)

def selector452 : Fin 16 → Fin 121 := ![0,1,30,20,31,4,24,6,8,9,18,11,12,13,14,15]

theorem node452 : Proves ledger selector452 := by
  refine divide (g := {1,0,7,2,5,3}) (t := 98) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 98) node446 (by decide +kernel)
  · exact take_child (i := 0) (t := 98) node447 (by decide +kernel)
  · exact take_child (i := 7) (t := 98) node448 (by decide +kernel)
  · exact take_child (i := 2) (t := 98) node449 (by decide +kernel)
  · exact take_child (i := 5) (t := 98) node450 (by decide +kernel)
  · exact take_child (i := 3) (t := 98) node451 (by decide +kernel)

def selector453 : Fin 16 → Fin 121 := ![0,1,30,20,16,4,24,6,8,31,18,11,12,13,14,15]

def test453 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node453 : Proves ledger selector453 :=
  PaidTree.accepted (P := test453) (by decide +kernel)

def selector454 : Fin 16 → Fin 121 := ![0,1,30,20,16,4,24,31,8,9,18,11,12,13,14,15]

def test454 : PaidTree.Plan ledger 16 :=
  (.endCut face88)

theorem node454 : Proves ledger selector454 :=
  PaidTree.accepted (P := test454) (by decide +kernel)

def selector455 : Fin 16 → Fin 121 := ![0,31,30,20,16,4,24,6,8,9,18,11,12,13,14,15]

def test455 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node455 : Proves ledger selector455 :=
  PaidTree.accepted (P := test455) (by decide +kernel)

def selector456 : Fin 16 → Fin 121 := ![31,1,30,20,16,4,24,6,8,9,18,11,12,13,14,15]

def test456 : PaidTree.Plan ledger 16 :=
  (.fork r63 10 2 (.endCut face91) (.endCut face91))

theorem node456 : Proves ledger selector456 :=
  PaidTree.accepted (P := test456) (by decide +kernel)

def selector457 : Fin 16 → Fin 121 := ![0,1,31,20,16,4,24,6,8,9,18,11,12,13,14,15]

def test457 : PaidTree.Plan ledger 16 :=
  (.fork r7 5 4 (.endCut face194) (.endCut face191))

theorem node457 : Proves ledger selector457 :=
  PaidTree.accepted (P := test457) (by decide +kernel)

def selector458 : Fin 16 → Fin 121 := ![0,1,30,20,16,4,24,6,8,9,18,11,12,13,14,15]

theorem node458 : Proves ledger selector458 := by
  refine divide (g := {4,9,7,1,0,2}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 31) node452 (by decide +kernel)
  · exact take_child (i := 9) (t := 31) node453 (by decide +kernel)
  · exact take_child (i := 7) (t := 31) node454 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node455 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node456 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node457 (by decide +kernel)

def selector459 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,24,6,8,9,18,11,12,13,14,15]

def test459 : PaidTree.Plan ledger 16 :=
  (.fork r1 4 3 (.fork r62 5 4 (.fork r61 15 5 (.proved selector445 node445) (.endCut face189)) (.fork r61 15 4 (.endCut face188) (.fork r3 15 5 (.endCut face188) (.endCut face189)))) (.proved selector458 node458))

theorem node459 : Proves ledger selector459 :=
  PaidTree.accepted (P := test459) (by decide +kernel)

def selector460 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,24,6,8,9,10,11,12,13,14,15]

theorem node460 : Proves ledger selector460 := by
  refine divide (g := {4,7,1,9,0,10}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 18) node437 (by decide +kernel)
  · exact take_child (i := 7) (t := 18) node438 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node439 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node440 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node441 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node459 (by decide +kernel)

def selector461 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,17,6,8,9,10,11,12,13,14,15]

def test461 : PaidTree.Plan ledger 16 :=
  (.fork r2 10 6 (.proved selector436 node436) (.proved selector460 node460))

theorem node461 : Proves ledger selector461 :=
  PaidTree.accepted (P := test461) (by decide +kernel)

def selector462 : Fin 16 → Fin 121 := ![0,46,30,2,16,4,22,6,8,17,10,11,12,13,14,15]

def test462 : PaidTree.Plan ledger 16 :=
  (.fork r22 10 1 (.fork r55 2 1 (.endCut face172) (.endCut face93)) (.endCut face93))

theorem node462 : Proves ledger selector462 :=
  PaidTree.accepted (P := test462) (by decide +kernel)

def selector463 : Fin 16 → Fin 121 := ![46,1,30,2,16,4,22,6,8,17,10,11,12,13,14,15]

def test463 : PaidTree.Plan ledger 16 :=
  (.fork r22 10 0 (.fork r57 0 2 (.endCut face91) (.endCut face170)) (.endCut face91))

theorem node463 : Proves ledger selector463 :=
  PaidTree.accepted (P := test463) (by decide +kernel)

def selector464 : Fin 16 → Fin 121 := ![0,82,85,2,16,4,22,46,8,17,10,11,12,13,14,15]

def test464 : PaidTree.Plan ledger 16 :=
  (.fork r22 10 7 (.fork r64 7 2 (.endCut face198) (.endCut face172)) (.endCut face198))

theorem node464 : Proves ledger selector464 :=
  PaidTree.accepted (P := test464) (by decide +kernel)

def selector465 : Fin 16 → Fin 121 := ![0,1,85,2,16,4,22,46,8,82,10,11,12,13,14,15]

def test465 : PaidTree.Plan ledger 16 :=
  (.endCut face199)

theorem node465 : Proves ledger selector465 :=
  PaidTree.accepted (P := test465) (by decide +kernel)

def selector466 : Fin 16 → Fin 121 := ![82,1,85,2,16,4,22,46,8,17,10,11,12,13,14,15]

def test466 : PaidTree.Plan ledger 16 :=
  (.fork r22 10 7 (.endCut face200) (.endCut face201))

theorem node466 : Proves ledger selector466 :=
  PaidTree.accepted (P := test466) (by decide +kernel)

def selector467 : Fin 16 → Fin 121 := ![0,1,85,2,16,4,22,46,8,17,10,11,12,13,14,15]

theorem node467 : Proves ledger selector467 := by
  refine divide (g := {1,9,0}) (t := 82) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 82) node464 (by decide +kernel)
  · exact take_child (i := 9) (t := 82) node465 (by decide +kernel)
  · exact take_child (i := 0) (t := 82) node466 (by decide +kernel)

def selector468 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,22,46,8,17,10,11,12,13,14,15]

def test468 : PaidTree.Plan ledger 16 :=
  (.fork r65 6 2 (.fork r22 10 7 (.fork r57 7 2 (.endCut face196) (.endCut face197)) (.fork r2 10 9 (.endCut face196) (.endCut face183))) (.proved selector467 node467))

theorem node468 : Proves ledger selector468 :=
  PaidTree.accepted (P := test468) (by decide +kernel)

def selector469 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,22,6,8,46,10,11,12,13,14,15]

def test469 : PaidTree.Plan ledger 16 :=
  (.fork r57 9 2 (.endCut face183) (.fork r22 10 9 (.endCut face304) (.endCut face183)))

theorem node469 : Proves ledger selector469 :=
  PaidTree.accepted (P := test469) (by decide +kernel)

def selector470 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,22,6,8,17,10,11,12,13,14,15]

theorem node470 : Proves ledger selector470 := by
  refine divide (g := {1,0,7,9}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 46) node462 (by decide +kernel)
  · exact take_child (i := 0) (t := 46) node463 (by decide +kernel)
  · exact take_child (i := 7) (t := 46) node468 (by decide +kernel)
  · exact take_child (i := 9) (t := 46) node469 (by decide +kernel)

def selector471 : Fin 16 → Fin 121 := ![0,1,30,22,16,4,5,6,8,32,10,11,12,13,14,15]

def test471 : PaidTree.Plan ledger 16 :=
  (.endCut face161)

theorem node471 : Proves ledger selector471 :=
  PaidTree.accepted (P := test471) (by decide +kernel)

def selector472 : Fin 16 → Fin 121 := ![0,1,85,22,16,4,5,32,8,82,10,11,12,13,14,15]

def test472 : PaidTree.Plan ledger 16 :=
  (.endCut face203)

theorem node472 : Proves ledger selector472 :=
  PaidTree.accepted (P := test472) (by decide +kernel)

def selector473 : Fin 16 → Fin 121 := ![0,82,85,22,16,4,5,32,8,17,10,11,12,13,14,15]

def test473 : PaidTree.Plan ledger 16 :=
  (.endCut face204)

theorem node473 : Proves ledger selector473 :=
  PaidTree.accepted (P := test473) (by decide +kernel)

def selector474 : Fin 16 → Fin 121 := ![82,1,85,22,16,4,5,32,8,17,10,11,12,13,14,15]

def test474 : PaidTree.Plan ledger 16 :=
  (.endCut face205)

theorem node474 : Proves ledger selector474 :=
  PaidTree.accepted (P := test474) (by decide +kernel)

def selector475 : Fin 16 → Fin 121 := ![0,1,85,22,16,4,5,32,8,17,10,11,12,13,14,15]

theorem node475 : Proves ledger selector475 := by
  refine divide (g := {9,1,0}) (t := 82) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 82) node472 (by decide +kernel)
  · exact take_child (i := 1) (t := 82) node473 (by decide +kernel)
  · exact take_child (i := 0) (t := 82) node474 (by decide +kernel)

def selector476 : Fin 16 → Fin 121 := ![0,1,30,22,16,4,5,32,8,17,10,11,12,13,14,15]

def test476 : PaidTree.Plan ledger 16 :=
  (.fork r65 3 2 (.endCut face158) (.proved selector475 node475))

theorem node476 : Proves ledger selector476 :=
  PaidTree.accepted (P := test476) (by decide +kernel)

def selector477 : Fin 16 → Fin 121 := ![32,1,30,22,16,4,5,6,8,17,10,11,12,13,14,15]

def test477 : PaidTree.Plan ledger 16 :=
  (.endCut face156)

theorem node477 : Proves ledger selector477 :=
  PaidTree.accepted (P := test477) (by decide +kernel)

def selector478 : Fin 16 → Fin 121 := ![0,32,30,22,16,4,5,6,8,17,10,11,12,13,14,15]

def test478 : PaidTree.Plan ledger 16 :=
  (.endCut face153)

theorem node478 : Proves ledger selector478 :=
  PaidTree.accepted (P := test478) (by decide +kernel)

def selector479 : Fin 16 → Fin 121 := ![0,1,32,22,16,4,5,6,8,17,10,11,12,13,14,15]

def test479 : PaidTree.Plan ledger 16 :=
  (.fork r2 10 9 (.endCut face206) (.endCut face161))

theorem node479 : Proves ledger selector479 :=
  PaidTree.accepted (P := test479) (by decide +kernel)

def selector480 : Fin 16 → Fin 121 := ![0,1,30,22,16,4,5,6,8,31,32,11,12,13,14,15]

def test480 : PaidTree.Plan ledger 16 :=
  (.endCut face161)

theorem node480 : Proves ledger selector480 :=
  PaidTree.accepted (P := test480) (by decide +kernel)

def selector481 : Fin 16 → Fin 121 := ![0,37,30,22,16,4,5,31,8,17,32,11,12,13,14,15]

def test481 : PaidTree.Plan ledger 16 :=
  (.endCut face47)

theorem node481 : Proves ledger selector481 :=
  PaidTree.accepted (P := test481) (by decide +kernel)

def selector482 : Fin 16 → Fin 121 := ![37,1,30,22,16,4,5,31,8,17,32,11,12,13,14,15]

def test482 : PaidTree.Plan ledger 16 :=
  (.endCut face156)

theorem node482 : Proves ledger selector482 :=
  PaidTree.accepted (P := test482) (by decide +kernel)

def selector483 : Fin 16 → Fin 121 := ![0,1,37,22,16,4,5,31,8,17,32,11,12,13,14,15]

def test483 : PaidTree.Plan ledger 16 :=
  (.endCut face207)

theorem node483 : Proves ledger selector483 :=
  PaidTree.accepted (P := test483) (by decide +kernel)

def selector484 : Fin 16 → Fin 121 := ![0,1,30,22,16,4,5,31,8,37,32,11,12,13,14,15]

def test484 : PaidTree.Plan ledger 16 :=
  (.endCut face161)

theorem node484 : Proves ledger selector484 :=
  PaidTree.accepted (P := test484) (by decide +kernel)

def selector485 : Fin 16 → Fin 121 := ![0,1,30,22,16,4,5,31,8,17,32,11,12,13,14,15]

theorem node485 : Proves ledger selector485 := by
  refine divide (g := {1,0,2,9}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 37) node481 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node482 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node483 (by decide +kernel)
  · exact take_child (i := 9) (t := 37) node484 (by decide +kernel)

def selector486 : Fin 16 → Fin 121 := ![31,1,30,22,16,4,5,6,8,17,32,11,12,13,14,15]

def test486 : PaidTree.Plan ledger 16 :=
  (.endCut face156)

theorem node486 : Proves ledger selector486 :=
  PaidTree.accepted (P := test486) (by decide +kernel)

def selector487 : Fin 16 → Fin 121 := ![0,31,30,22,16,4,5,6,8,17,32,11,12,13,14,15]

def test487 : PaidTree.Plan ledger 16 :=
  (.endCut face153)

theorem node487 : Proves ledger selector487 :=
  PaidTree.accepted (P := test487) (by decide +kernel)

def selector488 : Fin 16 → Fin 121 := ![0,1,31,22,16,4,5,6,8,17,32,11,12,13,14,15]

def test488 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node488 : Proves ledger selector488 :=
  PaidTree.accepted (P := test488) (by decide +kernel)

def selector489 : Fin 16 → Fin 121 := ![0,1,30,22,16,4,5,6,8,17,32,11,12,13,14,15]

theorem node489 : Proves ledger selector489 := by
  refine divide (g := {9,7,0,1,2}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 31) node480 (by decide +kernel)
  · exact take_child (i := 7) (t := 31) node485 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node486 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node487 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node488 (by decide +kernel)

def selector490 : Fin 16 → Fin 121 := ![0,1,30,22,16,4,5,6,8,17,10,11,12,13,14,15]

theorem node490 : Proves ledger selector490 := by
  refine divide (g := {9,7,0,1,2,10}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 32) node471 (by decide +kernel)
  · exact take_child (i := 7) (t := 32) node476 (by decide +kernel)
  · exact take_child (i := 0) (t := 32) node477 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node478 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node479 (by decide +kernel)
  · exact take_child (i := 10) (t := 32) node489 (by decide +kernel)

def selector491 : Fin 16 → Fin 121 := ![0,69,30,86,16,4,5,22,8,17,10,11,12,13,14,15]

def test491 : PaidTree.Plan ledger 16 :=
  (.endCut face208)

theorem node491 : Proves ledger selector491 :=
  PaidTree.accepted (P := test491) (by decide +kernel)

def selector492 : Fin 16 → Fin 121 := ![0,84,30,2,16,4,99,22,8,86,10,11,12,13,14,15]

def test492 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node492 : Proves ledger selector492 :=
  PaidTree.accepted (P := test492) (by decide +kernel)

def selector493 : Fin 16 → Fin 121 := ![0,84,30,99,16,4,5,22,8,86,10,11,12,13,14,15]

def test493 : PaidTree.Plan ledger 16 :=
  (.endCut face208)

theorem node493 : Proves ledger selector493 :=
  PaidTree.accepted (P := test493) (by decide +kernel)

def selector494 : Fin 16 → Fin 121 := ![0,84,30,66,16,4,5,22,8,99,10,11,12,13,14,15]

def test494 : PaidTree.Plan ledger 16 :=
  (.endCut face208)

theorem node494 : Proves ledger selector494 :=
  PaidTree.accepted (P := test494) (by decide +kernel)

def selector495 : Fin 16 → Fin 121 := ![0,84,30,2,16,4,66,22,8,99,10,11,12,13,14,15]

def test495 : PaidTree.Plan ledger 16 :=
  (.endCut face93)

theorem node495 : Proves ledger selector495 :=
  PaidTree.accepted (P := test495) (by decide +kernel)

def selector496 : Fin 16 → Fin 121 := ![66,84,30,2,16,4,5,22,8,99,10,11,12,13,14,15]

def test496 : PaidTree.Plan ledger 16 :=
  (.endCut face210)

theorem node496 : Proves ledger selector496 :=
  PaidTree.accepted (P := test496) (by decide +kernel)

def selector497 : Fin 16 → Fin 121 := ![0,84,30,2,16,4,5,22,8,99,10,11,12,13,14,15]

theorem node497 : Proves ledger selector497 := by
  refine divide (g := {3,6,0}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 66) node494 (by decide +kernel)
  · exact take_child (i := 6) (t := 66) node495 (by decide +kernel)
  · exact take_child (i := 0) (t := 66) node496 (by decide +kernel)

def selector498 : Fin 16 → Fin 121 := ![0,84,30,2,16,4,5,22,8,86,10,11,12,13,14,15]

theorem node498 : Proves ledger selector498 := by
  refine divide (g := {6,3,9}) (t := 99) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 99) node492 (by decide +kernel)
  · exact take_child (i := 3) (t := 99) node493 (by decide +kernel)
  · exact take_child (i := 9) (t := 99) node497 (by decide +kernel)

def selector499 : Fin 16 → Fin 121 := ![0,69,30,2,16,4,5,22,8,86,10,11,12,13,14,15]

def test499 : PaidTree.Plan ledger 16 :=
  (.fork r66 3 1 (.endCut face208) (.proved selector498 node498))

theorem node499 : Proves ledger selector499 :=
  PaidTree.accepted (P := test499) (by decide +kernel)

def selector500 : Fin 16 → Fin 121 := ![0,69,30,2,16,4,86,22,8,17,10,11,12,13,14,15]

def test500 : PaidTree.Plan ledger 16 :=
  (.endCut face198)

theorem node500 : Proves ledger selector500 :=
  PaidTree.accepted (P := test500) (by decide +kernel)

def selector501 : Fin 16 → Fin 121 := ![0,69,30,2,16,4,5,22,8,17,10,11,12,13,14,15]

theorem node501 : Proves ledger selector501 := by
  refine divide (g := {3,9,6}) (t := 86) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 86) node491 (by decide +kernel)
  · exact take_child (i := 9) (t := 86) node499 (by decide +kernel)
  · exact take_child (i := 6) (t := 86) node500 (by decide +kernel)

def selector502 : Fin 16 → Fin 121 := ![0,1,85,69,16,4,5,22,8,82,10,11,12,13,14,15]

def test502 : PaidTree.Plan ledger 16 :=
  (.endCut face203)

theorem node502 : Proves ledger selector502 :=
  PaidTree.accepted (P := test502) (by decide +kernel)

def selector503 : Fin 16 → Fin 121 := ![0,82,85,69,16,4,5,22,8,17,10,11,12,13,14,15]

def test503 : PaidTree.Plan ledger 16 :=
  (.endCut face204)

theorem node503 : Proves ledger selector503 :=
  PaidTree.accepted (P := test503) (by decide +kernel)

def selector504 : Fin 16 → Fin 121 := ![82,1,85,69,16,4,5,22,8,17,10,11,12,13,14,15]

def test504 : PaidTree.Plan ledger 16 :=
  (.endCut face205)

theorem node504 : Proves ledger selector504 :=
  PaidTree.accepted (P := test504) (by decide +kernel)

def selector505 : Fin 16 → Fin 121 := ![0,1,85,69,16,4,5,22,8,17,10,11,12,13,14,15]

theorem node505 : Proves ledger selector505 := by
  refine divide (g := {9,1,0}) (t := 82) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 82) node502 (by decide +kernel)
  · exact take_child (i := 1) (t := 82) node503 (by decide +kernel)
  · exact take_child (i := 0) (t := 82) node504 (by decide +kernel)

def selector506 : Fin 16 → Fin 121 := ![0,1,30,69,16,4,5,22,8,17,10,11,12,13,14,15]

def test506 : PaidTree.Plan ledger 16 :=
  (.fork r65 7 2 (.endCut face158) (.proved selector505 node505))

theorem node506 : Proves ledger selector506 :=
  PaidTree.accepted (P := test506) (by decide +kernel)

def selector507 : Fin 16 → Fin 121 := ![69,1,30,87,16,4,5,22,8,17,10,11,12,13,14,15]

def test507 : PaidTree.Plan ledger 16 :=
  (.endCut face211)

theorem node507 : Proves ledger selector507 :=
  PaidTree.accepted (P := test507) (by decide +kernel)

def selector508 : Fin 16 → Fin 121 := ![69,1,30,2,16,4,87,22,8,17,10,11,12,13,14,15]

def test508 : PaidTree.Plan ledger 16 :=
  (.endCut face212)

theorem node508 : Proves ledger selector508 :=
  PaidTree.accepted (P := test508) (by decide +kernel)

def selector509 : Fin 16 → Fin 121 := ![69,1,30,2,16,4,5,87,8,17,10,11,12,13,14,15]

def test509 : PaidTree.Plan ledger 16 :=
  (.endCut face145)

theorem node509 : Proves ledger selector509 :=
  PaidTree.accepted (P := test509) (by decide +kernel)

def selector510 : Fin 16 → Fin 121 := ![69,1,30,2,16,4,5,22,8,17,10,11,12,13,14,15]

theorem node510 : Proves ledger selector510 := by
  refine divide (g := {3,6,7}) (t := 87) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 87) node507 (by decide +kernel)
  · exact take_child (i := 6) (t := 87) node508 (by decide +kernel)
  · exact take_child (i := 7) (t := 87) node509 (by decide +kernel)

def selector511 : Fin 16 → Fin 121 := ![68,1,30,2,16,4,69,22,8,17,10,11,12,13,14,15]

def test511 : PaidTree.Plan ledger 16 :=
  (.fork r52 2 0 (.endCut face201) (.endCut face212))

theorem node511 : Proves ledger selector511 :=
  PaidTree.accepted (P := test511) (by decide +kernel)

def selector512 : Fin 16 → Fin 121 := ![0,68,30,2,16,4,69,22,8,17,10,11,12,13,14,15]

def test512 : PaidTree.Plan ledger 16 :=
  (.endCut face198)

theorem node512 : Proves ledger selector512 :=
  PaidTree.accepted (P := test512) (by decide +kernel)

def selector513 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,69,68,8,17,10,11,12,13,14,15]

def test513 : PaidTree.Plan ledger 16 :=
  (.fork r67 10 7 (.endCut face213) (.fork r2 10 9 (.endCut face88) (.endCut face183)))

theorem node513 : Proves ledger selector513 :=
  PaidTree.accepted (P := test513) (by decide +kernel)

def selector514 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,69,22,8,17,10,11,12,13,14,15]

theorem node514 : Proves ledger selector514 := by
  refine divide (g := {0,1,7}) (t := 68) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 68) node511 (by decide +kernel)
  · exact take_child (i := 1) (t := 68) node512 (by decide +kernel)
  · exact take_child (i := 7) (t := 68) node513 (by decide +kernel)

def selector515 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,5,22,8,17,10,11,12,13,14,15]

theorem node515 : Proves ledger selector515 := by
  refine divide (g := {1,3,0,6}) (t := 69) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 69) node501 (by decide +kernel)
  · exact take_child (i := 3) (t := 69) node506 (by decide +kernel)
  · exact take_child (i := 0) (t := 69) node510 (by decide +kernel)
  · exact take_child (i := 6) (t := 69) node514 (by decide +kernel)

def selector516 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,5,6,8,17,10,11,12,13,14,15]

theorem node516 : Proves ledger selector516 := by
  refine divide (g := {6,3,7}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 22) node470 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node490 (by decide +kernel)
  · exact take_child (i := 7) (t := 22) node515 (by decide +kernel)

def selector517 : Fin 16 → Fin 121 := ![0,1,30,2,16,4,5,6,8,9,10,11,12,13,14,15]

theorem node517 : Proves ledger selector517 := by
  refine divide (g := {3,6,9}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 17) node414 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node461 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node516 (by decide +kernel)

def selector518 : Fin 16 → Fin 121 := ![0,1,30,2,3,4,5,6,8,9,10,11,12,13,14,15]

def test518 : PaidTree.Plan ledger 16 :=
  (.fork r33 5 4 (.proved selector369 node369) (.proved selector517 node517))

theorem node518 : Proves ledger selector518 :=
  PaidTree.accepted (P := test518) (by decide +kernel)

def selector519 : Fin 16 → Fin 121 := ![0,1,34,2,3,16,66,6,7,8,9,11,12,13,14,15]

def test519 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node519 : Proves ledger selector519 :=
  PaidTree.accepted (P := test519) (by decide +kernel)

def selector520 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,66,6,7,8,34,11,12,13,14,15]

def test520 : PaidTree.Plan ledger 16 :=
  (.endCut face216)

theorem node520 : Proves ledger selector520 :=
  PaidTree.accepted (P := test520) (by decide +kernel)

def selector521 : Fin 16 → Fin 121 := ![34,1,102,2,3,16,66,6,7,8,9,11,12,13,14,15]

def test521 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node521 : Proves ledger selector521 :=
  PaidTree.accepted (P := test521) (by decide +kernel)

def selector522 : Fin 16 → Fin 121 := ![34,1,30,2,3,16,102,6,7,8,9,11,12,13,14,15]

def test522 : PaidTree.Plan ledger 16 :=
  (.endCut face254)

theorem node522 : Proves ledger selector522 :=
  PaidTree.accepted (P := test522) (by decide +kernel)

def selector523 : Fin 16 → Fin 121 := ![34,1,30,2,3,16,66,6,7,8,102,11,12,13,14,15]

def test523 : PaidTree.Plan ledger 16 :=
  (.endCut face216)

theorem node523 : Proves ledger selector523 :=
  PaidTree.accepted (P := test523) (by decide +kernel)

def selector524 : Fin 16 → Fin 121 := ![34,1,30,2,3,16,66,102,7,8,9,11,12,13,14,15]

def test524 : PaidTree.Plan ledger 16 :=
  (.endCut face217)

theorem node524 : Proves ledger selector524 :=
  PaidTree.accepted (P := test524) (by decide +kernel)

def selector525 : Fin 16 → Fin 121 := ![34,69,30,2,3,16,66,6,102,8,37,11,12,13,14,15]

def test525 : PaidTree.Plan ledger 16 :=
  (.endCut face219)

theorem node525 : Proves ledger selector525 :=
  PaidTree.accepted (P := test525) (by decide +kernel)

def selector526 : Fin 16 → Fin 121 := ![34,37,30,2,3,16,66,6,102,8,9,11,12,13,14,15]

def test526 : PaidTree.Plan ledger 16 :=
  (.endCut face220)

theorem node526 : Proves ledger selector526 :=
  PaidTree.accepted (P := test526) (by decide +kernel)

def selector527 : Fin 16 → Fin 121 := ![34,69,37,2,3,16,66,6,102,8,9,11,12,13,14,15]

def test527 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node527 : Proves ledger selector527 :=
  PaidTree.accepted (P := test527) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
