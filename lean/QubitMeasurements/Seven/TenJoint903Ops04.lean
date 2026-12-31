import QubitMeasurements.Seven.TenJoint903Ops03

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector521 : Fin 16 → Fin 99 := ![24,51,74,2,3,61,17,7,8,9,10,11,12,13,14,15]

def test521 : PaidTree.Plan ledger 16 :=
  (.endCut face200)

theorem node521 : Proves ledger selector521 :=
  PaidTree.accepted (P := test521) (by decide +kernel)

def selector522 : Fin 16 → Fin 99 := ![24,51,74,2,61,4,17,7,8,9,10,11,12,13,14,15]

def test522 : PaidTree.Plan ledger 16 :=
  (.endCut face168)

theorem node522 : Proves ledger selector522 :=
  PaidTree.accepted (P := test522) (by decide +kernel)

def selector523 : Fin 16 → Fin 99 := ![24,51,74,2,3,4,17,7,8,9,61,11,12,13,14,15]

def test523 : PaidTree.Plan ledger 16 :=
  (.endCut face341)

theorem node523 : Proves ledger selector523 :=
  PaidTree.accepted (P := test523) (by decide +kernel)

def selector524 : Fin 16 → Fin 99 := ![24,51,74,2,3,4,17,7,8,9,10,11,12,13,14,15]

theorem node524 : Proves ledger selector524 := by
  refine divide (g := {5,4,10}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 61) node521 (by decide +kernel)
  · exact take_child (i := 4) (t := 61) node522 (by decide +kernel)
  · exact take_child (i := 10) (t := 61) node523 (by decide +kernel)

def selector525 : Fin 16 → Fin 99 := ![24,51,20,2,3,74,17,7,8,9,10,11,12,13,14,15]

def test525 : PaidTree.Plan ledger 16 :=
  (.fork r2 2 8 (.endCut face200) (.endCut face201))

theorem node525 : Proves ledger selector525 :=
  PaidTree.accepted (P := test525) (by decide +kernel)

def selector526 : Fin 16 → Fin 99 := ![24,51,20,2,3,4,17,7,8,9,10,11,12,13,14,15]

theorem node526 : Proves ledger selector526 := by
  refine divide (g := {8,2,5}) (t := 74) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 74) node520 (by decide +kernel)
  · exact take_child (i := 2) (t := 74) node524 (by decide +kernel)
  · exact take_child (i := 5) (t := 74) node525 (by decide +kernel)

def selector527 : Fin 16 → Fin 99 := ![24,51,1,2,3,4,17,7,8,9,10,11,12,13,14,15]

theorem node527 : Proves ledger selector527 := by
  refine divide (g := {5,4,2}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 20) node508 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node519 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node526 (by decide +kernel)

def selector528 : Fin 16 → Fin 99 := ![0,51,1,2,3,4,17,7,8,9,10,11,12,13,14,15]

theorem node528 : Proves ledger selector528 := by
  refine divide (g := {4,5,0}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 24) node465 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node490 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node527 (by decide +kernel)

def selector529 : Fin 16 → Fin 99 := ![0,51,1,55,75,4,5,7,8,9,10,11,12,13,14,15]

def test529 : PaidTree.Plan ledger 16 :=
  (.endCut face28)

theorem node529 : Proves ledger selector529 :=
  PaidTree.accepted (P := test529) (by decide +kernel)

def selector530 : Fin 16 → Fin 99 := ![0,51,1,17,75,4,5,7,8,9,55,11,12,13,14,15]

def test530 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node530 : Proves ledger selector530 :=
  PaidTree.accepted (P := test530) (by decide +kernel)

def selector531 : Fin 16 → Fin 99 := ![0,51,1,17,75,4,5,7,55,9,10,11,12,13,14,15]

def test531 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node531 : Proves ledger selector531 :=
  PaidTree.accepted (P := test531) (by decide +kernel)

def selector532 : Fin 16 → Fin 99 := ![55,51,1,17,75,4,5,7,8,9,10,11,12,13,14,15]

def test532 : PaidTree.Plan ledger 16 :=
  (.endCut face119)

theorem node532 : Proves ledger selector532 :=
  PaidTree.accepted (P := test532) (by decide +kernel)

def selector533 : Fin 16 → Fin 99 := ![0,51,55,17,75,4,5,7,8,9,10,11,12,13,14,15]

def test533 : PaidTree.Plan ledger 16 :=
  (.endCut face179)

theorem node533 : Proves ledger selector533 :=
  PaidTree.accepted (P := test533) (by decide +kernel)

def selector534 : Fin 16 → Fin 99 := ![0,55,1,23,75,4,42,7,8,9,10,11,12,13,14,15]

def test534 : PaidTree.Plan ledger 16 :=
  (.endCut face28)

theorem node534 : Proves ledger selector534 :=
  PaidTree.accepted (P := test534) (by decide +kernel)

def selector535 : Fin 16 → Fin 99 := ![0,55,23,17,75,4,42,7,8,9,10,11,12,13,14,15]

def test535 : PaidTree.Plan ledger 16 :=
  (.endCut face179)

theorem node535 : Proves ledger selector535 :=
  PaidTree.accepted (P := test535) (by decide +kernel)

def selector536 : Fin 16 → Fin 99 := ![23,55,1,17,75,4,42,7,8,9,10,11,12,13,14,15]

def test536 : PaidTree.Plan ledger 16 :=
  (.endCut face322)

theorem node536 : Proves ledger selector536 :=
  PaidTree.accepted (P := test536) (by decide +kernel)

def selector537 : Fin 16 → Fin 99 := ![0,55,1,17,75,4,42,7,8,9,23,11,12,13,14,15]

def test537 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node537 : Proves ledger selector537 :=
  PaidTree.accepted (P := test537) (by decide +kernel)

def selector538 : Fin 16 → Fin 99 := ![0,55,1,17,75,4,42,7,23,9,10,11,12,13,14,15]

def test538 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node538 : Proves ledger selector538 :=
  PaidTree.accepted (P := test538) (by decide +kernel)

def selector539 : Fin 16 → Fin 99 := ![0,55,1,17,75,4,42,7,8,23,10,11,12,13,14,15]

def test539 : PaidTree.Plan ledger 16 :=
  (.endCut face219)

theorem node539 : Proves ledger selector539 :=
  PaidTree.accepted (P := test539) (by decide +kernel)

def selector540 : Fin 16 → Fin 99 := ![0,55,1,17,75,4,42,7,8,9,10,11,12,13,14,15]

theorem node540 : Proves ledger selector540 := by
  refine divide (g := {3,2,0,10,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 23) node534 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node535 (by decide +kernel)
  · exact take_child (i := 0) (t := 23) node536 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node537 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node538 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node539 (by decide +kernel)

def selector541 : Fin 16 → Fin 99 := ![62,55,1,17,75,4,32,7,8,9,10,11,12,13,14,66]

def test541 : PaidTree.Plan ledger 16 :=
  (.endCut face322)

theorem node541 : Proves ledger selector541 :=
  PaidTree.accepted (P := test541) (by decide +kernel)

def selector542 : Fin 16 → Fin 99 := ![0,55,1,17,75,4,32,7,62,9,10,11,12,13,14,66]

def test542 : PaidTree.Plan ledger 16 :=
  (.endCut face117)

theorem node542 : Proves ledger selector542 :=
  PaidTree.accepted (P := test542) (by decide +kernel)

def selector543 : Fin 16 → Fin 99 := ![0,55,1,62,75,4,32,7,8,9,10,11,12,13,14,66]

def test543 : PaidTree.Plan ledger 16 :=
  (.endCut face217)

theorem node543 : Proves ledger selector543 :=
  PaidTree.accepted (P := test543) (by decide +kernel)

def selector544 : Fin 16 → Fin 99 := ![0,55,62,17,75,4,32,7,8,9,10,11,12,13,14,66]

def test544 : PaidTree.Plan ledger 16 :=
  (.endCut face178)

theorem node544 : Proves ledger selector544 :=
  PaidTree.accepted (P := test544) (by decide +kernel)

def selector545 : Fin 16 → Fin 99 := ![0,55,1,17,75,4,32,7,8,9,10,11,12,13,14,66]

theorem node545 : Proves ledger selector545 := by
  refine divide (g := {0,8,3,2}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 62) node541 (by decide +kernel)
  · exact take_child (i := 8) (t := 62) node542 (by decide +kernel)
  · exact take_child (i := 3) (t := 62) node543 (by decide +kernel)
  · exact take_child (i := 2) (t := 62) node544 (by decide +kernel)

def selector546 : Fin 16 → Fin 99 := ![0,55,1,17,75,4,5,7,8,9,10,11,12,13,14,15]

def test546 : PaidTree.Plan ledger 16 :=
  (.fork r14 3 6 (.fork r12 3 15 (.endCut face28) (.fork r30 2 15 (.endCut face179) (.endCut face229))) (.fork r12 6 15 (.proved selector540 node540) (.fork r30 2 15 (.endCut face179) (.proved selector545 node545))))

theorem node546 : Proves ledger selector546 :=
  PaidTree.accepted (P := test546) (by decide +kernel)

def selector547 : Fin 16 → Fin 99 := ![33,51,1,32,75,4,5,7,8,55,10,11,12,13,14,42]

def test547 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node547 : Proves ledger selector547 :=
  PaidTree.accepted (P := test547) (by decide +kernel)

def selector548 : Fin 16 → Fin 99 := ![0,51,1,32,75,4,5,7,33,55,10,11,12,13,14,42]

def test548 : PaidTree.Plan ledger 16 :=
  (.endCut face173)

theorem node548 : Proves ledger selector548 :=
  PaidTree.accepted (P := test548) (by decide +kernel)

def selector549 : Fin 16 → Fin 99 := ![0,51,1,32,75,4,5,7,8,55,33,11,12,13,14,42]

def test549 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node549 : Proves ledger selector549 :=
  PaidTree.accepted (P := test549) (by decide +kernel)

def selector550 : Fin 16 → Fin 99 := ![0,51,1,33,75,4,5,7,8,55,10,11,12,13,14,42]

def test550 : PaidTree.Plan ledger 16 :=
  (.endCut face28)

theorem node550 : Proves ledger selector550 :=
  PaidTree.accepted (P := test550) (by decide +kernel)

def selector551 : Fin 16 → Fin 99 := ![0,51,33,32,75,4,5,7,8,55,10,11,12,13,14,42]

def test551 : PaidTree.Plan ledger 16 :=
  (.endCut face239)

theorem node551 : Proves ledger selector551 :=
  PaidTree.accepted (P := test551) (by decide +kernel)

def selector552 : Fin 16 → Fin 99 := ![0,51,1,32,75,4,5,7,8,55,10,11,12,13,14,42]

theorem node552 : Proves ledger selector552 := by
  refine divide (g := {0,8,10,3,2}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node547 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node548 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node549 (by decide +kernel)
  · exact take_child (i := 3) (t := 33) node550 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node551 (by decide +kernel)

def selector553 : Fin 16 → Fin 99 := ![0,51,1,17,75,4,32,7,54,55,10,11,12,13,14,15]

def test553 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node553 : Proves ledger selector553 :=
  PaidTree.accepted (P := test553) (by decide +kernel)

def selector554 : Fin 16 → Fin 99 := ![54,51,1,17,75,4,32,7,8,55,10,11,12,13,14,15]

def test554 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node554 : Proves ledger selector554 :=
  PaidTree.accepted (P := test554) (by decide +kernel)

def selector555 : Fin 16 → Fin 99 := ![0,51,1,54,75,4,32,7,8,55,10,11,12,13,14,15]

def test555 : PaidTree.Plan ledger 16 :=
  (.fork r12 6 15 (.endCut face28) (.fork r31 1 15 (.fork r30 2 15 (.endCut face179) (.endCut face229)) (.endCut face229)))

theorem node555 : Proves ledger selector555 :=
  PaidTree.accepted (P := test555) (by decide +kernel)

def selector556 : Fin 16 → Fin 99 := ![0,51,1,17,75,4,32,7,8,55,54,11,12,13,14,15]

def test556 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node556 : Proves ledger selector556 :=
  PaidTree.accepted (P := test556) (by decide +kernel)

def selector557 : Fin 16 → Fin 99 := ![0,51,54,17,75,4,32,7,8,55,10,11,12,13,14,15]

def test557 : PaidTree.Plan ledger 16 :=
  (.endCut face179)

theorem node557 : Proves ledger selector557 :=
  PaidTree.accepted (P := test557) (by decide +kernel)

def selector558 : Fin 16 → Fin 99 := ![0,54,1,17,75,4,32,7,8,55,10,11,12,13,14,15]

def test558 : PaidTree.Plan ledger 16 :=
  (.fork r12 6 15 (.endCut face219) (.fork r30 2 15 (.endCut face179) (.fork r32 0 15 (.endCut face233) (.endCut face232))))

theorem node558 : Proves ledger selector558 :=
  PaidTree.accepted (P := test558) (by decide +kernel)

def selector559 : Fin 16 → Fin 99 := ![0,51,1,17,75,4,32,7,8,55,10,11,12,13,14,15]

theorem node559 : Proves ledger selector559 := by
  refine divide (g := {8,0,3,10,2,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 54) node553 (by decide +kernel)
  · exact take_child (i := 0) (t := 54) node554 (by decide +kernel)
  · exact take_child (i := 3) (t := 54) node555 (by decide +kernel)
  · exact take_child (i := 10) (t := 54) node556 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node557 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node558 (by decide +kernel)

def selector560 : Fin 16 → Fin 99 := ![0,51,1,17,75,4,5,7,8,55,10,11,12,13,14,15]

def test560 : PaidTree.Plan ledger 16 :=
  (.fork r14 3 6 (.fork r12 3 15 (.endCut face28) (.proved selector552 node552)) (.proved selector559 node559))

theorem node560 : Proves ledger selector560 :=
  PaidTree.accepted (P := test560) (by decide +kernel)

def selector561 : Fin 16 → Fin 99 := ![0,51,1,17,75,4,5,7,8,9,10,11,12,13,14,15]

theorem node561 : Proves ledger selector561 := by
  refine divide (g := {3,10,8,0,2,1,9}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 55) node529 (by decide +kernel)
  · exact take_child (i := 10) (t := 55) node530 (by decide +kernel)
  · exact take_child (i := 8) (t := 55) node531 (by decide +kernel)
  · exact take_child (i := 0) (t := 55) node532 (by decide +kernel)
  · exact take_child (i := 2) (t := 55) node533 (by decide +kernel)
  · exact take_child (i := 1) (t := 55) node546 (by decide +kernel)
  · exact take_child (i := 9) (t := 55) node560 (by decide +kernel)

def selector562 : Fin 16 → Fin 99 := ![62,51,1,17,61,4,5,7,8,75,10,11,12,13,14,15]

def test562 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node562 : Proves ledger selector562 :=
  PaidTree.accepted (P := test562) (by decide +kernel)

def selector563 : Fin 16 → Fin 99 := ![0,51,62,17,61,4,5,7,8,75,10,11,12,13,14,15]

def test563 : PaidTree.Plan ledger 16 :=
  (.fork r34 6 9 (.endCut face168) (.fork r33 2 15 (.endCut face179) (.endCut face236)))

theorem node563 : Proves ledger selector563 :=
  PaidTree.accepted (P := test563) (by decide +kernel)

def selector564 : Fin 16 → Fin 99 := ![33,51,1,62,64,4,5,7,8,75,10,11,12,13,14,65]

def test564 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node564 : Proves ledger selector564 :=
  PaidTree.accepted (P := test564) (by decide +kernel)

def selector565 : Fin 16 → Fin 99 := ![0,51,1,62,64,4,5,7,33,75,10,11,12,13,14,65]

def test565 : PaidTree.Plan ledger 16 :=
  (.endCut face173)

theorem node565 : Proves ledger selector565 :=
  PaidTree.accepted (P := test565) (by decide +kernel)

def selector566 : Fin 16 → Fin 99 := ![0,51,33,62,64,4,5,7,8,75,10,11,12,13,14,65]

def test566 : PaidTree.Plan ledger 16 :=
  (.endCut face239)

theorem node566 : Proves ledger selector566 :=
  PaidTree.accepted (P := test566) (by decide +kernel)

def selector567 : Fin 16 → Fin 99 := ![0,51,1,62,33,4,5,7,8,75,10,11,12,13,14,65]

def test567 : PaidTree.Plan ledger 16 :=
  (.endCut face28)

theorem node567 : Proves ledger selector567 :=
  PaidTree.accepted (P := test567) (by decide +kernel)

def selector568 : Fin 16 → Fin 99 := ![0,51,1,62,64,4,5,7,8,75,10,11,12,13,14,65]

theorem node568 : Proves ledger selector568 := by
  refine divide (g := {0,8,2,4}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node564 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node565 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node566 (by decide +kernel)
  · exact take_child (i := 4) (t := 33) node567 (by decide +kernel)

def selector569 : Fin 16 → Fin 99 := ![68,51,1,62,61,4,64,7,8,75,10,11,12,13,14,15]

def test569 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node569 : Proves ledger selector569 :=
  PaidTree.accepted (P := test569) (by decide +kernel)

def selector570 : Fin 16 → Fin 99 := ![0,51,68,62,61,4,64,7,8,75,10,11,12,13,14,15]

def test570 : PaidTree.Plan ledger 16 :=
  (.endCut face240)

theorem node570 : Proves ledger selector570 :=
  PaidTree.accepted (P := test570) (by decide +kernel)

def selector571 : Fin 16 → Fin 99 := ![0,51,1,62,61,4,64,7,68,75,10,11,12,13,14,15]

def test571 : PaidTree.Plan ledger 16 :=
  (.endCut face241)

theorem node571 : Proves ledger selector571 :=
  PaidTree.accepted (P := test571) (by decide +kernel)

def selector572 : Fin 16 → Fin 99 := ![0,51,1,62,61,4,69,7,54,75,10,11,12,13,14,15]

def test572 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node572 : Proves ledger selector572 :=
  PaidTree.accepted (P := test572) (by decide +kernel)

def selector573 : Fin 16 → Fin 99 := ![0,51,1,62,54,4,69,7,8,75,10,11,12,13,14,15]

def test573 : PaidTree.Plan ledger 16 :=
  (.endCut face28)

theorem node573 : Proves ledger selector573 :=
  PaidTree.accepted (P := test573) (by decide +kernel)

def selector574 : Fin 16 → Fin 99 := ![54,51,1,62,61,4,69,7,8,75,10,11,12,13,14,15]

def test574 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node574 : Proves ledger selector574 :=
  PaidTree.accepted (P := test574) (by decide +kernel)

def selector575 : Fin 16 → Fin 99 := ![0,51,54,62,61,4,69,7,8,75,10,11,12,13,14,15]

def test575 : PaidTree.Plan ledger 16 :=
  (.endCut face168)

theorem node575 : Proves ledger selector575 :=
  PaidTree.accepted (P := test575) (by decide +kernel)

def selector576 : Fin 16 → Fin 99 := ![0,54,1,62,61,4,69,7,8,75,10,11,12,13,14,15]

def test576 : PaidTree.Plan ledger 16 :=
  (.endCut face242)

theorem node576 : Proves ledger selector576 :=
  PaidTree.accepted (P := test576) (by decide +kernel)

def selector577 : Fin 16 → Fin 99 := ![0,51,1,62,61,4,69,7,8,75,10,11,12,13,14,15]

theorem node577 : Proves ledger selector577 := by
  refine divide (g := {8,4,0,2,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 54) node572 (by decide +kernel)
  · exact take_child (i := 4) (t := 54) node573 (by decide +kernel)
  · exact take_child (i := 0) (t := 54) node574 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node575 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node576 (by decide +kernel)

def selector578 : Fin 16 → Fin 99 := ![0,51,1,62,61,4,68,7,8,75,10,11,12,13,14,15]

def test578 : PaidTree.Plan ledger 16 :=
  (.fork r36 1 6 (.endCut face242) (.proved selector577 node577))

theorem node578 : Proves ledger selector578 :=
  PaidTree.accepted (P := test578) (by decide +kernel)

def selector579 : Fin 16 → Fin 99 := ![33,51,1,62,68,4,64,7,8,75,10,11,12,13,14,65]

def test579 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node579 : Proves ledger selector579 :=
  PaidTree.accepted (P := test579) (by decide +kernel)

def selector580 : Fin 16 → Fin 99 := ![0,51,1,62,68,4,64,7,33,75,10,11,12,13,14,65]

def test580 : PaidTree.Plan ledger 16 :=
  (.endCut face173)

theorem node580 : Proves ledger selector580 :=
  PaidTree.accepted (P := test580) (by decide +kernel)

def selector581 : Fin 16 → Fin 99 := ![0,51,33,62,68,4,64,7,8,75,10,11,12,13,14,65]

def test581 : PaidTree.Plan ledger 16 :=
  (.endCut face239)

theorem node581 : Proves ledger selector581 :=
  PaidTree.accepted (P := test581) (by decide +kernel)

def selector582 : Fin 16 → Fin 99 := ![0,51,1,62,68,4,33,7,8,75,10,11,12,13,14,65]

def test582 : PaidTree.Plan ledger 16 :=
  (.endCut face244)

theorem node582 : Proves ledger selector582 :=
  PaidTree.accepted (P := test582) (by decide +kernel)

def selector583 : Fin 16 → Fin 99 := ![0,51,1,62,68,4,64,7,8,75,10,11,12,13,14,65]

theorem node583 : Proves ledger selector583 := by
  refine divide (g := {0,8,2,6}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node579 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node580 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node581 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node582 (by decide +kernel)

def selector584 : Fin 16 → Fin 99 := ![0,51,1,62,68,4,64,7,8,75,10,11,12,13,14,15]

def test584 : PaidTree.Plan ledger 16 :=
  (.fork r35 6 15 (.fork r37 4 15 (.endCut face28) (.endCut face244)) (.proved selector583 node583))

theorem node584 : Proves ledger selector584 :=
  PaidTree.accepted (P := test584) (by decide +kernel)

def selector585 : Fin 16 → Fin 99 := ![0,51,1,62,61,4,64,7,8,75,10,11,12,13,14,15]

theorem node585 : Proves ledger selector585 := by
  refine divide (g := {0,2,8,6,4}) (t := 68) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 68) node569 (by decide +kernel)
  · exact take_child (i := 2) (t := 68) node570 (by decide +kernel)
  · exact take_child (i := 8) (t := 68) node571 (by decide +kernel)
  · exact take_child (i := 6) (t := 68) node578 (by decide +kernel)
  · exact take_child (i := 4) (t := 68) node584 (by decide +kernel)

def selector586 : Fin 16 → Fin 99 := ![0,51,1,62,61,4,5,7,8,75,10,11,12,13,14,15]

def test586 : PaidTree.Plan ledger 16 :=
  (.fork r38 4 6 (.fork r35 4 15 (.endCut face28) (.proved selector568 node568)) (.proved selector585 node585))

theorem node586 : Proves ledger selector586 :=
  PaidTree.accepted (P := test586) (by decide +kernel)

def selector587 : Fin 16 → Fin 99 := ![0,51,1,17,61,4,5,7,62,75,10,11,12,13,14,15]

def test587 : PaidTree.Plan ledger 16 :=
  (.fork r39 8 1 (.endCut face175) (.fork r33 8 15 (.endCut face175) (.endCut face117)))

theorem node587 : Proves ledger selector587 :=
  PaidTree.accepted (P := test587) (by decide +kernel)

def selector588 : Fin 16 → Fin 99 := ![0,51,1,17,61,4,5,7,8,75,10,11,12,13,14,15]

theorem node588 : Proves ledger selector588 := by
  refine divide (g := {0,2,3,8}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 62) node562 (by decide +kernel)
  · exact take_child (i := 2) (t := 62) node563 (by decide +kernel)
  · exact take_child (i := 3) (t := 62) node586 (by decide +kernel)
  · exact take_child (i := 8) (t := 62) node587 (by decide +kernel)

def selector589 : Fin 16 → Fin 99 := ![0,51,1,17,61,4,5,7,8,9,10,11,12,13,14,15]

def test589 : PaidTree.Plan ledger 16 :=
  (.fork r40 4 9 (.proved selector561 node561) (.proved selector588 node588))

theorem node589 : Proves ledger selector589 :=
  PaidTree.accepted (P := test589) (by decide +kernel)

def selector590 : Fin 16 → Fin 99 := ![0,51,1,55,3,75,5,7,8,9,10,11,12,13,14,15]

def test590 : PaidTree.Plan ledger 16 :=
  (.endCut face133)

theorem node590 : Proves ledger selector590 :=
  PaidTree.accepted (P := test590) (by decide +kernel)

def selector591 : Fin 16 → Fin 99 := ![55,51,1,17,3,75,5,7,8,9,10,11,12,13,14,15]

def test591 : PaidTree.Plan ledger 16 :=
  (.endCut face125)

theorem node591 : Proves ledger selector591 :=
  PaidTree.accepted (P := test591) (by decide +kernel)

def selector592 : Fin 16 → Fin 99 := ![0,51,1,17,3,75,5,7,8,9,55,11,12,13,14,15]

def test592 : PaidTree.Plan ledger 16 :=
  (.endCut face249)

theorem node592 : Proves ledger selector592 :=
  PaidTree.accepted (P := test592) (by decide +kernel)

def selector593 : Fin 16 → Fin 99 := ![0,51,55,17,3,75,5,7,8,9,10,11,12,13,14,15]

def test593 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node593 : Proves ledger selector593 :=
  PaidTree.accepted (P := test593) (by decide +kernel)

def selector594 : Fin 16 → Fin 99 := ![0,51,1,17,3,75,5,7,55,9,10,11,12,13,14,15]

def test594 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node594 : Proves ledger selector594 :=
  PaidTree.accepted (P := test594) (by decide +kernel)

def selector595 : Fin 16 → Fin 99 := ![33,51,1,32,40,77,5,7,8,55,10,11,12,13,14,42]

def test595 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node595 : Proves ledger selector595 :=
  PaidTree.accepted (P := test595) (by decide +kernel)

def selector596 : Fin 16 → Fin 99 := ![0,51,1,32,40,77,5,7,8,55,33,11,12,13,14,42]

def test596 : PaidTree.Plan ledger 16 :=
  (.endCut face249)

theorem node596 : Proves ledger selector596 :=
  PaidTree.accepted (P := test596) (by decide +kernel)

def selector597 : Fin 16 → Fin 99 := ![0,51,1,32,40,77,5,7,33,55,10,11,12,13,14,42]

def test597 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node597 : Proves ledger selector597 :=
  PaidTree.accepted (P := test597) (by decide +kernel)

def selector598 : Fin 16 → Fin 99 := ![0,51,33,32,40,77,5,7,8,55,10,11,12,13,14,42]

def test598 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node598 : Proves ledger selector598 :=
  PaidTree.accepted (P := test598) (by decide +kernel)

def selector599 : Fin 16 → Fin 99 := ![0,51,1,33,40,77,5,7,8,55,10,11,12,13,14,42]

def test599 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node599 : Proves ledger selector599 :=
  PaidTree.accepted (P := test599) (by decide +kernel)

def selector600 : Fin 16 → Fin 99 := ![0,51,1,32,40,77,5,7,8,55,10,11,12,13,14,42]

theorem node600 : Proves ledger selector600 := by
  refine divide (g := {0,10,8,2,3}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node595 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node596 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node597 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node598 (by decide +kernel)
  · exact take_child (i := 3) (t := 33) node599 (by decide +kernel)

def selector601 : Fin 16 → Fin 99 := ![54,51,1,17,3,77,32,7,8,55,10,11,12,13,14,15]

def test601 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node601 : Proves ledger selector601 :=
  PaidTree.accepted (P := test601) (by decide +kernel)

def selector602 : Fin 16 → Fin 99 := ![33,51,1,54,3,77,32,7,8,55,10,11,12,43,14,42]

def test602 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node602 : Proves ledger selector602 :=
  PaidTree.accepted (P := test602) (by decide +kernel)

def selector603 : Fin 16 → Fin 99 := ![0,51,1,54,3,77,32,7,8,55,33,11,12,43,14,42]

def test603 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node603 : Proves ledger selector603 :=
  PaidTree.accepted (P := test603) (by decide +kernel)

def selector604 : Fin 16 → Fin 99 := ![0,51,33,54,3,77,32,7,8,55,10,11,12,43,14,42]

def test604 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node604 : Proves ledger selector604 :=
  PaidTree.accepted (P := test604) (by decide +kernel)

def selector605 : Fin 16 → Fin 99 := ![0,51,1,54,3,77,32,7,33,55,10,11,12,43,14,42]

def test605 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node605 : Proves ledger selector605 :=
  PaidTree.accepted (P := test605) (by decide +kernel)

def selector606 : Fin 16 → Fin 99 := ![0,51,1,54,3,77,33,7,8,55,10,11,12,43,14,42]

def test606 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node606 : Proves ledger selector606 :=
  PaidTree.accepted (P := test606) (by decide +kernel)

def selector607 : Fin 16 → Fin 99 := ![0,51,1,54,3,77,32,7,8,55,10,11,12,43,14,42]

theorem node607 : Proves ledger selector607 := by
  refine divide (g := {0,10,2,8,6}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node602 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node603 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node604 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node605 (by decide +kernel)
  · exact take_child (i := 6) (t := 33) node606 (by decide +kernel)

def selector608 : Fin 16 → Fin 99 := ![0,51,1,54,3,77,32,7,8,55,10,11,12,13,14,15]

def test608 : PaidTree.Plan ledger 16 :=
  (.fork r12 6 15 (.endCut face56) (.fork r17 2 13 (.endCut face285) (.proved selector607 node607)))

theorem node608 : Proves ledger selector608 :=
  PaidTree.accepted (P := test608) (by decide +kernel)

def selector609 : Fin 16 → Fin 99 := ![0,51,1,17,3,77,32,7,8,55,54,11,12,13,14,15]

def test609 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node609 : Proves ledger selector609 :=
  PaidTree.accepted (P := test609) (by decide +kernel)

def selector610 : Fin 16 → Fin 99 := ![0,51,54,17,3,77,32,7,8,55,10,11,12,13,14,15]

def test610 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node610 : Proves ledger selector610 :=
  PaidTree.accepted (P := test610) (by decide +kernel)

def selector611 : Fin 16 → Fin 99 := ![0,51,1,17,3,77,32,7,54,55,10,11,12,13,14,15]

def test611 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node611 : Proves ledger selector611 :=
  PaidTree.accepted (P := test611) (by decide +kernel)

def selector612 : Fin 16 → Fin 99 := ![22,54,1,17,3,77,42,7,8,55,10,11,12,13,14,15]

def test612 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node612 : Proves ledger selector612 :=
  PaidTree.accepted (P := test612) (by decide +kernel)

def selector613 : Fin 16 → Fin 99 := ![0,54,22,17,3,77,42,7,8,55,10,11,12,13,14,15]

def test613 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node613 : Proves ledger selector613 :=
  PaidTree.accepted (P := test613) (by decide +kernel)

def selector614 : Fin 16 → Fin 99 := ![0,54,1,22,3,77,42,7,8,55,10,11,12,13,14,15]

def test614 : PaidTree.Plan ledger 16 :=
  (.endCut face276)

theorem node614 : Proves ledger selector614 :=
  PaidTree.accepted (P := test614) (by decide +kernel)

def selector615 : Fin 16 → Fin 99 := ![0,54,1,17,3,77,42,7,8,55,22,11,12,13,14,15]

def test615 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node615 : Proves ledger selector615 :=
  PaidTree.accepted (P := test615) (by decide +kernel)

def selector616 : Fin 16 → Fin 99 := ![0,54,1,17,3,77,42,7,22,55,10,11,12,13,14,15]

def test616 : PaidTree.Plan ledger 16 :=
  (.endCut face312)

theorem node616 : Proves ledger selector616 :=
  PaidTree.accepted (P := test616) (by decide +kernel)

def selector617 : Fin 16 → Fin 99 := ![0,54,1,17,3,77,42,7,8,55,10,11,12,13,14,15]

theorem node617 : Proves ledger selector617 := by
  refine divide (g := {0,2,3,10,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node612 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node613 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node614 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node615 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node616 (by decide +kernel)

def selector618 : Fin 16 → Fin 99 := ![22,54,1,17,3,77,32,7,8,55,10,11,12,13,14,66]

def test618 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node618 : Proves ledger selector618 :=
  PaidTree.accepted (P := test618) (by decide +kernel)

def selector619 : Fin 16 → Fin 99 := ![0,54,1,17,3,77,32,7,8,55,22,11,12,13,14,66]

def test619 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node619 : Proves ledger selector619 :=
  PaidTree.accepted (P := test619) (by decide +kernel)

def selector620 : Fin 16 → Fin 99 := ![0,54,22,17,3,77,32,7,8,55,10,11,12,13,14,66]

def test620 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node620 : Proves ledger selector620 :=
  PaidTree.accepted (P := test620) (by decide +kernel)

def selector621 : Fin 16 → Fin 99 := ![0,54,1,17,3,77,32,7,22,55,10,11,12,13,14,66]

def test621 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node621 : Proves ledger selector621 :=
  PaidTree.accepted (P := test621) (by decide +kernel)

def selector622 : Fin 16 → Fin 99 := ![0,54,1,22,3,77,32,7,8,55,10,11,12,13,14,66]

def test622 : PaidTree.Plan ledger 16 :=
  (.fork r11 6 4 (.endCut face276) (.endCut face52))

theorem node622 : Proves ledger selector622 :=
  PaidTree.accepted (P := test622) (by decide +kernel)

def selector623 : Fin 16 → Fin 99 := ![0,54,1,17,3,77,32,7,8,55,10,11,12,13,14,66]

theorem node623 : Proves ledger selector623 := by
  refine divide (g := {0,10,2,8,3}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node618 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node619 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node620 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node621 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node622 (by decide +kernel)

def selector624 : Fin 16 → Fin 99 := ![0,54,1,17,3,77,32,7,8,55,10,11,12,13,14,15]

def test624 : PaidTree.Plan ledger 16 :=
  (.fork r12 6 15 (.proved selector617 node617) (.fork r30 2 15 (.endCut face285) (.proved selector623 node623)))

theorem node624 : Proves ledger selector624 :=
  PaidTree.accepted (P := test624) (by decide +kernel)

def selector625 : Fin 16 → Fin 99 := ![0,51,1,17,3,77,32,7,8,55,10,11,12,13,14,15]

theorem node625 : Proves ledger selector625 := by
  refine divide (g := {0,3,10,2,8,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 54) node601 (by decide +kernel)
  · exact take_child (i := 3) (t := 54) node608 (by decide +kernel)
  · exact take_child (i := 10) (t := 54) node609 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node610 (by decide +kernel)
  · exact take_child (i := 8) (t := 54) node611 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node624 (by decide +kernel)

def selector626 : Fin 16 → Fin 99 := ![54,51,1,17,3,75,77,7,8,55,10,11,12,13,14,15]

def test626 : PaidTree.Plan ledger 16 :=
  (.endCut face186)

theorem node626 : Proves ledger selector626 :=
  PaidTree.accepted (P := test626) (by decide +kernel)

def selector627 : Fin 16 → Fin 99 := ![0,51,1,54,3,75,77,7,8,55,10,11,12,13,14,15]

def test627 : PaidTree.Plan ledger 16 :=
  (.endCut face133)

theorem node627 : Proves ledger selector627 :=
  PaidTree.accepted (P := test627) (by decide +kernel)

def selector628 : Fin 16 → Fin 99 := ![0,51,54,17,3,75,77,7,8,55,10,11,12,13,14,15]

def test628 : PaidTree.Plan ledger 16 :=
  (.endCut face151)

theorem node628 : Proves ledger selector628 :=
  PaidTree.accepted (P := test628) (by decide +kernel)

def selector629 : Fin 16 → Fin 99 := ![0,51,1,17,3,75,77,7,8,55,54,11,12,13,14,15]

def test629 : PaidTree.Plan ledger 16 :=
  (.endCut face249)

theorem node629 : Proves ledger selector629 :=
  PaidTree.accepted (P := test629) (by decide +kernel)

def selector630 : Fin 16 → Fin 99 := ![0,51,1,17,3,75,77,7,54,55,10,11,12,13,14,15]

def test630 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node630 : Proves ledger selector630 :=
  PaidTree.accepted (P := test630) (by decide +kernel)

def selector631 : Fin 16 → Fin 99 := ![22,54,1,17,3,75,77,7,8,55,10,11,12,13,14,15]

def test631 : PaidTree.Plan ledger 16 :=
  (.endCut face111)

theorem node631 : Proves ledger selector631 :=
  PaidTree.accepted (P := test631) (by decide +kernel)

def selector632 : Fin 16 → Fin 99 := ![0,54,22,17,3,75,77,7,8,55,10,11,12,13,14,15]

def test632 : PaidTree.Plan ledger 16 :=
  (.endCut face311)

theorem node632 : Proves ledger selector632 :=
  PaidTree.accepted (P := test632) (by decide +kernel)

def selector633 : Fin 16 → Fin 99 := ![0,54,1,22,3,75,77,7,8,55,10,11,12,13,14,15]

def test633 : PaidTree.Plan ledger 16 :=
  (.endCut face276)

theorem node633 : Proves ledger selector633 :=
  PaidTree.accepted (P := test633) (by decide +kernel)

def selector634 : Fin 16 → Fin 99 := ![0,54,1,17,3,75,77,7,8,55,22,11,12,13,14,15]

def test634 : PaidTree.Plan ledger 16 :=
  (.endCut face275)

theorem node634 : Proves ledger selector634 :=
  PaidTree.accepted (P := test634) (by decide +kernel)

def selector635 : Fin 16 → Fin 99 := ![0,54,1,17,3,75,77,7,22,55,10,11,12,13,14,15]

def test635 : PaidTree.Plan ledger 16 :=
  (.endCut face312)

theorem node635 : Proves ledger selector635 :=
  PaidTree.accepted (P := test635) (by decide +kernel)

def selector636 : Fin 16 → Fin 99 := ![0,54,1,17,3,75,77,7,8,55,10,11,12,13,14,15]

theorem node636 : Proves ledger selector636 := by
  refine divide (g := {0,2,3,10,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node631 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node632 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node633 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node634 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node635 (by decide +kernel)

def selector637 : Fin 16 → Fin 99 := ![0,51,1,17,3,75,77,7,8,55,10,11,12,13,14,15]

theorem node637 : Proves ledger selector637 := by
  refine divide (g := {0,3,2,10,8,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 54) node626 (by decide +kernel)
  · exact take_child (i := 3) (t := 54) node627 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node628 (by decide +kernel)
  · exact take_child (i := 10) (t := 54) node629 (by decide +kernel)
  · exact take_child (i := 8) (t := 54) node630 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node636 (by decide +kernel)

def selector638 : Fin 16 → Fin 99 := ![0,51,1,17,3,75,5,7,8,55,10,11,12,13,14,15]

def test638 : PaidTree.Plan ledger 16 :=
  (.fork r42 5 6 (.fork r14 3 6 (.fork r12 3 15 (.endCut face56) (.fork r41 4 3 (.proved selector600 node600) (.endCut face56))) (.proved selector625 node625)) (.proved selector637 node637))

theorem node638 : Proves ledger selector638 :=
  PaidTree.accepted (P := test638) (by decide +kernel)

def selector639 : Fin 16 → Fin 99 := ![22,55,1,17,3,75,32,7,8,9,10,11,12,13,14,15]

def test639 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node639 : Proves ledger selector639 :=
  PaidTree.accepted (P := test639) (by decide +kernel)

def selector640 : Fin 16 → Fin 99 := ![0,55,22,17,3,75,32,7,8,9,10,11,12,13,14,15]

def test640 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node640 : Proves ledger selector640 :=
  PaidTree.accepted (P := test640) (by decide +kernel)

def selector641 : Fin 16 → Fin 99 := ![0,55,1,17,3,75,32,7,8,9,22,11,12,13,14,15]

def test641 : PaidTree.Plan ledger 16 :=
  (.endCut face275)

theorem node641 : Proves ledger selector641 :=
  PaidTree.accepted (P := test641) (by decide +kernel)

def selector642 : Fin 16 → Fin 99 := ![0,55,1,22,3,75,32,7,8,9,10,11,12,13,14,15]

def test642 : PaidTree.Plan ledger 16 :=
  (.fork r43 15 3 (.fork r11 6 4 (.endCut face276) (.endCut face52)) (.fork r12 6 15 (.endCut face276) (.fork r11 6 4 (.endCut face276) (.endCut face52))))

theorem node642 : Proves ledger selector642 :=
  PaidTree.accepted (P := test642) (by decide +kernel)

def selector643 : Fin 16 → Fin 99 := ![0,55,1,17,3,75,32,7,22,9,10,11,12,13,14,15]

def test643 : PaidTree.Plan ledger 16 :=
  (.fork r5 8 15 (.endCut face83) (.endCut face277))

theorem node643 : Proves ledger selector643 :=
  PaidTree.accepted (P := test643) (by decide +kernel)

def selector644 : Fin 16 → Fin 99 := ![0,55,1,17,3,75,32,7,8,9,10,11,12,13,14,15]

theorem node644 : Proves ledger selector644 := by
  refine divide (g := {0,2,10,3,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node639 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node640 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node641 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node642 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node643 (by decide +kernel)

def selector645 : Fin 16 → Fin 99 := ![0,55,1,17,3,75,5,7,8,9,10,11,12,13,14,15]

def test645 : PaidTree.Plan ledger 16 :=
  (.fork r14 3 6 (.fork r12 3 15 (.endCut face133) (.fork r11 3 4 (.endCut face133) (.endCut face52))) (.proved selector644 node644))

theorem node645 : Proves ledger selector645 :=
  PaidTree.accepted (P := test645) (by decide +kernel)

def selector646 : Fin 16 → Fin 99 := ![0,51,1,17,3,75,5,7,8,9,10,11,12,13,14,15]

theorem node646 : Proves ledger selector646 := by
  refine divide (g := {3,0,10,2,8,9,1}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 55) node590 (by decide +kernel)
  · exact take_child (i := 0) (t := 55) node591 (by decide +kernel)
  · exact take_child (i := 10) (t := 55) node592 (by decide +kernel)
  · exact take_child (i := 2) (t := 55) node593 (by decide +kernel)
  · exact take_child (i := 8) (t := 55) node594 (by decide +kernel)
  · exact take_child (i := 9) (t := 55) node638 (by decide +kernel)
  · exact take_child (i := 1) (t := 55) node645 (by decide +kernel)

def selector647 : Fin 16 → Fin 99 := ![22,51,1,32,3,61,5,7,8,77,10,11,12,13,14,15]

def test647 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node647 : Proves ledger selector647 :=
  PaidTree.accepted (P := test647) (by decide +kernel)

def selector648 : Fin 16 → Fin 99 := ![67,51,1,32,40,22,5,7,8,77,10,11,12,13,14,42]

def test648 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node648 : Proves ledger selector648 :=
  PaidTree.accepted (P := test648) (by decide +kernel)

def selector649 : Fin 16 → Fin 99 := ![0,51,1,32,40,22,5,7,8,77,67,11,12,13,14,42]

def test649 : PaidTree.Plan ledger 16 :=
  (.endCut face281)

theorem node649 : Proves ledger selector649 :=
  PaidTree.accepted (P := test649) (by decide +kernel)

def selector650 : Fin 16 → Fin 99 := ![0,51,67,32,40,22,5,7,8,77,10,11,12,13,14,42]

def test650 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node650 : Proves ledger selector650 :=
  PaidTree.accepted (P := test650) (by decide +kernel)

def selector651 : Fin 16 → Fin 99 := ![0,51,1,32,40,22,5,7,67,77,10,11,12,13,14,42]

def test651 : PaidTree.Plan ledger 16 :=
  (.endCut face283)

theorem node651 : Proves ledger selector651 :=
  PaidTree.accepted (P := test651) (by decide +kernel)

def selector652 : Fin 16 → Fin 99 := ![0,51,1,32,67,22,5,7,8,77,10,11,12,13,14,42]

def test652 : PaidTree.Plan ledger 16 :=
  (.endCut face284)

theorem node652 : Proves ledger selector652 :=
  PaidTree.accepted (P := test652) (by decide +kernel)

def selector653 : Fin 16 → Fin 99 := ![0,51,1,67,40,22,5,7,8,77,10,11,12,13,14,42]

def test653 : PaidTree.Plan ledger 16 :=
  (.endCut face280)

theorem node653 : Proves ledger selector653 :=
  PaidTree.accepted (P := test653) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
