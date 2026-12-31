import QubitMeasurements.Seven.TenJoint2926Ops03

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector528 : Fin 16 → Fin 121 := ![34,69,30,2,3,16,66,6,102,8,9,11,12,13,14,15]

theorem node528 : Proves ledger selector528 := by
  refine divide (g := {10,1,2}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 37) node525 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node526 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node527 (by decide +kernel)

def selector529 : Fin 16 → Fin 121 := ![34,1,30,2,3,16,66,6,102,8,9,11,12,13,14,15]

def test529 : PaidTree.Plan ledger 16 :=
  (.fork r41 6 1 (.endCut face218) (.proved selector528 node528))

theorem node529 : Proves ledger selector529 :=
  PaidTree.accepted (P := test529) (by decide +kernel)

def selector530 : Fin 16 → Fin 121 := ![34,1,30,2,3,16,66,6,7,8,9,11,12,13,14,15]

theorem node530 : Proves ledger selector530 := by
  refine divide (g := {2,6,10,7,8}) (t := 102) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 102) node521 (by decide +kernel)
  · exact take_child (i := 6) (t := 102) node522 (by decide +kernel)
  · exact take_child (i := 10) (t := 102) node523 (by decide +kernel)
  · exact take_child (i := 7) (t := 102) node524 (by decide +kernel)
  · exact take_child (i := 8) (t := 102) node529 (by decide +kernel)

def selector531 : Fin 16 → Fin 121 := ![0,69,102,2,3,34,66,6,7,8,9,11,12,13,14,15]

def test531 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node531 : Proves ledger selector531 :=
  PaidTree.accepted (P := test531) (by decide +kernel)

def selector532 : Fin 16 → Fin 121 := ![0,69,30,2,3,34,102,6,7,8,9,11,12,13,14,15]

def test532 : PaidTree.Plan ledger 16 :=
  (.endCut face221)

theorem node532 : Proves ledger selector532 :=
  PaidTree.accepted (P := test532) (by decide +kernel)

def selector533 : Fin 16 → Fin 121 := ![0,69,30,2,3,34,66,6,7,8,102,11,12,13,14,15]

def test533 : PaidTree.Plan ledger 16 :=
  (.endCut face216)

theorem node533 : Proves ledger selector533 :=
  PaidTree.accepted (P := test533) (by decide +kernel)

def selector534 : Fin 16 → Fin 121 := ![0,69,30,2,3,34,66,102,7,8,9,11,12,13,14,15]

def test534 : PaidTree.Plan ledger 16 :=
  (.fork r68 1 4 (.endCut face86) (.endCut face222))

theorem node534 : Proves ledger selector534 :=
  PaidTree.accepted (P := test534) (by decide +kernel)

def selector535 : Fin 16 → Fin 121 := ![0,69,30,2,3,34,66,6,102,8,37,11,12,13,14,15]

def test535 : PaidTree.Plan ledger 16 :=
  (.endCut face219)

theorem node535 : Proves ledger selector535 :=
  PaidTree.accepted (P := test535) (by decide +kernel)

def selector536 : Fin 16 → Fin 121 := ![0,37,30,2,3,34,66,6,102,8,9,11,12,13,14,15]

def test536 : PaidTree.Plan ledger 16 :=
  (.endCut face220)

theorem node536 : Proves ledger selector536 :=
  PaidTree.accepted (P := test536) (by decide +kernel)

def selector537 : Fin 16 → Fin 121 := ![0,69,37,2,3,34,66,6,102,8,9,11,12,13,14,15]

def test537 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node537 : Proves ledger selector537 :=
  PaidTree.accepted (P := test537) (by decide +kernel)

def selector538 : Fin 16 → Fin 121 := ![0,69,30,2,3,34,66,6,102,8,9,11,12,13,14,15]

theorem node538 : Proves ledger selector538 := by
  refine divide (g := {10,1,2}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 37) node535 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node536 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node537 (by decide +kernel)

def selector539 : Fin 16 → Fin 121 := ![0,69,30,2,3,34,66,6,7,8,9,11,12,13,14,15]

theorem node539 : Proves ledger selector539 := by
  refine divide (g := {2,6,10,7,8}) (t := 102) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 102) node531 (by decide +kernel)
  · exact take_child (i := 6) (t := 102) node532 (by decide +kernel)
  · exact take_child (i := 10) (t := 102) node533 (by decide +kernel)
  · exact take_child (i := 7) (t := 102) node534 (by decide +kernel)
  · exact take_child (i := 8) (t := 102) node538 (by decide +kernel)

def selector540 : Fin 16 → Fin 121 := ![0,1,30,2,3,34,66,6,7,8,9,11,12,13,14,15]

def test540 : PaidTree.Plan ledger 16 :=
  (.fork r41 6 1 (.endCut face221) (.proved selector539 node539))

theorem node540 : Proves ledger selector540 :=
  PaidTree.accepted (P := test540) (by decide +kernel)

def selector541 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,66,34,7,8,9,11,12,13,14,15]

def test541 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node541 : Proves ledger selector541 :=
  PaidTree.accepted (P := test541) (by decide +kernel)

def selector542 : Fin 16 → Fin 121 := ![0,34,57,2,3,16,66,6,7,8,9,11,12,13,14,15]

def test542 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node542 : Proves ledger selector542 :=
  PaidTree.accepted (P := test542) (by decide +kernel)

def selector543 : Fin 16 → Fin 121 := ![0,34,30,2,3,16,66,6,7,8,57,11,12,13,14,15]

def test543 : PaidTree.Plan ledger 16 :=
  (.endCut face216)

theorem node543 : Proves ledger selector543 :=
  PaidTree.accepted (P := test543) (by decide +kernel)

def selector544 : Fin 16 → Fin 121 := ![57,34,30,2,3,16,102,6,7,8,9,11,12,13,14,15]

def test544 : PaidTree.Plan ledger 16 :=
  (.endCut face254)

theorem node544 : Proves ledger selector544 :=
  PaidTree.accepted (P := test544) (by decide +kernel)

def selector545 : Fin 16 → Fin 121 := ![57,34,102,2,3,16,66,6,7,8,9,11,12,13,14,15]

def test545 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node545 : Proves ledger selector545 :=
  PaidTree.accepted (P := test545) (by decide +kernel)

def selector546 : Fin 16 → Fin 121 := ![57,34,30,2,3,16,66,6,7,8,102,11,12,13,14,15]

def test546 : PaidTree.Plan ledger 16 :=
  (.endCut face216)

theorem node546 : Proves ledger selector546 :=
  PaidTree.accepted (P := test546) (by decide +kernel)

def selector547 : Fin 16 → Fin 121 := ![57,34,30,2,3,16,66,102,7,8,9,11,12,13,14,15]

def test547 : PaidTree.Plan ledger 16 :=
  (.endCut face86)

theorem node547 : Proves ledger selector547 :=
  PaidTree.accepted (P := test547) (by decide +kernel)

def selector548 : Fin 16 → Fin 121 := ![57,34,30,2,3,16,66,6,102,8,9,11,12,13,14,15]

def test548 : PaidTree.Plan ledger 16 :=
  (.endCut face220)

theorem node548 : Proves ledger selector548 :=
  PaidTree.accepted (P := test548) (by decide +kernel)

def selector549 : Fin 16 → Fin 121 := ![57,34,30,2,3,16,66,6,7,8,9,11,12,13,14,15]

theorem node549 : Proves ledger selector549 := by
  refine divide (g := {6,2,10,7,8}) (t := 102) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 102) node544 (by decide +kernel)
  · exact take_child (i := 2) (t := 102) node545 (by decide +kernel)
  · exact take_child (i := 10) (t := 102) node546 (by decide +kernel)
  · exact take_child (i := 7) (t := 102) node547 (by decide +kernel)
  · exact take_child (i := 8) (t := 102) node548 (by decide +kernel)

def selector550 : Fin 16 → Fin 121 := ![0,34,102,2,3,57,66,6,7,8,9,11,12,13,14,15]

def test550 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node550 : Proves ledger selector550 :=
  PaidTree.accepted (P := test550) (by decide +kernel)

def selector551 : Fin 16 → Fin 121 := ![0,34,30,2,3,57,102,6,7,8,9,11,12,13,14,15]

def test551 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node551 : Proves ledger selector551 :=
  PaidTree.accepted (P := test551) (by decide +kernel)

def selector552 : Fin 16 → Fin 121 := ![0,34,30,2,3,57,66,6,7,8,102,11,12,13,14,15]

def test552 : PaidTree.Plan ledger 16 :=
  (.endCut face216)

theorem node552 : Proves ledger selector552 :=
  PaidTree.accepted (P := test552) (by decide +kernel)

def selector553 : Fin 16 → Fin 121 := ![0,34,30,2,3,57,66,102,7,8,9,11,12,13,14,15]

def test553 : PaidTree.Plan ledger 16 :=
  (.endCut face86)

theorem node553 : Proves ledger selector553 :=
  PaidTree.accepted (P := test553) (by decide +kernel)

def selector554 : Fin 16 → Fin 121 := ![0,34,30,2,3,57,66,6,102,8,9,11,12,13,14,15]

def test554 : PaidTree.Plan ledger 16 :=
  (.endCut face220)

theorem node554 : Proves ledger selector554 :=
  PaidTree.accepted (P := test554) (by decide +kernel)

def selector555 : Fin 16 → Fin 121 := ![0,34,30,2,3,57,66,6,7,8,9,11,12,13,14,15]

theorem node555 : Proves ledger selector555 := by
  refine divide (g := {2,6,10,7,8}) (t := 102) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 102) node550 (by decide +kernel)
  · exact take_child (i := 6) (t := 102) node551 (by decide +kernel)
  · exact take_child (i := 10) (t := 102) node552 (by decide +kernel)
  · exact take_child (i := 7) (t := 102) node553 (by decide +kernel)
  · exact take_child (i := 8) (t := 102) node554 (by decide +kernel)

def selector556 : Fin 16 → Fin 121 := ![0,34,30,2,3,16,66,6,57,8,9,11,12,13,14,15]

def test556 : PaidTree.Plan ledger 16 :=
  (.endCut face220)

theorem node556 : Proves ledger selector556 :=
  PaidTree.accepted (P := test556) (by decide +kernel)

def selector557 : Fin 16 → Fin 121 := ![0,34,30,2,57,16,66,6,7,8,9,11,12,13,14,15]

def test557 : PaidTree.Plan ledger 16 :=
  (.endCut face34)

theorem node557 : Proves ledger selector557 :=
  PaidTree.accepted (P := test557) (by decide +kernel)

def selector558 : Fin 16 → Fin 121 := ![0,34,30,2,3,16,66,57,7,8,9,11,12,13,14,15]

def test558 : PaidTree.Plan ledger 16 :=
  (.endCut face86)

theorem node558 : Proves ledger selector558 :=
  PaidTree.accepted (P := test558) (by decide +kernel)

def selector559 : Fin 16 → Fin 121 := ![0,34,30,2,3,16,66,6,7,8,9,11,12,13,14,15]

theorem node559 : Proves ledger selector559 := by
  refine divide (g := {2,10,0,5,8,4,7}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 57) node542 (by decide +kernel)
  · exact take_child (i := 10) (t := 57) node543 (by decide +kernel)
  · exact take_child (i := 0) (t := 57) node549 (by decide +kernel)
  · exact take_child (i := 5) (t := 57) node555 (by decide +kernel)
  · exact take_child (i := 8) (t := 57) node556 (by decide +kernel)
  · exact take_child (i := 4) (t := 57) node557 (by decide +kernel)
  · exact take_child (i := 7) (t := 57) node558 (by decide +kernel)

def selector560 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,66,6,34,8,108,11,12,13,14,15]

def test560 : PaidTree.Plan ledger 16 :=
  (.endCut face219)

theorem node560 : Proves ledger selector560 :=
  PaidTree.accepted (P := test560) (by decide +kernel)

def selector561 : Fin 16 → Fin 121 := ![0,69,30,2,3,108,101,6,34,8,9,11,12,13,14,15]

def test561 : PaidTree.Plan ledger 16 :=
  (.endCut face221)

theorem node561 : Proves ledger selector561 :=
  PaidTree.accepted (P := test561) (by decide +kernel)

def selector562 : Fin 16 → Fin 121 := ![0,69,101,2,3,108,66,6,34,8,9,11,12,13,14,15]

def test562 : PaidTree.Plan ledger 16 :=
  (.endCut face223)

theorem node562 : Proves ledger selector562 :=
  PaidTree.accepted (P := test562) (by decide +kernel)

def selector563 : Fin 16 → Fin 121 := ![0,69,30,2,3,108,66,101,34,8,9,11,12,13,14,15]

def test563 : PaidTree.Plan ledger 16 :=
  (.endCut face224)

theorem node563 : Proves ledger selector563 :=
  PaidTree.accepted (P := test563) (by decide +kernel)

def selector564 : Fin 16 → Fin 121 := ![0,69,30,2,3,108,66,6,34,8,9,11,12,13,14,15]

theorem node564 : Proves ledger selector564 := by
  refine divide (g := {6,2,7}) (t := 101) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 101) node561 (by decide +kernel)
  · exact take_child (i := 2) (t := 101) node562 (by decide +kernel)
  · exact take_child (i := 7) (t := 101) node563 (by decide +kernel)

def selector565 : Fin 16 → Fin 121 := ![0,1,30,2,3,108,66,6,34,8,9,11,12,13,14,15]

def test565 : PaidTree.Plan ledger 16 :=
  (.fork r41 6 1 (.endCut face221) (.proved selector564 node564))

theorem node565 : Proves ledger selector565 :=
  PaidTree.accepted (P := test565) (by decide +kernel)

def selector566 : Fin 16 → Fin 121 := ![0,1,108,2,3,16,66,6,34,8,9,11,12,13,14,15]

def test566 : PaidTree.Plan ledger 16 :=
  (.fork r69 2 1 (.endCut face81) (.endCut face220))

theorem node566 : Proves ledger selector566 :=
  PaidTree.accepted (P := test566) (by decide +kernel)

def selector567 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,66,108,34,8,9,11,12,13,14,15]

def test567 : PaidTree.Plan ledger 16 :=
  (.fork r69 7 1 (.endCut face75) (.endCut face220))

theorem node567 : Proves ledger selector567 :=
  PaidTree.accepted (P := test567) (by decide +kernel)

def selector568 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,66,6,34,8,9,11,12,13,14,15]

theorem node568 : Proves ledger selector568 := by
  refine divide (g := {10,5,2,7}) (t := 108) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 108) node560 (by decide +kernel)
  · exact take_child (i := 5) (t := 108) node565 (by decide +kernel)
  · exact take_child (i := 2) (t := 108) node566 (by decide +kernel)
  · exact take_child (i := 7) (t := 108) node567 (by decide +kernel)

def selector569 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,66,6,7,8,9,11,12,13,14,15]

theorem node569 : Proves ledger selector569 := by
  refine divide (g := {2,10,0,5,7,1,8}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 34) node519 (by decide +kernel)
  · exact take_child (i := 10) (t := 34) node520 (by decide +kernel)
  · exact take_child (i := 0) (t := 34) node530 (by decide +kernel)
  · exact take_child (i := 5) (t := 34) node540 (by decide +kernel)
  · exact take_child (i := 7) (t := 34) node541 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node559 (by decide +kernel)
  · exact take_child (i := 8) (t := 34) node568 (by decide +kernel)

def selector570 : Fin 16 → Fin 121 := ![0,1,30,69,3,34,5,6,7,8,9,11,12,13,14,15]

def test570 : PaidTree.Plan ledger 16 :=
  (.endCut face225)

theorem node570 : Proves ledger selector570 :=
  PaidTree.accepted (P := test570) (by decide +kernel)

def selector571 : Fin 16 → Fin 121 := ![34,1,30,69,3,16,5,6,7,8,9,11,12,13,14,15]

def test571 : PaidTree.Plan ledger 16 :=
  (.endCut face226)

theorem node571 : Proves ledger selector571 :=
  PaidTree.accepted (P := test571) (by decide +kernel)

def selector572 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,6,7,8,34,11,12,13,14,15]

def test572 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node572 : Proves ledger selector572 :=
  PaidTree.accepted (P := test572) (by decide +kernel)

def selector573 : Fin 16 → Fin 121 := ![0,1,34,69,3,16,5,6,7,8,9,11,12,13,14,15]

def test573 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node573 : Proves ledger selector573 :=
  PaidTree.accepted (P := test573) (by decide +kernel)

def selector574 : Fin 16 → Fin 121 := ![104,1,30,69,3,16,5,34,7,8,9,11,12,13,14,15]

def test574 : PaidTree.Plan ledger 16 :=
  (.endCut face260)

theorem node574 : Proves ledger selector574 :=
  PaidTree.accepted (P := test574) (by decide +kernel)

def selector575 : Fin 16 → Fin 121 := ![0,1,104,69,3,16,5,34,7,8,9,11,12,13,14,15]

def test575 : PaidTree.Plan ledger 16 :=
  (.fork r70 6 2 (.endCut face96) (.endCut face122))

theorem node575 : Proves ledger selector575 :=
  PaidTree.accepted (P := test575) (by decide +kernel)

def selector576 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,34,7,8,104,11,12,13,14,15]

def test576 : PaidTree.Plan ledger 16 :=
  (.endCut face106)

theorem node576 : Proves ledger selector576 :=
  PaidTree.accepted (P := test576) (by decide +kernel)

def selector577 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,34,104,8,9,11,12,13,14,15]

def test577 : PaidTree.Plan ledger 16 :=
  (.endCut face105)

theorem node577 : Proves ledger selector577 :=
  PaidTree.accepted (P := test577) (by decide +kernel)

def selector578 : Fin 16 → Fin 121 := ![0,1,30,69,3,104,5,34,7,8,9,11,12,13,14,15]

def test578 : PaidTree.Plan ledger 16 :=
  (.endCut face107)

theorem node578 : Proves ledger selector578 :=
  PaidTree.accepted (P := test578) (by decide +kernel)

def selector579 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,34,7,8,9,11,12,13,14,15]

theorem node579 : Proves ledger selector579 := by
  refine divide (g := {0,2,10,8,5}) (t := 104) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 104) node574 (by decide +kernel)
  · exact take_child (i := 2) (t := 104) node575 (by decide +kernel)
  · exact take_child (i := 10) (t := 104) node576 (by decide +kernel)
  · exact take_child (i := 8) (t := 104) node577 (by decide +kernel)
  · exact take_child (i := 5) (t := 104) node578 (by decide +kernel)

def selector580 : Fin 16 → Fin 121 := ![0,34,30,69,70,16,5,108,7,8,9,11,12,13,14,15]

def test580 : PaidTree.Plan ledger 16 :=
  (.endCut face229)

theorem node580 : Proves ledger selector580 :=
  PaidTree.accepted (P := test580) (by decide +kernel)

def selector581 : Fin 16 → Fin 121 := ![0,34,30,69,70,16,5,6,7,8,108,11,12,13,14,15]

def test581 : PaidTree.Plan ledger 16 :=
  (.endCut face230)

theorem node581 : Proves ledger selector581 :=
  PaidTree.accepted (P := test581) (by decide +kernel)

def selector582 : Fin 16 → Fin 121 := ![0,34,108,69,70,16,5,6,7,8,9,11,12,13,14,15]

def test582 : PaidTree.Plan ledger 16 :=
  (.fork r71 8 2 (.endCut face231) (.endCut face154))

theorem node582 : Proves ledger selector582 :=
  PaidTree.accepted (P := test582) (by decide +kernel)

def selector583 : Fin 16 → Fin 121 := ![0,34,30,69,70,108,5,6,7,8,9,11,12,13,14,15]

def test583 : PaidTree.Plan ledger 16 :=
  (.endCut face232)

theorem node583 : Proves ledger selector583 :=
  PaidTree.accepted (P := test583) (by decide +kernel)

def selector584 : Fin 16 → Fin 121 := ![0,34,30,69,70,16,5,6,7,8,9,11,12,13,14,15]

theorem node584 : Proves ledger selector584 := by
  refine divide (g := {7,10,2,5}) (t := 108) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 108) node580 (by decide +kernel)
  · exact take_child (i := 10) (t := 108) node581 (by decide +kernel)
  · exact take_child (i := 2) (t := 108) node582 (by decide +kernel)
  · exact take_child (i := 5) (t := 108) node583 (by decide +kernel)

def selector585 : Fin 16 → Fin 121 := ![0,34,30,70,3,16,5,6,7,8,102,11,12,13,14,15]

def test585 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node585 : Proves ledger selector585 :=
  PaidTree.accepted (P := test585) (by decide +kernel)

def selector586 : Fin 16 → Fin 121 := ![0,34,102,70,3,16,5,6,7,8,9,11,12,13,14,15]

def test586 : PaidTree.Plan ledger 16 :=
  (.endCut face122)

theorem node586 : Proves ledger selector586 :=
  PaidTree.accepted (P := test586) (by decide +kernel)

def selector587 : Fin 16 → Fin 121 := ![0,34,30,70,3,16,5,6,102,8,9,11,12,13,14,15]

def test587 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node587 : Proves ledger selector587 :=
  PaidTree.accepted (P := test587) (by decide +kernel)

def selector588 : Fin 16 → Fin 121 := ![102,34,30,70,3,16,5,6,7,8,9,11,12,13,14,15]

def test588 : PaidTree.Plan ledger 16 :=
  (.endCut face226)

theorem node588 : Proves ledger selector588 :=
  PaidTree.accepted (P := test588) (by decide +kernel)

def selector589 : Fin 16 → Fin 121 := ![0,34,30,70,3,16,5,102,7,8,9,11,12,13,14,15]

def test589 : PaidTree.Plan ledger 16 :=
  (.endCut face235)

theorem node589 : Proves ledger selector589 :=
  PaidTree.accepted (P := test589) (by decide +kernel)

def selector590 : Fin 16 → Fin 121 := ![0,34,30,70,3,102,5,6,7,8,9,11,12,13,14,15]

def test590 : PaidTree.Plan ledger 16 :=
  (.endCut face225)

theorem node590 : Proves ledger selector590 :=
  PaidTree.accepted (P := test590) (by decide +kernel)

def selector591 : Fin 16 → Fin 121 := ![0,34,30,70,3,16,5,6,7,8,9,11,12,13,14,15]

theorem node591 : Proves ledger selector591 := by
  refine divide (g := {10,2,8,0,7,5}) (t := 102) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 102) node585 (by decide +kernel)
  · exact take_child (i := 2) (t := 102) node586 (by decide +kernel)
  · exact take_child (i := 8) (t := 102) node587 (by decide +kernel)
  · exact take_child (i := 0) (t := 102) node588 (by decide +kernel)
  · exact take_child (i := 7) (t := 102) node589 (by decide +kernel)
  · exact take_child (i := 5) (t := 102) node590 (by decide +kernel)

def selector592 : Fin 16 → Fin 121 := ![0,34,30,69,3,16,5,6,7,8,9,11,12,13,14,15]

def test592 : PaidTree.Plan ledger 16 :=
  (.fork r36 4 3 (.proved selector584 node584) (.proved selector591 node591))

theorem node592 : Proves ledger selector592 :=
  PaidTree.accepted (P := test592) (by decide +kernel)

def selector593 : Fin 16 → Fin 121 := ![0,1,30,69,3,46,5,6,34,8,9,11,12,13,14,15]

def test593 : PaidTree.Plan ledger 16 :=
  (.endCut face115)

theorem node593 : Proves ledger selector593 :=
  PaidTree.accepted (P := test593) (by decide +kernel)

def selector594 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,6,34,8,46,11,12,13,14,15]

def test594 : PaidTree.Plan ledger 16 :=
  (.fork r57 10 2 (.endCut face227) (.endCut face122))

theorem node594 : Proves ledger selector594 :=
  PaidTree.accepted (P := test594) (by decide +kernel)

def selector595 : Fin 16 → Fin 121 := ![46,1,30,69,3,16,5,6,34,8,9,11,12,13,14,15]

def test595 : PaidTree.Plan ledger 16 :=
  (.endCut face113)

theorem node595 : Proves ledger selector595 :=
  PaidTree.accepted (P := test595) (by decide +kernel)

def selector596 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,46,34,8,9,11,12,13,14,15]

def test596 : PaidTree.Plan ledger 16 :=
  (.endCut face237)

theorem node596 : Proves ledger selector596 :=
  PaidTree.accepted (P := test596) (by decide +kernel)

def selector597 : Fin 16 → Fin 121 := ![0,46,30,69,3,16,5,6,34,8,9,11,12,13,14,15]

def test597 : PaidTree.Plan ledger 16 :=
  (.fork r36 4 3 (.endCut face125) (.fork r55 2 1 (.endCut face122) (.endCut face233)))

theorem node597 : Proves ledger selector597 :=
  PaidTree.accepted (P := test597) (by decide +kernel)

def selector598 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,6,34,8,9,11,12,13,14,15]

theorem node598 : Proves ledger selector598 := by
  refine divide (g := {5,10,0,7,1}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 46) node593 (by decide +kernel)
  · exact take_child (i := 10) (t := 46) node594 (by decide +kernel)
  · exact take_child (i := 0) (t := 46) node595 (by decide +kernel)
  · exact take_child (i := 7) (t := 46) node596 (by decide +kernel)
  · exact take_child (i := 1) (t := 46) node597 (by decide +kernel)

def selector599 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,6,7,8,9,11,12,13,14,15]

theorem node599 : Proves ledger selector599 := by
  refine divide (g := {5,0,10,2,7,1,8}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 34) node570 (by decide +kernel)
  · exact take_child (i := 0) (t := 34) node571 (by decide +kernel)
  · exact take_child (i := 10) (t := 34) node572 (by decide +kernel)
  · exact take_child (i := 2) (t := 34) node573 (by decide +kernel)
  · exact take_child (i := 7) (t := 34) node579 (by decide +kernel)
  · exact take_child (i := 1) (t := 34) node592 (by decide +kernel)
  · exact take_child (i := 8) (t := 34) node598 (by decide +kernel)

def selector600 : Fin 16 → Fin 121 := ![0,69,30,66,70,16,5,6,7,8,108,11,12,13,14,15]

def test600 : PaidTree.Plan ledger 16 :=
  (.endCut face230)

theorem node600 : Proves ledger selector600 :=
  PaidTree.accepted (P := test600) (by decide +kernel)

def selector601 : Fin 16 → Fin 121 := ![0,69,30,66,70,16,5,108,7,8,9,11,12,13,14,15]

def test601 : PaidTree.Plan ledger 16 :=
  (.endCut face229)

theorem node601 : Proves ledger selector601 :=
  PaidTree.accepted (P := test601) (by decide +kernel)

def selector602 : Fin 16 → Fin 121 := ![0,69,108,66,70,16,5,6,7,8,9,11,12,13,14,15]

def test602 : PaidTree.Plan ledger 16 :=
  (.fork r71 8 2 (.endCut face231) (.endCut face154))

theorem node602 : Proves ledger selector602 :=
  PaidTree.accepted (P := test602) (by decide +kernel)

def selector603 : Fin 16 → Fin 121 := ![0,69,30,66,70,108,5,6,7,8,71,11,12,13,14,15]

def test603 : PaidTree.Plan ledger 16 :=
  (.endCut face230)

theorem node603 : Proves ledger selector603 :=
  PaidTree.accepted (P := test603) (by decide +kernel)

def selector604 : Fin 16 → Fin 121 := ![0,69,30,66,70,108,5,71,7,8,9,11,12,13,14,15]

def test604 : PaidTree.Plan ledger 16 :=
  (.endCut face229)

theorem node604 : Proves ledger selector604 :=
  PaidTree.accepted (P := test604) (by decide +kernel)

def selector605 : Fin 16 → Fin 121 := ![0,69,30,71,70,108,5,6,7,8,9,11,12,13,14,15]

def test605 : PaidTree.Plan ledger 16 :=
  (.endCut face232)

theorem node605 : Proves ledger selector605 :=
  PaidTree.accepted (P := test605) (by decide +kernel)

def selector606 : Fin 16 → Fin 121 := ![0,69,71,66,70,108,5,6,7,8,9,11,12,13,14,15]

def test606 : PaidTree.Plan ledger 16 :=
  (.fork r71 8 5 (.endCut face231) (.fork r72 8 2 (.endCut face231) (.endCut face154)))

theorem node606 : Proves ledger selector606 :=
  PaidTree.accepted (P := test606) (by decide +kernel)

def selector607 : Fin 16 → Fin 121 := ![0,69,30,66,70,108,5,6,7,8,9,11,12,13,14,15]

theorem node607 : Proves ledger selector607 := by
  refine divide (g := {10,7,3,2}) (t := 71) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 71) node603 (by decide +kernel)
  · exact take_child (i := 7) (t := 71) node604 (by decide +kernel)
  · exact take_child (i := 3) (t := 71) node605 (by decide +kernel)
  · exact take_child (i := 2) (t := 71) node606 (by decide +kernel)

def selector608 : Fin 16 → Fin 121 := ![0,69,30,66,70,16,5,6,7,8,9,11,12,13,14,15]

theorem node608 : Proves ledger selector608 := by
  refine divide (g := {10,7,2,5}) (t := 108) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 108) node600 (by decide +kernel)
  · exact take_child (i := 7) (t := 108) node601 (by decide +kernel)
  · exact take_child (i := 2) (t := 108) node602 (by decide +kernel)
  · exact take_child (i := 5) (t := 108) node607 (by decide +kernel)

def selector609 : Fin 16 → Fin 121 := ![0,70,102,66,3,16,5,6,7,8,9,11,12,13,14,15]

def test609 : PaidTree.Plan ledger 16 :=
  (.endCut face122)

theorem node609 : Proves ledger selector609 :=
  PaidTree.accepted (P := test609) (by decide +kernel)

def selector610 : Fin 16 → Fin 121 := ![0,70,30,102,3,111,5,6,7,8,9,11,12,13,14,15]

def test610 : PaidTree.Plan ledger 16 :=
  (.endCut face225)

theorem node610 : Proves ledger selector610 :=
  PaidTree.accepted (P := test610) (by decide +kernel)

def selector611 : Fin 16 → Fin 121 := ![111,70,30,102,3,16,5,6,7,8,9,11,12,13,14,15]

def test611 : PaidTree.Plan ledger 16 :=
  (.endCut face226)

theorem node611 : Proves ledger selector611 :=
  PaidTree.accepted (P := test611) (by decide +kernel)

def selector612 : Fin 16 → Fin 121 := ![0,70,30,102,3,85,5,6,111,8,9,11,12,13,14,15]

def test612 : PaidTree.Plan ledger 16 :=
  (.endCut face239)

theorem node612 : Proves ledger selector612 :=
  PaidTree.accepted (P := test612) (by decide +kernel)

def selector613 : Fin 16 → Fin 121 := ![0,70,30,102,3,16,5,85,111,8,9,11,12,13,14,15]

def test613 : PaidTree.Plan ledger 16 :=
  (.endCut face240)

theorem node613 : Proves ledger selector613 :=
  PaidTree.accepted (P := test613) (by decide +kernel)

def selector614 : Fin 16 → Fin 121 := ![0,70,85,102,3,16,5,6,111,8,9,11,12,13,14,15]

def test614 : PaidTree.Plan ledger 16 :=
  (.endCut face241)

theorem node614 : Proves ledger selector614 :=
  PaidTree.accepted (P := test614) (by decide +kernel)

def selector615 : Fin 16 → Fin 121 := ![0,70,30,102,3,16,5,6,111,8,9,11,12,13,14,15]

theorem node615 : Proves ledger selector615 := by
  refine divide (g := {5,7,2}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 85) node612 (by decide +kernel)
  · exact take_child (i := 7) (t := 85) node613 (by decide +kernel)
  · exact take_child (i := 2) (t := 85) node614 (by decide +kernel)

def selector616 : Fin 16 → Fin 121 := ![0,70,111,102,3,16,5,6,7,8,9,11,12,13,14,15]

def test616 : PaidTree.Plan ledger 16 :=
  (.endCut face122)

theorem node616 : Proves ledger selector616 :=
  PaidTree.accepted (P := test616) (by decide +kernel)

def selector617 : Fin 16 → Fin 121 := ![0,70,30,102,3,16,5,111,7,8,9,11,12,13,14,15]

def test617 : PaidTree.Plan ledger 16 :=
  (.endCut face235)

theorem node617 : Proves ledger selector617 :=
  PaidTree.accepted (P := test617) (by decide +kernel)

def selector618 : Fin 16 → Fin 121 := ![0,70,30,102,3,16,5,6,7,8,9,11,12,13,14,15]

theorem node618 : Proves ledger selector618 := by
  refine divide (g := {5,0,8,2,7}) (t := 111) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 111) node610 (by decide +kernel)
  · exact take_child (i := 0) (t := 111) node611 (by decide +kernel)
  · exact take_child (i := 8) (t := 111) node615 (by decide +kernel)
  · exact take_child (i := 2) (t := 111) node616 (by decide +kernel)
  · exact take_child (i := 7) (t := 111) node617 (by decide +kernel)

def selector619 : Fin 16 → Fin 121 := ![0,70,30,66,3,16,5,6,7,8,102,11,12,13,14,15]

def test619 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node619 : Proves ledger selector619 :=
  PaidTree.accepted (P := test619) (by decide +kernel)

def selector620 : Fin 16 → Fin 121 := ![0,70,30,66,3,16,5,102,7,8,9,11,12,13,14,15]

def test620 : PaidTree.Plan ledger 16 :=
  (.endCut face235)

theorem node620 : Proves ledger selector620 :=
  PaidTree.accepted (P := test620) (by decide +kernel)

def selector621 : Fin 16 → Fin 121 := ![0,70,30,66,3,16,5,6,102,8,9,11,12,13,14,15]

def test621 : PaidTree.Plan ledger 16 :=
  (.endCut face233)

theorem node621 : Proves ledger selector621 :=
  PaidTree.accepted (P := test621) (by decide +kernel)

def selector622 : Fin 16 → Fin 121 := ![0,70,30,66,3,16,5,6,7,8,9,11,12,13,14,15]

theorem node622 : Proves ledger selector622 := by
  refine divide (g := {2,3,10,7,8}) (t := 102) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 102) node609 (by decide +kernel)
  · exact take_child (i := 3) (t := 102) node618 (by decide +kernel)
  · exact take_child (i := 10) (t := 102) node619 (by decide +kernel)
  · exact take_child (i := 7) (t := 102) node620 (by decide +kernel)
  · exact take_child (i := 8) (t := 102) node621 (by decide +kernel)

def selector623 : Fin 16 → Fin 121 := ![0,1,30,66,3,16,5,6,7,8,9,11,12,13,14,15]

def test623 : PaidTree.Plan ledger 16 :=
  (.fork r41 3 1 (.proved selector599 node599) (.fork r36 4 1 (.proved selector608 node608) (.proved selector622 node622)))

theorem node623 : Proves ledger selector623 :=
  PaidTree.accepted (P := test623) (by decide +kernel)

def selector624 : Fin 16 → Fin 121 := ![66,1,30,105,3,16,5,6,7,8,71,11,12,13,14,15]

def test624 : PaidTree.Plan ledger 16 :=
  (.fork r74 10 8 (.endCut face227) (.fork r73 1 10 (.endCut face233) (.endCut face227)))

theorem node624 : Proves ledger selector624 :=
  PaidTree.accepted (P := test624) (by decide +kernel)

def selector625 : Fin 16 → Fin 121 := ![71,77,30,105,3,16,5,6,7,8,107,11,12,13,14,15]

def test625 : PaidTree.Plan ledger 16 :=
  (.fork r72 8 0 (.endCut face243) (.endCut face227))

theorem node625 : Proves ledger selector625 :=
  PaidTree.accepted (P := test625) (by decide +kernel)

def selector626 : Fin 16 → Fin 121 := ![71,77,107,105,3,16,5,6,7,8,9,11,12,13,14,15]

def test626 : PaidTree.Plan ledger 16 :=
  (.fork r72 8 0 (.fork r75 8 1 (.endCut face137) (.endCut face233)) (.endCut face122))

theorem node626 : Proves ledger selector626 :=
  PaidTree.accepted (P := test626) (by decide +kernel)

def selector627 : Fin 16 → Fin 121 := ![71,77,30,105,3,16,5,107,7,8,9,11,12,13,14,15]

def test627 : PaidTree.Plan ledger 16 :=
  (.fork r72 8 0 (.endCut face247) (.endCut face260))

theorem node627 : Proves ledger selector627 :=
  PaidTree.accepted (P := test627) (by decide +kernel)

def selector628 : Fin 16 → Fin 121 := ![71,77,30,107,3,16,5,6,7,8,9,11,12,13,14,15]

def test628 : PaidTree.Plan ledger 16 :=
  (.fork r72 8 0 (.endCut face242) (.endCut face226))

theorem node628 : Proves ledger selector628 :=
  PaidTree.accepted (P := test628) (by decide +kernel)

def selector629 : Fin 16 → Fin 121 := ![71,77,30,105,3,16,5,6,107,8,9,11,12,13,14,15]

def test629 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node629 : Proves ledger selector629 :=
  PaidTree.accepted (P := test629) (by decide +kernel)

def selector630 : Fin 16 → Fin 121 := ![71,77,30,105,3,16,5,6,7,8,9,11,12,13,14,15]

theorem node630 : Proves ledger selector630 := by
  refine divide (g := {10,2,7,3,8}) (t := 107) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 107) node625 (by decide +kernel)
  · exact take_child (i := 2) (t := 107) node626 (by decide +kernel)
  · exact take_child (i := 7) (t := 107) node627 (by decide +kernel)
  · exact take_child (i := 3) (t := 107) node628 (by decide +kernel)
  · exact take_child (i := 8) (t := 107) node629 (by decide +kernel)

def selector631 : Fin 16 → Fin 121 := ![71,1,30,105,3,16,5,6,7,8,9,11,12,13,14,15]

def test631 : PaidTree.Plan ledger 16 :=
  (.fork r76 3 1 (.fork r72 8 0 (.endCut face242) (.endCut face226)) (.proved selector630 node630))

theorem node631 : Proves ledger selector631 :=
  PaidTree.accepted (P := test631) (by decide +kernel)

def selector632 : Fin 16 → Fin 121 := ![66,1,71,105,3,16,5,6,7,8,9,11,12,13,14,15]

def test632 : PaidTree.Plan ledger 16 :=
  (.fork r72 8 2 (.fork r77 2 1 (.endCut face122) (.endCut face233)) (.endCut face122))

theorem node632 : Proves ledger selector632 :=
  PaidTree.accepted (P := test632) (by decide +kernel)

def selector633 : Fin 16 → Fin 121 := ![66,1,30,105,3,16,5,71,7,8,9,11,12,13,14,15]

def test633 : PaidTree.Plan ledger 16 :=
  (.fork r72 8 7 (.endCut face247) (.fork r79 7 1 (.fork r39 4 0 (.fork r78 4 1 (.endCut face248) (.endCut face235)) (.fork r78 0 1 (.endCut face250) (.endCut face235))) (.endCut face235)))

theorem node633 : Proves ledger selector633 :=
  PaidTree.accepted (P := test633) (by decide +kernel)

def selector634 : Fin 16 → Fin 121 := ![66,1,30,105,3,16,5,6,7,8,9,11,12,13,14,15]

theorem node634 : Proves ledger selector634 := by
  refine divide (g := {10,0,2,7}) (t := 71) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 71) node624 (by decide +kernel)
  · exact take_child (i := 0) (t := 71) node631 (by decide +kernel)
  · exact take_child (i := 2) (t := 71) node632 (by decide +kernel)
  · exact take_child (i := 7) (t := 71) node633 (by decide +kernel)

def selector635 : Fin 16 → Fin 121 := ![66,1,30,2,3,16,105,6,7,8,71,11,12,13,14,15]

def test635 : PaidTree.Plan ledger 16 :=
  (.fork r74 10 8 (.endCut face216) (.endCut face219))

theorem node635 : Proves ledger selector635 :=
  PaidTree.accepted (P := test635) (by decide +kernel)

def selector636 : Fin 16 → Fin 121 := ![66,1,71,2,3,16,105,6,7,8,9,11,12,13,14,15]

def test636 : PaidTree.Plan ledger 16 :=
  (.fork r73 1 2 (.endCut face251) (.endCut face81))

theorem node636 : Proves ledger selector636 :=
  PaidTree.accepted (P := test636) (by decide +kernel)

def selector637 : Fin 16 → Fin 121 := ![71,1,30,2,3,16,105,113,7,8,9,11,12,13,14,15]

def test637 : PaidTree.Plan ledger 16 :=
  (.fork r72 8 0 (.endCut face252) (.endCut face253))

theorem node637 : Proves ledger selector637 :=
  PaidTree.accepted (P := test637) (by decide +kernel)

def selector638 : Fin 16 → Fin 121 := ![71,1,113,2,3,16,105,6,7,8,9,11,12,13,14,15]

def test638 : PaidTree.Plan ledger 16 :=
  (.fork r73 1 0 (.endCut face251) (.fork r80 2 1 (.endCut face81) (.endCut face251)))

theorem node638 : Proves ledger selector638 :=
  PaidTree.accepted (P := test638) (by decide +kernel)

def selector639 : Fin 16 → Fin 121 := ![71,1,30,2,3,16,113,6,7,8,9,11,12,13,14,15]

def test639 : PaidTree.Plan ledger 16 :=
  (.endCut face254)

theorem node639 : Proves ledger selector639 :=
  PaidTree.accepted (P := test639) (by decide +kernel)

def selector640 : Fin 16 → Fin 121 := ![71,1,30,2,3,16,105,6,7,8,9,11,12,13,14,15]

theorem node640 : Proves ledger selector640 := by
  refine divide (g := {7,2,6}) (t := 113) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 113) node637 (by decide +kernel)
  · exact take_child (i := 2) (t := 113) node638 (by decide +kernel)
  · exact take_child (i := 6) (t := 113) node639 (by decide +kernel)

def selector641 : Fin 16 → Fin 121 := ![66,1,30,2,3,16,105,71,7,8,9,11,12,13,14,15]

def test641 : PaidTree.Plan ledger 16 :=
  (.fork r72 8 7 (.fork r77 7 1 (.endCut face217) (.endCut face220)) (.endCut face217))

theorem node641 : Proves ledger selector641 :=
  PaidTree.accepted (P := test641) (by decide +kernel)

def selector642 : Fin 16 → Fin 121 := ![66,1,30,2,3,16,105,6,7,8,9,11,12,13,14,15]

theorem node642 : Proves ledger selector642 := by
  refine divide (g := {10,2,0,7}) (t := 71) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 71) node635 (by decide +kernel)
  · exact take_child (i := 2) (t := 71) node636 (by decide +kernel)
  · exact take_child (i := 0) (t := 71) node640 (by decide +kernel)
  · exact take_child (i := 7) (t := 71) node641 (by decide +kernel)

def selector643 : Fin 16 → Fin 121 := ![105,1,107,2,3,16,85,6,7,8,9,11,12,13,14,15]

def test643 : PaidTree.Plan ledger 16 :=
  (.endCut face255)

theorem node643 : Proves ledger selector643 :=
  PaidTree.accepted (P := test643) (by decide +kernel)

def selector644 : Fin 16 → Fin 121 := ![105,1,30,2,3,16,85,6,7,8,107,11,12,13,14,15]

def test644 : PaidTree.Plan ledger 16 :=
  (.endCut face216)

theorem node644 : Proves ledger selector644 :=
  PaidTree.accepted (P := test644) (by decide +kernel)

def selector645 : Fin 16 → Fin 121 := ![105,1,30,2,3,16,85,107,7,8,9,11,12,13,14,15]

def test645 : PaidTree.Plan ledger 16 :=
  (.endCut face250)

theorem node645 : Proves ledger selector645 :=
  PaidTree.accepted (P := test645) (by decide +kernel)

def selector646 : Fin 16 → Fin 121 := ![107,1,30,2,3,16,85,6,7,8,9,11,12,13,14,15]

def test646 : PaidTree.Plan ledger 16 :=
  (.endCut face254)

theorem node646 : Proves ledger selector646 :=
  PaidTree.accepted (P := test646) (by decide +kernel)

def selector647 : Fin 16 → Fin 121 := ![105,1,30,2,3,16,85,6,107,8,9,11,12,13,14,15]

def test647 : PaidTree.Plan ledger 16 :=
  (.fork r81 1 0 (.endCut face256) (.endCut face218))

theorem node647 : Proves ledger selector647 :=
  PaidTree.accepted (P := test647) (by decide +kernel)

def selector648 : Fin 16 → Fin 121 := ![105,1,30,2,3,16,85,6,7,8,9,11,12,13,14,15]

theorem node648 : Proves ledger selector648 := by
  refine divide (g := {2,10,7,0,8}) (t := 107) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 107) node643 (by decide +kernel)
  · exact take_child (i := 10) (t := 107) node644 (by decide +kernel)
  · exact take_child (i := 7) (t := 107) node645 (by decide +kernel)
  · exact take_child (i := 0) (t := 107) node646 (by decide +kernel)
  · exact take_child (i := 8) (t := 107) node647 (by decide +kernel)

def selector649 : Fin 16 → Fin 121 := ![105,1,85,2,3,16,17,6,7,8,9,11,12,13,14,15]

def test649 : PaidTree.Plan ledger 16 :=
  (.endCut face255)

theorem node649 : Proves ledger selector649 :=
  PaidTree.accepted (P := test649) (by decide +kernel)

def selector650 : Fin 16 → Fin 121 := ![105,1,85,17,3,16,5,6,7,8,9,11,12,13,14,15]

def test650 : PaidTree.Plan ledger 16 :=
  (.endCut face257)

theorem node650 : Proves ledger selector650 :=
  PaidTree.accepted (P := test650) (by decide +kernel)

def selector651 : Fin 16 → Fin 121 := ![105,1,85,2,3,16,5,6,7,8,17,11,12,13,14,15]

def test651 : PaidTree.Plan ledger 16 :=
  (.endCut face258)

theorem node651 : Proves ledger selector651 :=
  PaidTree.accepted (P := test651) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
