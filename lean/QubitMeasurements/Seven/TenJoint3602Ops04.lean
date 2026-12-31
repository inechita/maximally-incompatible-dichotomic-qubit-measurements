import QubitMeasurements.Seven.TenJoint3602Ops03

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector540 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,7,15,9,10,11,12,13,14]

theorem node540 : Proves ledger selector540 := by
  refine divide (g := {7,1,4,6}) (t := 51) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 51) node392 (by decide +kernel)
  · exact take_child (i := 1) (t := 51) node463 (by decide +kernel)
  · exact take_child (i := 4) (t := 51) node485 (by decide +kernel)
  · exact take_child (i := 6) (t := 51) node539 (by decide +kernel)

def selector541 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,7,8,9,10,11,12,13,14]

def test541 : PaidTree.Plan ledger 15 :=
  (.fork r8 0 8 (.proved selector382 node382) (.proved selector540 node540))

theorem node541 : Proves ledger selector541 :=
  PaidTree.accepted (P := test541) (by decide +kernel)

def selector542 : Fin 15 → Fin 81 := ![15,30,1,2,19,4,16,6,8,9,10,11,12,13,14]

def test542 : PaidTree.Plan ledger 15 :=
  (.endCut face124)

theorem node542 : Proves ledger selector542 :=
  PaidTree.accepted (P := test542) (by decide +kernel)

def selector543 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,16,6,8,9,19,11,12,13,14]

def test543 : PaidTree.Plan ledger 15 :=
  (.endCut face132)

theorem node543 : Proves ledger selector543 :=
  PaidTree.accepted (P := test543) (by decide +kernel)

def selector544 : Fin 15 → Fin 81 := ![15,30,1,2,3,19,16,6,8,9,10,11,12,13,14]

def test544 : PaidTree.Plan ledger 15 :=
  (.endCut face223)

theorem node544 : Proves ledger selector544 :=
  PaidTree.accepted (P := test544) (by decide +kernel)

def selector545 : Fin 15 → Fin 81 := ![19,30,1,2,3,4,16,6,8,9,10,11,12,13,14]

def test545 : PaidTree.Plan ledger 15 :=
  (.endCut face221)

theorem node545 : Proves ledger selector545 :=
  PaidTree.accepted (P := test545) (by decide +kernel)

def selector546 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,16,6,8,9,10,11,12,13,14]

theorem node546 : Proves ledger selector546 := by
  refine divide (g := {4,10,5,0}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 19) node542 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node543 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node544 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node545 (by decide +kernel)

def selector547 : Fin 15 → Fin 81 := ![15,30,1,2,19,4,5,6,8,16,10,11,12,13,14]

def test547 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node547 : Proves ledger selector547 :=
  PaidTree.accepted (P := test547) (by decide +kernel)

def selector548 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,5,6,8,16,19,11,12,13,14]

def test548 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node548 : Proves ledger selector548 :=
  PaidTree.accepted (P := test548) (by decide +kernel)

def selector549 : Fin 15 → Fin 81 := ![19,30,1,2,3,4,5,6,8,16,10,11,12,13,14]

def test549 : PaidTree.Plan ledger 15 :=
  (.endCut face221)

theorem node549 : Proves ledger selector549 :=
  PaidTree.accepted (P := test549) (by decide +kernel)

def selector550 : Fin 15 → Fin 81 := ![15,30,1,2,3,19,5,6,8,16,10,11,12,13,14]

def test550 : PaidTree.Plan ledger 15 :=
  (.endCut face223)

theorem node550 : Proves ledger selector550 :=
  PaidTree.accepted (P := test550) (by decide +kernel)

def selector551 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,5,6,8,16,10,11,12,13,14]

theorem node551 : Proves ledger selector551 := by
  refine divide (g := {4,10,0,5}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 19) node547 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node548 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node549 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node550 (by decide +kernel)

def selector552 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,21,6,15,9,16,11,12,13,14]

def test552 : PaidTree.Plan ledger 15 :=
  (.endCut face130)

theorem node552 : Proves ledger selector552 :=
  PaidTree.accepted (P := test552) (by decide +kernel)

def selector553 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,6,15,21,16,11,12,13,14]

def test553 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node553 : Proves ledger selector553 :=
  PaidTree.accepted (P := test553) (by decide +kernel)

def selector554 : Fin 15 → Fin 81 := ![0,30,1,21,3,4,18,6,15,9,16,11,12,13,14]

def test554 : PaidTree.Plan ledger 15 :=
  (.endCut face130)

theorem node554 : Proves ledger selector554 :=
  PaidTree.accepted (P := test554) (by decide +kernel)

def selector555 : Fin 15 → Fin 81 := ![0,30,1,21,3,4,5,6,15,18,16,11,12,13,14]

def test555 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node555 : Proves ledger selector555 :=
  PaidTree.accepted (P := test555) (by decide +kernel)

def selector556 : Fin 15 → Fin 81 := ![0,30,1,21,3,18,5,6,15,9,16,11,12,13,14]

def test556 : PaidTree.Plan ledger 15 :=
  (.endCut face226)

theorem node556 : Proves ledger selector556 :=
  PaidTree.accepted (P := test556) (by decide +kernel)

def selector557 : Fin 15 → Fin 81 := ![0,30,1,21,3,4,5,6,15,9,16,11,12,13,14]

theorem node557 : Proves ledger selector557 := by
  refine divide (g := {6,9,5}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 18) node554 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node555 (by decide +kernel)
  · exact take_child (i := 5) (t := 18) node556 (by decide +kernel)

def selector558 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,6,15,9,16,11,12,13,14]

theorem node558 : Proves ledger selector558 := by
  refine divide (g := {6,9,3}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 21) node552 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node553 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node557 (by decide +kernel)

def selector559 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,21,6,15,9,10,11,12,13,14]

def test559 : PaidTree.Plan ledger 15 :=
  (.endCut face125)

theorem node559 : Proves ledger selector559 :=
  PaidTree.accepted (P := test559) (by decide +kernel)

def selector560 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,5,6,15,21,10,11,12,13,14]

def test560 : PaidTree.Plan ledger 15 :=
  (.endCut face225)

theorem node560 : Proves ledger selector560 :=
  PaidTree.accepted (P := test560) (by decide +kernel)

def selector561 : Fin 15 → Fin 81 := ![0,30,1,21,16,4,18,6,15,9,10,11,12,13,14]

def test561 : PaidTree.Plan ledger 15 :=
  (.endCut face125)

theorem node561 : Proves ledger selector561 :=
  PaidTree.accepted (P := test561) (by decide +kernel)

def selector562 : Fin 15 → Fin 81 := ![0,30,1,21,16,4,5,6,15,18,10,11,12,13,14]

def test562 : PaidTree.Plan ledger 15 :=
  (.endCut face225)

theorem node562 : Proves ledger selector562 :=
  PaidTree.accepted (P := test562) (by decide +kernel)

def selector563 : Fin 15 → Fin 81 := ![0,30,1,21,16,18,5,6,15,9,10,11,12,13,14]

def test563 : PaidTree.Plan ledger 15 :=
  (.endCut face226)

theorem node563 : Proves ledger selector563 :=
  PaidTree.accepted (P := test563) (by decide +kernel)

def selector564 : Fin 15 → Fin 81 := ![0,30,1,21,16,4,5,6,15,9,10,11,12,13,14]

theorem node564 : Proves ledger selector564 := by
  refine divide (g := {6,9,5}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 18) node561 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node562 (by decide +kernel)
  · exact take_child (i := 5) (t := 18) node563 (by decide +kernel)

def selector565 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,5,6,15,9,10,11,12,13,14]

theorem node565 : Proves ledger selector565 := by
  refine divide (g := {6,9,3}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 21) node559 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node560 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node564 (by decide +kernel)

def selector566 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,6,8,9,10,11,12,13,14]

def test566 : PaidTree.Plan ledger 15 :=
  (.fork r8 0 8 (.fork r1 6 9 (.proved selector546 node546) (.proved selector551 node551)) (.fork r37 10 4 (.proved selector558 node558) (.proved selector565 node565)))

theorem node566 : Proves ledger selector566 :=
  PaidTree.accepted (P := test566) (by decide +kernel)

def selector567 : Fin 15 → Fin 81 := ![26,30,1,2,16,4,5,6,15,8,10,11,12,13,14]

def test567 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node567 : Proves ledger selector567 :=
  PaidTree.accepted (P := test567) (by decide +kernel)

def selector568 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,5,6,15,26,10,11,12,13,14]

def test568 : PaidTree.Plan ledger 15 :=
  (.endCut face225)

theorem node568 : Proves ledger selector568 :=
  PaidTree.accepted (P := test568) (by decide +kernel)

def selector569 : Fin 15 → Fin 81 := ![0,30,1,26,16,4,5,6,15,8,10,11,12,13,14]

def test569 : PaidTree.Plan ledger 15 :=
  (.endCut face266)

theorem node569 : Proves ledger selector569 :=
  PaidTree.accepted (P := test569) (by decide +kernel)

def selector570 : Fin 15 → Fin 81 := ![0,30,1,2,26,4,5,6,15,8,10,11,12,13,14]

def test570 : PaidTree.Plan ledger 15 :=
  (.endCut face228)

theorem node570 : Proves ledger selector570 :=
  PaidTree.accepted (P := test570) (by decide +kernel)

def selector571 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,5,6,15,8,10,11,12,13,14]

theorem node571 : Proves ledger selector571 := by
  refine divide (g := {0,9,3,4}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 26) node567 (by decide +kernel)
  · exact take_child (i := 9) (t := 26) node568 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node569 (by decide +kernel)
  · exact take_child (i := 4) (t := 26) node570 (by decide +kernel)

def selector572 : Fin 15 → Fin 81 := ![26,15,1,2,16,4,5,6,7,8,10,11,12,13,14]

def test572 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node572 : Proves ledger selector572 :=
  PaidTree.accepted (P := test572) (by decide +kernel)

def selector573 : Fin 15 → Fin 81 := ![0,15,1,24,16,4,22,6,7,26,10,11,12,13,14]

def test573 : PaidTree.Plan ledger 15 :=
  (.endCut face266)

theorem node573 : Proves ledger selector573 :=
  PaidTree.accepted (P := test573) (by decide +kernel)

def selector574 : Fin 15 → Fin 81 := ![24,15,1,2,16,4,22,6,7,26,10,11,12,13,14]

def test574 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node574 : Proves ledger selector574 :=
  PaidTree.accepted (P := test574) (by decide +kernel)

def selector575 : Fin 15 → Fin 81 := ![0,15,1,2,16,24,22,6,7,26,10,11,12,13,14]

def test575 : PaidTree.Plan ledger 15 :=
  (.endCut face21)

theorem node575 : Proves ledger selector575 :=
  PaidTree.accepted (P := test575) (by decide +kernel)

def selector576 : Fin 15 → Fin 81 := ![0,15,1,2,24,4,22,6,7,26,10,11,12,13,14]

def test576 : PaidTree.Plan ledger 15 :=
  (.endCut face14)

theorem node576 : Proves ledger selector576 :=
  PaidTree.accepted (P := test576) (by decide +kernel)

def selector577 : Fin 15 → Fin 81 := ![0,15,1,2,16,4,22,6,24,26,10,11,12,13,14]

def test577 : PaidTree.Plan ledger 15 :=
  (.endCut face225)

theorem node577 : Proves ledger selector577 :=
  PaidTree.accepted (P := test577) (by decide +kernel)

def selector578 : Fin 15 → Fin 81 := ![0,15,1,2,16,4,22,24,7,26,10,11,12,13,14]

def test578 : PaidTree.Plan ledger 15 :=
  (.endCut face171)

theorem node578 : Proves ledger selector578 :=
  PaidTree.accepted (P := test578) (by decide +kernel)

def selector579 : Fin 15 → Fin 81 := ![0,15,1,2,16,4,22,6,7,26,10,11,12,13,14]

theorem node579 : Proves ledger selector579 := by
  refine divide (g := {3,0,5,4,8,7}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 24) node573 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node574 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node575 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node576 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node577 (by decide +kernel)
  · exact take_child (i := 7) (t := 24) node578 (by decide +kernel)

def selector580 : Fin 15 → Fin 81 := ![0,15,1,2,16,4,5,6,7,26,10,11,12,13,14]

def test580 : PaidTree.Plan ledger 15 :=
  (.fork r2 4 6 (.endCut face14) (.proved selector579 node579))

theorem node580 : Proves ledger selector580 :=
  PaidTree.accepted (P := test580) (by decide +kernel)

def selector581 : Fin 15 → Fin 81 := ![0,15,1,26,16,4,5,6,7,8,10,11,12,13,14]

def test581 : PaidTree.Plan ledger 15 :=
  (.endCut face266)

theorem node581 : Proves ledger selector581 :=
  PaidTree.accepted (P := test581) (by decide +kernel)

def selector582 : Fin 15 → Fin 81 := ![0,15,1,2,26,4,5,6,7,8,10,11,12,13,14]

def test582 : PaidTree.Plan ledger 15 :=
  (.endCut face228)

theorem node582 : Proves ledger selector582 :=
  PaidTree.accepted (P := test582) (by decide +kernel)

def selector583 : Fin 15 → Fin 81 := ![0,15,1,2,16,4,5,6,7,8,10,11,12,13,14]

theorem node583 : Proves ledger selector583 := by
  refine divide (g := {0,9,3,4}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 26) node572 (by decide +kernel)
  · exact take_child (i := 9) (t := 26) node580 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node581 (by decide +kernel)
  · exact take_child (i := 4) (t := 26) node582 (by decide +kernel)

def selector584 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,5,6,50,8,16,11,12,13,14]

def test584 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node584 : Proves ledger selector584 :=
  PaidTree.accepted (P := test584) (by decide +kernel)

def selector585 : Fin 15 → Fin 81 := ![15,19,1,2,3,23,5,6,17,8,16,11,12,13,14]

def test585 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node585 : Proves ledger selector585 :=
  PaidTree.accepted (P := test585) (by decide +kernel)

def selector586 : Fin 15 → Fin 81 := ![15,19,1,2,23,4,5,6,17,8,16,11,12,13,14]

def test586 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node586 : Proves ledger selector586 :=
  PaidTree.accepted (P := test586) (by decide +kernel)

def selector587 : Fin 15 → Fin 81 := ![15,19,1,23,3,4,5,6,17,8,16,11,12,13,14]

def test587 : PaidTree.Plan ledger 15 :=
  (.endCut face148)

theorem node587 : Proves ledger selector587 :=
  PaidTree.accepted (P := test587) (by decide +kernel)

def selector588 : Fin 15 → Fin 81 := ![23,19,1,2,3,4,5,6,17,8,16,11,12,13,14]

def test588 : PaidTree.Plan ledger 15 :=
  (.endCut face5)

theorem node588 : Proves ledger selector588 :=
  PaidTree.accepted (P := test588) (by decide +kernel)

def selector589 : Fin 15 → Fin 81 := ![15,19,1,2,3,4,23,6,17,8,16,11,12,13,14]

def test589 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node589 : Proves ledger selector589 :=
  PaidTree.accepted (P := test589) (by decide +kernel)

def selector590 : Fin 15 → Fin 81 := ![15,19,23,2,3,4,5,6,17,8,16,11,12,13,14]

def test590 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node590 : Proves ledger selector590 :=
  PaidTree.accepted (P := test590) (by decide +kernel)

def selector591 : Fin 15 → Fin 81 := ![15,19,1,2,3,4,5,6,17,8,16,11,12,13,14]

theorem node591 : Proves ledger selector591 := by
  refine divide (g := {5,4,3,0,6,2}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 23) node585 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node586 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node587 (by decide +kernel)
  · exact take_child (i := 0) (t := 23) node588 (by decide +kernel)
  · exact take_child (i := 6) (t := 23) node589 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node590 (by decide +kernel)

def selector592 : Fin 15 → Fin 81 := ![15,50,1,2,23,4,5,6,7,8,19,11,12,13,14]

def test592 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node592 : Proves ledger selector592 :=
  PaidTree.accepted (P := test592) (by decide +kernel)

def selector593 : Fin 15 → Fin 81 := ![15,50,1,23,3,4,5,6,7,8,19,11,12,13,14]

def test593 : PaidTree.Plan ledger 15 :=
  (.endCut face148)

theorem node593 : Proves ledger selector593 :=
  PaidTree.accepted (P := test593) (by decide +kernel)

def selector594 : Fin 15 → Fin 81 := ![15,53,1,2,3,23,5,6,7,8,19,11,12,13,14]

def test594 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node594 : Proves ledger selector594 :=
  PaidTree.accepted (P := test594) (by decide +kernel)

def selector595 : Fin 15 → Fin 81 := ![15,50,1,2,53,23,5,6,7,8,19,11,12,13,14]

def test595 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node595 : Proves ledger selector595 :=
  PaidTree.accepted (P := test595) (by decide +kernel)

def selector596 : Fin 15 → Fin 81 := ![15,50,1,53,3,23,5,6,7,8,19,11,12,13,14]

def test596 : PaidTree.Plan ledger 15 :=
  (.endCut face148)

theorem node596 : Proves ledger selector596 :=
  PaidTree.accepted (P := test596) (by decide +kernel)

def selector597 : Fin 15 → Fin 81 := ![15,50,53,2,3,23,5,6,7,8,19,11,12,13,14]

def test597 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node597 : Proves ledger selector597 :=
  PaidTree.accepted (P := test597) (by decide +kernel)

def selector598 : Fin 15 → Fin 81 := ![15,50,1,2,3,23,53,6,7,8,19,11,12,13,14]

def test598 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node598 : Proves ledger selector598 :=
  PaidTree.accepted (P := test598) (by decide +kernel)

def selector599 : Fin 15 → Fin 81 := ![15,50,1,2,3,23,5,6,53,8,19,11,12,13,14]

def test599 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node599 : Proves ledger selector599 :=
  PaidTree.accepted (P := test599) (by decide +kernel)

def selector600 : Fin 15 → Fin 81 := ![15,50,1,2,3,23,5,6,7,8,19,11,12,13,14]

theorem node600 : Proves ledger selector600 := by
  refine divide (g := {1,4,3,2,6,8}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 53) node594 (by decide +kernel)
  · exact take_child (i := 4) (t := 53) node595 (by decide +kernel)
  · exact take_child (i := 3) (t := 53) node596 (by decide +kernel)
  · exact take_child (i := 2) (t := 53) node597 (by decide +kernel)
  · exact take_child (i := 6) (t := 53) node598 (by decide +kernel)
  · exact take_child (i := 8) (t := 53) node599 (by decide +kernel)

def selector601 : Fin 15 → Fin 81 := ![23,50,1,2,53,4,5,6,7,8,19,11,12,13,14]

def test601 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node601 : Proves ledger selector601 :=
  PaidTree.accepted (P := test601) (by decide +kernel)

def selector602 : Fin 15 → Fin 81 := ![23,53,1,2,3,4,5,6,7,8,19,11,12,13,14]

def test602 : PaidTree.Plan ledger 15 :=
  (.endCut face5)

theorem node602 : Proves ledger selector602 :=
  PaidTree.accepted (P := test602) (by decide +kernel)

def selector603 : Fin 15 → Fin 81 := ![23,50,1,53,3,4,5,6,7,8,19,11,12,13,14]

def test603 : PaidTree.Plan ledger 15 :=
  (.endCut face148)

theorem node603 : Proves ledger selector603 :=
  PaidTree.accepted (P := test603) (by decide +kernel)

def selector604 : Fin 15 → Fin 81 := ![23,50,53,2,3,4,5,6,7,8,19,11,12,13,14]

def test604 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node604 : Proves ledger selector604 :=
  PaidTree.accepted (P := test604) (by decide +kernel)

def selector605 : Fin 15 → Fin 81 := ![23,50,1,2,3,4,5,6,53,8,19,11,12,13,14]

def test605 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node605 : Proves ledger selector605 :=
  PaidTree.accepted (P := test605) (by decide +kernel)

def selector606 : Fin 15 → Fin 81 := ![23,50,1,2,3,4,53,6,7,8,19,11,12,13,14]

def test606 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node606 : Proves ledger selector606 :=
  PaidTree.accepted (P := test606) (by decide +kernel)

def selector607 : Fin 15 → Fin 81 := ![23,50,1,2,3,4,5,6,7,8,19,11,12,13,14]

theorem node607 : Proves ledger selector607 := by
  refine divide (g := {4,1,3,2,8,6}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 53) node601 (by decide +kernel)
  · exact take_child (i := 1) (t := 53) node602 (by decide +kernel)
  · exact take_child (i := 3) (t := 53) node603 (by decide +kernel)
  · exact take_child (i := 2) (t := 53) node604 (by decide +kernel)
  · exact take_child (i := 8) (t := 53) node605 (by decide +kernel)
  · exact take_child (i := 6) (t := 53) node606 (by decide +kernel)

def selector608 : Fin 15 → Fin 81 := ![15,50,23,2,3,4,5,6,7,8,19,11,12,13,14]

def test608 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node608 : Proves ledger selector608 :=
  PaidTree.accepted (P := test608) (by decide +kernel)

def selector609 : Fin 15 → Fin 81 := ![15,50,1,2,3,4,23,6,7,8,19,11,12,13,14]

def test609 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node609 : Proves ledger selector609 :=
  PaidTree.accepted (P := test609) (by decide +kernel)

def selector610 : Fin 15 → Fin 81 := ![15,50,1,2,3,4,5,6,7,8,19,11,12,13,14]

theorem node610 : Proves ledger selector610 := by
  refine divide (g := {4,3,5,0,2,6}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 23) node592 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node593 (by decide +kernel)
  · exact take_child (i := 5) (t := 23) node600 (by decide +kernel)
  · exact take_child (i := 0) (t := 23) node607 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node608 (by decide +kernel)
  · exact take_child (i := 6) (t := 23) node609 (by decide +kernel)

def selector611 : Fin 15 → Fin 81 := ![15,50,1,2,3,4,5,6,7,8,16,11,12,13,14]

def test611 : PaidTree.Plan ledger 15 :=
  (.fork r38 1 10 (.fork r0 0 8 (.endCut face5) (.proved selector591 node591)) (.proved selector610 node610))

theorem node611 : Proves ledger selector611 :=
  PaidTree.accepted (P := test611) (by decide +kernel)

def selector612 : Fin 15 → Fin 81 := ![15,30,1,2,3,50,5,6,63,8,16,11,12,13,14]

def test612 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node612 : Proves ledger selector612 :=
  PaidTree.accepted (P := test612) (by decide +kernel)

def selector613 : Fin 15 → Fin 81 := ![15,63,1,2,3,53,5,6,7,8,16,11,12,13,14]

def test613 : PaidTree.Plan ledger 15 :=
  (.endCut face231)

theorem node613 : Proves ledger selector613 :=
  PaidTree.accepted (P := test613) (by decide +kernel)

def selector614 : Fin 15 → Fin 81 := ![15,63,1,2,53,50,5,6,7,8,16,11,12,13,14]

def test614 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node614 : Proves ledger selector614 :=
  PaidTree.accepted (P := test614) (by decide +kernel)

def selector615 : Fin 15 → Fin 81 := ![15,63,1,53,3,50,5,6,7,8,16,11,12,13,14]

def test615 : PaidTree.Plan ledger 15 :=
  (.endCut face148)

theorem node615 : Proves ledger selector615 :=
  PaidTree.accepted (P := test615) (by decide +kernel)

def selector616 : Fin 15 → Fin 81 := ![15,63,1,2,3,50,53,6,7,8,16,11,12,13,14]

def test616 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node616 : Proves ledger selector616 :=
  PaidTree.accepted (P := test616) (by decide +kernel)

def selector617 : Fin 15 → Fin 81 := ![15,63,1,2,3,50,5,6,53,8,16,11,12,13,14]

def test617 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node617 : Proves ledger selector617 :=
  PaidTree.accepted (P := test617) (by decide +kernel)

def selector618 : Fin 15 → Fin 81 := ![15,63,53,2,3,50,5,6,7,8,16,11,12,13,14]

def test618 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node618 : Proves ledger selector618 :=
  PaidTree.accepted (P := test618) (by decide +kernel)

def selector619 : Fin 15 → Fin 81 := ![15,63,1,2,3,50,5,6,7,8,16,11,12,13,14]

theorem node619 : Proves ledger selector619 := by
  refine divide (g := {5,4,3,6,8,2}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 53) node613 (by decide +kernel)
  · exact take_child (i := 4) (t := 53) node614 (by decide +kernel)
  · exact take_child (i := 3) (t := 53) node615 (by decide +kernel)
  · exact take_child (i := 6) (t := 53) node616 (by decide +kernel)
  · exact take_child (i := 8) (t := 53) node617 (by decide +kernel)
  · exact take_child (i := 2) (t := 53) node618 (by decide +kernel)

def selector620 : Fin 15 → Fin 81 := ![15,30,1,2,3,63,5,6,31,8,16,11,12,13,14]

def test620 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node620 : Proves ledger selector620 :=
  PaidTree.accepted (P := test620) (by decide +kernel)

def selector621 : Fin 15 → Fin 81 := ![15,31,1,2,3,63,5,6,7,8,16,11,12,13,14]

def test621 : PaidTree.Plan ledger 15 :=
  (.endCut face231)

theorem node621 : Proves ledger selector621 :=
  PaidTree.accepted (P := test621) (by decide +kernel)

def selector622 : Fin 15 → Fin 81 := ![15,30,1,2,31,63,5,6,7,8,16,11,12,13,14]

def test622 : PaidTree.Plan ledger 15 :=
  (.endCut face264)

theorem node622 : Proves ledger selector622 :=
  PaidTree.accepted (P := test622) (by decide +kernel)

def selector623 : Fin 15 → Fin 81 := ![15,30,1,2,3,63,5,6,7,8,16,11,12,13,14]

theorem node623 : Proves ledger selector623 := by
  refine divide (g := {8,1,4}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 31) node620 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node621 (by decide +kernel)
  · exact take_child (i := 4) (t := 31) node622 (by decide +kernel)

def selector624 : Fin 15 → Fin 81 := ![15,30,1,2,3,50,5,6,7,8,16,11,12,13,14]

theorem node624 : Proves ledger selector624 := by
  refine divide (g := {8,1,5}) (t := 63) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 63) node612 (by decide +kernel)
  · exact take_child (i := 1) (t := 63) node619 (by decide +kernel)
  · exact take_child (i := 5) (t := 63) node623 (by decide +kernel)

def selector625 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,5,6,7,8,16,11,12,13,14]

theorem node625 : Proves ledger selector625 := by
  refine divide (g := {8,1,5}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 50) node584 (by decide +kernel)
  · exact take_child (i := 1) (t := 50) node611 (by decide +kernel)
  · exact take_child (i := 5) (t := 50) node624 (by decide +kernel)

def selector626 : Fin 15 → Fin 81 := ![0,51,1,2,3,53,5,6,17,15,76,11,12,13,14]

def test626 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node626 : Proves ledger selector626 :=
  PaidTree.accepted (P := test626) (by decide +kernel)

def selector627 : Fin 15 → Fin 81 := ![0,51,1,53,3,4,5,6,17,15,76,11,12,13,14]

def test627 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node627 : Proves ledger selector627 :=
  PaidTree.accepted (P := test627) (by decide +kernel)

def selector628 : Fin 15 → Fin 81 := ![0,51,1,2,53,4,5,6,17,15,76,11,12,13,14]

def test628 : PaidTree.Plan ledger 15 :=
  (.endCut face239)

theorem node628 : Proves ledger selector628 :=
  PaidTree.accepted (P := test628) (by decide +kernel)

def selector629 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,6,53,15,76,11,12,13,14]

def test629 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node629 : Proves ledger selector629 :=
  PaidTree.accepted (P := test629) (by decide +kernel)

def selector630 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,53,6,17,15,76,11,12,13,14]

def test630 : PaidTree.Plan ledger 15 :=
  (.endCut face241)

theorem node630 : Proves ledger selector630 :=
  PaidTree.accepted (P := test630) (by decide +kernel)

def selector631 : Fin 15 → Fin 81 := ![0,51,53,2,3,4,5,6,17,15,76,11,12,13,14]

def test631 : PaidTree.Plan ledger 15 :=
  (.endCut face242)

theorem node631 : Proves ledger selector631 :=
  PaidTree.accepted (P := test631) (by decide +kernel)

def selector632 : Fin 15 → Fin 81 := ![0,51,1,2,3,4,5,6,17,15,76,11,12,13,14]

theorem node632 : Proves ledger selector632 := by
  refine divide (g := {5,3,4,8,6,2}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 53) node626 (by decide +kernel)
  · exact take_child (i := 3) (t := 53) node627 (by decide +kernel)
  · exact take_child (i := 4) (t := 53) node628 (by decide +kernel)
  · exact take_child (i := 8) (t := 53) node629 (by decide +kernel)
  · exact take_child (i := 6) (t := 53) node630 (by decide +kernel)
  · exact take_child (i := 2) (t := 53) node631 (by decide +kernel)

def selector633 : Fin 15 → Fin 81 := ![0,76,1,2,3,71,5,6,17,15,22,11,12,13,14]

def test633 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node633 : Proves ledger selector633 :=
  PaidTree.accepted (P := test633) (by decide +kernel)

def selector634 : Fin 15 → Fin 81 := ![0,76,1,71,3,4,5,6,17,15,22,11,12,13,14]

def test634 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node634 : Proves ledger selector634 :=
  PaidTree.accepted (P := test634) (by decide +kernel)

def selector635 : Fin 15 → Fin 81 := ![0,76,1,2,71,4,5,6,17,15,22,11,12,13,14]

def test635 : PaidTree.Plan ledger 15 :=
  (.endCut face239)

theorem node635 : Proves ledger selector635 :=
  PaidTree.accepted (P := test635) (by decide +kernel)

def selector636 : Fin 15 → Fin 81 := ![0,76,1,2,3,4,5,6,17,71,22,11,12,13,14]

def test636 : PaidTree.Plan ledger 15 :=
  (.fork r41 4 10 (.endCut face245) (.fork r39 5 1 (.endCut face41) (.endCut face246)))

theorem node636 : Proves ledger selector636 :=
  PaidTree.accepted (P := test636) (by decide +kernel)

def selector637 : Fin 15 → Fin 81 := ![0,76,1,2,3,4,5,6,71,15,22,11,12,13,14]

def test637 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node637 : Proves ledger selector637 :=
  PaidTree.accepted (P := test637) (by decide +kernel)

def selector638 : Fin 15 → Fin 81 := ![0,76,71,2,3,4,5,6,17,15,22,11,12,13,14]

def test638 : PaidTree.Plan ledger 15 :=
  (.fork r42 0 8 (.endCut face248) (.endCut face249))

theorem node638 : Proves ledger selector638 :=
  PaidTree.accepted (P := test638) (by decide +kernel)

def selector639 : Fin 15 → Fin 81 := ![0,76,1,78,3,4,71,6,17,15,22,11,12,13,14]

def test639 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node639 : Proves ledger selector639 :=
  PaidTree.accepted (P := test639) (by decide +kernel)

def selector640 : Fin 15 → Fin 81 := ![0,76,1,2,78,4,71,6,17,15,22,11,12,13,14]

def test640 : PaidTree.Plan ledger 15 :=
  (.endCut face239)

theorem node640 : Proves ledger selector640 :=
  PaidTree.accepted (P := test640) (by decide +kernel)

def selector641 : Fin 15 → Fin 81 := ![0,76,1,2,3,4,71,6,17,78,22,11,12,13,14]

def test641 : PaidTree.Plan ledger 15 :=
  (.fork r43 10 4 (.endCut face250) (.endCut face245))

theorem node641 : Proves ledger selector641 :=
  PaidTree.accepted (P := test641) (by decide +kernel)

def selector642 : Fin 15 → Fin 81 := ![0,76,1,2,3,4,71,6,17,15,78,11,12,13,14]

def test642 : PaidTree.Plan ledger 15 :=
  (.endCut face241)

theorem node642 : Proves ledger selector642 :=
  PaidTree.accepted (P := test642) (by decide +kernel)

def selector643 : Fin 15 → Fin 81 := ![0,76,1,2,3,4,71,6,17,15,22,11,12,13,14]

theorem node643 : Proves ledger selector643 := by
  refine divide (g := {3,4,9,10}) (t := 78) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 78) node639 (by decide +kernel)
  · exact take_child (i := 4) (t := 78) node640 (by decide +kernel)
  · exact take_child (i := 9) (t := 78) node641 (by decide +kernel)
  · exact take_child (i := 10) (t := 78) node642 (by decide +kernel)

def selector644 : Fin 15 → Fin 81 := ![0,76,1,2,3,4,5,6,17,15,22,11,12,13,14]

theorem node644 : Proves ledger selector644 := by
  refine divide (g := {5,3,4,9,8,2,6}) (t := 71) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 71) node633 (by decide +kernel)
  · exact take_child (i := 3) (t := 71) node634 (by decide +kernel)
  · exact take_child (i := 4) (t := 71) node635 (by decide +kernel)
  · exact take_child (i := 9) (t := 71) node636 (by decide +kernel)
  · exact take_child (i := 8) (t := 71) node637 (by decide +kernel)
  · exact take_child (i := 2) (t := 71) node638 (by decide +kernel)
  · exact take_child (i := 6) (t := 71) node643 (by decide +kernel)

def selector645 : Fin 15 → Fin 81 := ![0,31,1,40,3,4,22,6,7,15,16,11,12,13,14]

def test645 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node645 : Proves ledger selector645 :=
  PaidTree.accepted (P := test645) (by decide +kernel)

def selector646 : Fin 15 → Fin 81 := ![0,31,1,2,3,40,22,6,7,15,16,11,12,13,14]

def test646 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node646 : Proves ledger selector646 :=
  PaidTree.accepted (P := test646) (by decide +kernel)

def selector647 : Fin 15 → Fin 81 := ![0,31,1,2,3,4,22,6,40,15,16,11,12,13,14]

def test647 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node647 : Proves ledger selector647 :=
  PaidTree.accepted (P := test647) (by decide +kernel)

def selector648 : Fin 15 → Fin 81 := ![40,31,1,2,3,79,22,6,7,15,16,11,12,13,14]

def test648 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node648 : Proves ledger selector648 :=
  PaidTree.accepted (P := test648) (by decide +kernel)

def selector649 : Fin 15 → Fin 81 := ![40,31,1,79,3,4,22,6,7,15,16,11,12,13,14]

def test649 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node649 : Proves ledger selector649 :=
  PaidTree.accepted (P := test649) (by decide +kernel)

def selector650 : Fin 15 → Fin 81 := ![40,31,1,2,3,4,22,6,7,79,16,11,12,13,14]

def test650 : PaidTree.Plan ledger 15 :=
  (.endCut face253)

theorem node650 : Proves ledger selector650 :=
  PaidTree.accepted (P := test650) (by decide +kernel)

def selector651 : Fin 15 → Fin 81 := ![40,31,1,2,79,70,22,6,7,15,16,11,12,13,14]

def test651 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node651 : Proves ledger selector651 :=
  PaidTree.accepted (P := test651) (by decide +kernel)

def selector652 : Fin 15 → Fin 81 := ![40,31,1,70,79,4,22,6,7,15,16,11,12,13,14]

def test652 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node652 : Proves ledger selector652 :=
  PaidTree.accepted (P := test652) (by decide +kernel)

def selector653 : Fin 15 → Fin 81 := ![40,70,1,2,79,4,22,6,7,15,16,11,12,13,14]

def test653 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node653 : Proves ledger selector653 :=
  PaidTree.accepted (P := test653) (by decide +kernel)

def selector654 : Fin 15 → Fin 81 := ![40,31,70,2,79,4,22,6,7,15,16,11,12,13,14]

def test654 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node654 : Proves ledger selector654 :=
  PaidTree.accepted (P := test654) (by decide +kernel)

def selector655 : Fin 15 → Fin 81 := ![40,31,1,2,79,4,22,6,70,15,16,11,12,13,14]

def test655 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node655 : Proves ledger selector655 :=
  PaidTree.accepted (P := test655) (by decide +kernel)

def selector656 : Fin 15 → Fin 81 := ![40,31,1,2,79,4,70,6,7,15,16,11,12,13,14]

def test656 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node656 : Proves ledger selector656 :=
  PaidTree.accepted (P := test656) (by decide +kernel)

def selector657 : Fin 15 → Fin 81 := ![40,31,1,2,79,4,22,6,7,15,16,11,12,13,14]

theorem node657 : Proves ledger selector657 := by
  refine divide (g := {5,3,1,2,8,6}) (t := 70) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 70) node651 (by decide +kernel)
  · exact take_child (i := 3) (t := 70) node652 (by decide +kernel)
  · exact take_child (i := 1) (t := 70) node653 (by decide +kernel)
  · exact take_child (i := 2) (t := 70) node654 (by decide +kernel)
  · exact take_child (i := 8) (t := 70) node655 (by decide +kernel)
  · exact take_child (i := 6) (t := 70) node656 (by decide +kernel)

def selector658 : Fin 15 → Fin 81 := ![40,31,1,2,3,4,22,6,79,15,16,11,12,13,14]

def test658 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node658 : Proves ledger selector658 :=
  PaidTree.accepted (P := test658) (by decide +kernel)

def selector659 : Fin 15 → Fin 81 := ![40,31,1,2,3,4,79,6,7,15,16,11,12,13,14]

def test659 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node659 : Proves ledger selector659 :=
  PaidTree.accepted (P := test659) (by decide +kernel)

def selector660 : Fin 15 → Fin 81 := ![40,79,1,2,3,70,22,6,7,15,16,11,12,13,14]

def test660 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node660 : Proves ledger selector660 :=
  PaidTree.accepted (P := test660) (by decide +kernel)

def selector661 : Fin 15 → Fin 81 := ![40,79,1,2,3,4,22,6,7,70,16,11,12,13,14]

def test661 : PaidTree.Plan ledger 15 :=
  (.endCut face253)

theorem node661 : Proves ledger selector661 :=
  PaidTree.accepted (P := test661) (by decide +kernel)

def selector662 : Fin 15 → Fin 81 := ![40,79,1,2,70,4,22,6,7,15,16,11,12,13,14]

def test662 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node662 : Proves ledger selector662 :=
  PaidTree.accepted (P := test662) (by decide +kernel)

def selector663 : Fin 15 → Fin 81 := ![40,79,1,70,3,4,22,6,7,15,16,11,12,13,14]

def test663 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node663 : Proves ledger selector663 :=
  PaidTree.accepted (P := test663) (by decide +kernel)

def selector664 : Fin 15 → Fin 81 := ![40,79,1,2,3,4,22,6,70,15,16,11,12,13,14]

def test664 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node664 : Proves ledger selector664 :=
  PaidTree.accepted (P := test664) (by decide +kernel)

def selector665 : Fin 15 → Fin 81 := ![40,79,1,2,3,4,70,6,7,15,16,11,12,13,14]

def test665 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node665 : Proves ledger selector665 :=
  PaidTree.accepted (P := test665) (by decide +kernel)

def selector666 : Fin 15 → Fin 81 := ![40,79,70,2,3,4,22,6,7,15,16,11,12,13,14]

def test666 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node666 : Proves ledger selector666 :=
  PaidTree.accepted (P := test666) (by decide +kernel)

def selector667 : Fin 15 → Fin 81 := ![40,79,1,2,3,4,22,6,7,15,16,11,12,13,14]

theorem node667 : Proves ledger selector667 := by
  refine divide (g := {5,9,4,3,8,6,2}) (t := 70) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 70) node660 (by decide +kernel)
  · exact take_child (i := 9) (t := 70) node661 (by decide +kernel)
  · exact take_child (i := 4) (t := 70) node662 (by decide +kernel)
  · exact take_child (i := 3) (t := 70) node663 (by decide +kernel)
  · exact take_child (i := 8) (t := 70) node664 (by decide +kernel)
  · exact take_child (i := 6) (t := 70) node665 (by decide +kernel)
  · exact take_child (i := 2) (t := 70) node666 (by decide +kernel)

def selector668 : Fin 15 → Fin 81 := ![40,31,79,2,3,4,22,6,7,15,16,11,12,13,14]

def test668 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node668 : Proves ledger selector668 :=
  PaidTree.accepted (P := test668) (by decide +kernel)

def selector669 : Fin 15 → Fin 81 := ![40,31,1,2,3,4,22,6,7,15,16,11,12,13,14]

theorem node669 : Proves ledger selector669 := by
  refine divide (g := {5,3,9,4,8,6,1,2}) (t := 79) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 79) node648 (by decide +kernel)
  · exact take_child (i := 3) (t := 79) node649 (by decide +kernel)
  · exact take_child (i := 9) (t := 79) node650 (by decide +kernel)
  · exact take_child (i := 4) (t := 79) node657 (by decide +kernel)
  · exact take_child (i := 8) (t := 79) node658 (by decide +kernel)
  · exact take_child (i := 6) (t := 79) node659 (by decide +kernel)
  · exact take_child (i := 1) (t := 79) node667 (by decide +kernel)
  · exact take_child (i := 2) (t := 79) node668 (by decide +kernel)

def selector670 : Fin 15 → Fin 81 := ![0,31,1,2,3,4,40,6,7,15,16,11,12,13,14]

def test670 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node670 : Proves ledger selector670 :=
  PaidTree.accepted (P := test670) (by decide +kernel)

def selector671 : Fin 15 → Fin 81 := ![0,78,1,24,3,4,22,6,7,40,16,11,12,13,14]

def test671 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node671 : Proves ledger selector671 :=
  PaidTree.accepted (P := test671) (by decide +kernel)

def selector672 : Fin 15 → Fin 81 := ![0,78,1,2,3,24,22,6,7,40,16,11,12,13,14]

def test672 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node672 : Proves ledger selector672 :=
  PaidTree.accepted (P := test672) (by decide +kernel)

def selector673 : Fin 15 → Fin 81 := ![24,78,1,2,3,4,22,6,7,40,16,11,12,13,14]

def test673 : PaidTree.Plan ledger 15 :=
  (.endCut face253)

theorem node673 : Proves ledger selector673 :=
  PaidTree.accepted (P := test673) (by decide +kernel)

def selector674 : Fin 15 → Fin 81 := ![0,78,1,2,3,4,22,6,7,40,24,11,12,13,14]

def test674 : PaidTree.Plan ledger 15 :=
  (.endCut face243)

theorem node674 : Proves ledger selector674 :=
  PaidTree.accepted (P := test674) (by decide +kernel)

def selector675 : Fin 15 → Fin 81 := ![0,78,1,2,3,4,22,6,24,40,16,11,12,13,14]

def test675 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node675 : Proves ledger selector675 :=
  PaidTree.accepted (P := test675) (by decide +kernel)

def selector676 : Fin 15 → Fin 81 := ![0,78,1,2,3,4,22,24,7,40,16,11,12,13,14]

def test676 : PaidTree.Plan ledger 15 :=
  (.endCut face33)

theorem node676 : Proves ledger selector676 :=
  PaidTree.accepted (P := test676) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
