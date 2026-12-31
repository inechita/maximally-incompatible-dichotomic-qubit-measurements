import QubitMeasurements.Seven.TenJoint720Ops03

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector463 : Fin 15 → Fin 191 := ![0,1,2,45,79,15,52,7,75,9,10,11,12,98,55]

theorem node463 : Proves ledger selector463 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node458 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node459 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node460 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node461 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node462 (by decide +kernel)

def selector464 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,52,45,75,9,10,11,12,98,55]

def test464 : PaidTree.Plan ledger 15 :=
  (.endCut face315)

theorem node464 : Proves ledger selector464 :=
  PaidTree.accepted (P := test464) (by decide +kernel)

def selector465 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,52,7,75,9,10,11,12,98,55]

theorem node465 : Proves ledger selector465 := by
  refine divide (g := {0,2,9,3,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node455 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node456 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node457 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node463 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node464 (by decide +kernel)

def selector466 : Fin 15 → Fin 191 := ![117,126,2,43,79,15,51,7,75,9,10,52,90,98,55]

def test466 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node466 : Proves ledger selector466 :=
  PaidTree.accepted (P := test466) (by decide +kernel)

def selector467 : Fin 15 → Fin 191 := ![0,126,117,43,79,15,51,7,75,9,10,52,90,98,55]

def test467 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node467 : Proves ledger selector467 :=
  PaidTree.accepted (P := test467) (by decide +kernel)

def selector468 : Fin 15 → Fin 191 := ![0,126,2,43,79,15,51,7,75,117,10,52,90,98,55]

def test468 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node468 : Proves ledger selector468 :=
  PaidTree.accepted (P := test468) (by decide +kernel)

def selector469 : Fin 15 → Fin 191 := ![0,126,2,43,117,15,51,7,75,9,10,52,90,98,55]

def test469 : PaidTree.Plan ledger 15 :=
  (.endCut face267)

theorem node469 : Proves ledger selector469 :=
  PaidTree.accepted (P := test469) (by decide +kernel)

def selector470 : Fin 15 → Fin 191 := ![0,126,2,43,79,15,51,117,75,9,10,52,90,98,55]

def test470 : PaidTree.Plan ledger 15 :=
  (.endCut face292)

theorem node470 : Proves ledger selector470 :=
  PaidTree.accepted (P := test470) (by decide +kernel)

def selector471 : Fin 15 → Fin 191 := ![16,126,2,117,79,15,51,7,75,9,10,52,90,98,55]

def test471 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node471 : Proves ledger selector471 :=
  PaidTree.accepted (P := test471) (by decide +kernel)

def selector472 : Fin 15 → Fin 191 := ![0,126,16,117,79,15,51,7,75,9,10,52,90,98,55]

def test472 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node472 : Proves ledger selector472 :=
  PaidTree.accepted (P := test472) (by decide +kernel)

def selector473 : Fin 15 → Fin 191 := ![0,126,2,117,79,15,51,7,75,16,10,52,90,98,55]

def test473 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node473 : Proves ledger selector473 :=
  PaidTree.accepted (P := test473) (by decide +kernel)

def selector474 : Fin 15 → Fin 191 := ![0,126,2,117,79,16,51,7,75,9,10,52,90,98,55]

def test474 : PaidTree.Plan ledger 15 :=
  (.endCut face663)

theorem node474 : Proves ledger selector474 :=
  PaidTree.accepted (P := test474) (by decide +kernel)

def selector475 : Fin 15 → Fin 191 := ![0,126,2,117,79,15,51,16,75,9,10,52,90,98,55]

def test475 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node475 : Proves ledger selector475 :=
  PaidTree.accepted (P := test475) (by decide +kernel)

def selector476 : Fin 15 → Fin 191 := ![0,126,2,117,79,15,51,7,75,9,10,52,90,98,55]

theorem node476 : Proves ledger selector476 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node471 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node472 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node473 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node474 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node475 (by decide +kernel)

def selector477 : Fin 15 → Fin 191 := ![0,126,2,43,79,15,51,7,75,9,10,52,90,98,55]

theorem node477 : Proves ledger selector477 := by
  refine divide (g := {0,2,9,4,7,3}) (t := 117) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 117) node466 (by decide +kernel)
  · exact take_child (i := 2) (t := 117) node467 (by decide +kernel)
  · exact take_child (i := 9) (t := 117) node468 (by decide +kernel)
  · exact take_child (i := 4) (t := 117) node469 (by decide +kernel)
  · exact take_child (i := 7) (t := 117) node470 (by decide +kernel)
  · exact take_child (i := 3) (t := 117) node476 (by decide +kernel)

def selector478 : Fin 15 → Fin 191 := ![45,126,2,43,79,15,114,7,75,9,10,52,51,98,55]

def test478 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node478 : Proves ledger selector478 :=
  PaidTree.accepted (P := test478) (by decide +kernel)

def selector479 : Fin 15 → Fin 191 := ![0,126,45,43,79,15,114,7,75,9,10,52,51,98,55]

def test479 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node479 : Proves ledger selector479 :=
  PaidTree.accepted (P := test479) (by decide +kernel)

def selector480 : Fin 15 → Fin 191 := ![0,126,2,43,79,15,114,7,75,45,10,52,51,98,55]

def test480 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node480 : Proves ledger selector480 :=
  PaidTree.accepted (P := test480) (by decide +kernel)

def selector481 : Fin 15 → Fin 191 := ![16,126,2,45,79,15,114,7,75,9,10,52,51,98,55]

def test481 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node481 : Proves ledger selector481 :=
  PaidTree.accepted (P := test481) (by decide +kernel)

def selector482 : Fin 15 → Fin 191 := ![0,126,16,45,79,15,114,7,75,9,10,52,51,98,55]

def test482 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node482 : Proves ledger selector482 :=
  PaidTree.accepted (P := test482) (by decide +kernel)

def selector483 : Fin 15 → Fin 191 := ![0,126,2,45,79,15,114,7,75,16,10,52,51,98,55]

def test483 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node483 : Proves ledger selector483 :=
  PaidTree.accepted (P := test483) (by decide +kernel)

def selector484 : Fin 15 → Fin 191 := ![0,126,2,45,79,16,114,7,75,9,10,52,51,98,55]

def test484 : PaidTree.Plan ledger 15 :=
  (.endCut face663)

theorem node484 : Proves ledger selector484 :=
  PaidTree.accepted (P := test484) (by decide +kernel)

def selector485 : Fin 15 → Fin 191 := ![0,126,2,45,79,15,114,16,75,9,10,52,51,98,55]

def test485 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node485 : Proves ledger selector485 :=
  PaidTree.accepted (P := test485) (by decide +kernel)

def selector486 : Fin 15 → Fin 191 := ![0,126,2,45,79,15,114,7,75,9,10,52,51,98,55]

theorem node486 : Proves ledger selector486 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node481 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node482 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node483 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node484 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node485 (by decide +kernel)

def selector487 : Fin 15 → Fin 191 := ![0,126,2,43,79,15,114,45,75,9,10,52,51,98,55]

def test487 : PaidTree.Plan ledger 15 :=
  (.endCut face292)

theorem node487 : Proves ledger selector487 :=
  PaidTree.accepted (P := test487) (by decide +kernel)

def selector488 : Fin 15 → Fin 191 := ![0,126,2,43,79,15,114,7,75,9,10,52,51,98,55]

theorem node488 : Proves ledger selector488 := by
  refine divide (g := {0,2,9,3,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node478 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node479 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node480 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node486 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node487 (by decide +kernel)

def selector489 : Fin 15 → Fin 191 := ![45,126,2,43,79,15,49,7,75,9,10,114,51,98,55]

def test489 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node489 : Proves ledger selector489 :=
  PaidTree.accepted (P := test489) (by decide +kernel)

def selector490 : Fin 15 → Fin 191 := ![0,126,45,43,79,15,49,7,75,9,10,114,51,98,55]

def test490 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node490 : Proves ledger selector490 :=
  PaidTree.accepted (P := test490) (by decide +kernel)

def selector491 : Fin 15 → Fin 191 := ![0,126,2,43,79,15,49,7,75,45,10,114,51,98,55]

def test491 : PaidTree.Plan ledger 15 :=
  (.endCut face688)

theorem node491 : Proves ledger selector491 :=
  PaidTree.accepted (P := test491) (by decide +kernel)

def selector492 : Fin 15 → Fin 191 := ![0,126,2,45,79,15,49,7,75,9,10,114,51,98,55]

def test492 : PaidTree.Plan ledger 15 :=
  (.endCut face329)

theorem node492 : Proves ledger selector492 :=
  PaidTree.accepted (P := test492) (by decide +kernel)

def selector493 : Fin 15 → Fin 191 := ![0,126,2,43,79,15,49,45,75,9,10,114,51,98,55]

def test493 : PaidTree.Plan ledger 15 :=
  (.endCut face270)

theorem node493 : Proves ledger selector493 :=
  PaidTree.accepted (P := test493) (by decide +kernel)

def selector494 : Fin 15 → Fin 191 := ![0,126,2,43,79,15,49,7,75,9,10,114,51,98,55]

theorem node494 : Proves ledger selector494 := by
  refine divide (g := {0,2,9,3,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node489 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node490 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node491 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node492 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node493 (by decide +kernel)

def selector495 : Fin 15 → Fin 191 := ![45,115,2,43,79,15,114,7,75,9,10,52,126,98,55]

def test495 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node495 : Proves ledger selector495 :=
  PaidTree.accepted (P := test495) (by decide +kernel)

def selector496 : Fin 15 → Fin 191 := ![0,115,45,43,79,15,114,7,75,9,10,52,126,98,55]

def test496 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node496 : Proves ledger selector496 :=
  PaidTree.accepted (P := test496) (by decide +kernel)

def selector497 : Fin 15 → Fin 191 := ![0,115,2,43,79,15,114,7,75,45,10,52,126,98,55]

def test497 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node497 : Proves ledger selector497 :=
  PaidTree.accepted (P := test497) (by decide +kernel)

def selector498 : Fin 15 → Fin 191 := ![16,115,2,45,79,15,114,7,75,9,10,52,126,98,55]

def test498 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node498 : Proves ledger selector498 :=
  PaidTree.accepted (P := test498) (by decide +kernel)

def selector499 : Fin 15 → Fin 191 := ![0,115,16,45,79,15,114,7,75,9,10,52,126,98,55]

def test499 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node499 : Proves ledger selector499 :=
  PaidTree.accepted (P := test499) (by decide +kernel)

def selector500 : Fin 15 → Fin 191 := ![0,115,2,45,79,15,114,7,75,16,10,52,126,98,55]

def test500 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node500 : Proves ledger selector500 :=
  PaidTree.accepted (P := test500) (by decide +kernel)

def selector501 : Fin 15 → Fin 191 := ![0,115,2,45,79,16,114,7,75,9,10,52,126,98,55]

def test501 : PaidTree.Plan ledger 15 :=
  (.endCut face663)

theorem node501 : Proves ledger selector501 :=
  PaidTree.accepted (P := test501) (by decide +kernel)

def selector502 : Fin 15 → Fin 191 := ![0,115,2,45,79,15,114,16,75,9,10,52,126,98,55]

def test502 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node502 : Proves ledger selector502 :=
  PaidTree.accepted (P := test502) (by decide +kernel)

def selector503 : Fin 15 → Fin 191 := ![0,115,2,45,79,15,114,7,75,9,10,52,126,98,55]

theorem node503 : Proves ledger selector503 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node498 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node499 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node500 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node501 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node502 (by decide +kernel)

def selector504 : Fin 15 → Fin 191 := ![0,115,2,43,79,15,114,45,75,9,10,52,126,98,55]

def test504 : PaidTree.Plan ledger 15 :=
  (.endCut face292)

theorem node504 : Proves ledger selector504 :=
  PaidTree.accepted (P := test504) (by decide +kernel)

def selector505 : Fin 15 → Fin 191 := ![0,115,2,43,79,15,114,7,75,9,10,52,126,98,55]

theorem node505 : Proves ledger selector505 := by
  refine divide (g := {0,2,9,3,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node495 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node496 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node497 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node503 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node504 (by decide +kernel)

def selector506 : Fin 15 → Fin 191 := ![45,1,2,43,79,15,50,7,75,9,10,52,12,98,55]

def test506 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node506 : Proves ledger selector506 :=
  PaidTree.accepted (P := test506) (by decide +kernel)

def selector507 : Fin 15 → Fin 191 := ![0,1,45,43,79,15,50,7,75,9,10,52,12,98,55]

def test507 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node507 : Proves ledger selector507 :=
  PaidTree.accepted (P := test507) (by decide +kernel)

def selector508 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,50,7,75,45,10,52,12,98,55]

def test508 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node508 : Proves ledger selector508 :=
  PaidTree.accepted (P := test508) (by decide +kernel)

def selector509 : Fin 15 → Fin 191 := ![80,1,2,45,79,15,50,7,75,9,10,52,12,98,55]

def test509 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node509 : Proves ledger selector509 :=
  PaidTree.accepted (P := test509) (by decide +kernel)

def selector510 : Fin 15 → Fin 191 := ![0,1,80,45,79,15,50,7,75,9,10,52,12,98,55]

def test510 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node510 : Proves ledger selector510 :=
  PaidTree.accepted (P := test510) (by decide +kernel)

def selector511 : Fin 15 → Fin 191 := ![0,1,2,45,79,15,50,7,75,80,10,52,12,98,55]

def test511 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node511 : Proves ledger selector511 :=
  PaidTree.accepted (P := test511) (by decide +kernel)

def selector512 : Fin 15 → Fin 191 := ![0,1,2,45,79,80,50,7,75,9,10,52,12,98,55]

def test512 : PaidTree.Plan ledger 15 :=
  (.fork r99 1 3 (.endCut face663) (.endCut face505))

theorem node512 : Proves ledger selector512 :=
  PaidTree.accepted (P := test512) (by decide +kernel)

def selector513 : Fin 15 → Fin 191 := ![0,1,2,45,79,15,50,80,75,9,10,52,12,98,55]

def test513 : PaidTree.Plan ledger 15 :=
  (.endCut face235)

theorem node513 : Proves ledger selector513 :=
  PaidTree.accepted (P := test513) (by decide +kernel)

def selector514 : Fin 15 → Fin 191 := ![0,1,2,45,80,17,50,7,75,9,10,52,12,98,55]

def test514 : PaidTree.Plan ledger 15 :=
  (.endCut face486)

theorem node514 : Proves ledger selector514 :=
  PaidTree.accepted (P := test514) (by decide +kernel)

def selector515 : Fin 15 → Fin 191 := ![0,1,17,45,80,15,50,7,75,9,10,52,12,98,55]

def test515 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node515 : Proves ledger selector515 :=
  PaidTree.accepted (P := test515) (by decide +kernel)

def selector516 : Fin 15 → Fin 191 := ![17,1,2,45,80,15,50,7,75,9,10,52,12,98,55]

def test516 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node516 : Proves ledger selector516 :=
  PaidTree.accepted (P := test516) (by decide +kernel)

def selector517 : Fin 15 → Fin 191 := ![0,1,2,45,80,15,50,7,75,17,10,52,12,98,55]

def test517 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node517 : Proves ledger selector517 :=
  PaidTree.accepted (P := test517) (by decide +kernel)

def selector518 : Fin 15 → Fin 191 := ![0,1,2,45,80,15,50,17,75,9,10,52,12,98,55]

def test518 : PaidTree.Plan ledger 15 :=
  (.endCut face235)

theorem node518 : Proves ledger selector518 :=
  PaidTree.accepted (P := test518) (by decide +kernel)

def selector519 : Fin 15 → Fin 191 := ![0,17,2,45,80,15,50,7,75,9,10,52,12,98,55]

def test519 : PaidTree.Plan ledger 15 :=
  (.endCut face338)

theorem node519 : Proves ledger selector519 :=
  PaidTree.accepted (P := test519) (by decide +kernel)

def selector520 : Fin 15 → Fin 191 := ![0,1,2,45,80,15,50,7,75,9,10,52,12,98,55]

theorem node520 : Proves ledger selector520 := by
  refine divide (g := {5,2,0,9,7,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 17) node514 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node515 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node516 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node517 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node518 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node519 (by decide +kernel)

def selector521 : Fin 15 → Fin 191 := ![16,80,2,45,79,15,126,7,75,9,10,52,90,98,55]

def test521 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node521 : Proves ledger selector521 :=
  PaidTree.accepted (P := test521) (by decide +kernel)

def selector522 : Fin 15 → Fin 191 := ![0,80,16,45,79,15,126,7,75,9,10,52,90,98,55]

def test522 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node522 : Proves ledger selector522 :=
  PaidTree.accepted (P := test522) (by decide +kernel)

def selector523 : Fin 15 → Fin 191 := ![0,80,2,45,79,15,126,7,75,16,10,52,90,98,55]

def test523 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node523 : Proves ledger selector523 :=
  PaidTree.accepted (P := test523) (by decide +kernel)

def selector524 : Fin 15 → Fin 191 := ![0,80,2,45,79,16,126,7,75,9,10,52,90,98,55]

def test524 : PaidTree.Plan ledger 15 :=
  (.endCut face663)

theorem node524 : Proves ledger selector524 :=
  PaidTree.accepted (P := test524) (by decide +kernel)

def selector525 : Fin 15 → Fin 191 := ![0,80,2,45,79,15,126,16,75,9,10,52,90,98,55]

def test525 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node525 : Proves ledger selector525 :=
  PaidTree.accepted (P := test525) (by decide +kernel)

def selector526 : Fin 15 → Fin 191 := ![0,80,2,45,79,15,126,7,75,9,10,52,90,98,55]

theorem node526 : Proves ledger selector526 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node521 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node522 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node523 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node524 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node525 (by decide +kernel)

def selector527 : Fin 15 → Fin 191 := ![16,80,2,45,79,15,115,7,75,9,10,52,126,98,55]

def test527 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node527 : Proves ledger selector527 :=
  PaidTree.accepted (P := test527) (by decide +kernel)

def selector528 : Fin 15 → Fin 191 := ![0,80,16,45,79,15,115,7,75,9,10,52,126,98,55]

def test528 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node528 : Proves ledger selector528 :=
  PaidTree.accepted (P := test528) (by decide +kernel)

def selector529 : Fin 15 → Fin 191 := ![0,80,2,45,79,15,115,7,75,16,10,52,126,98,55]

def test529 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node529 : Proves ledger selector529 :=
  PaidTree.accepted (P := test529) (by decide +kernel)

def selector530 : Fin 15 → Fin 191 := ![0,80,2,45,79,16,115,7,75,9,10,52,126,98,55]

def test530 : PaidTree.Plan ledger 15 :=
  (.endCut face663)

theorem node530 : Proves ledger selector530 :=
  PaidTree.accepted (P := test530) (by decide +kernel)

def selector531 : Fin 15 → Fin 191 := ![0,80,2,45,79,15,115,16,75,9,10,52,126,98,55]

def test531 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node531 : Proves ledger selector531 :=
  PaidTree.accepted (P := test531) (by decide +kernel)

def selector532 : Fin 15 → Fin 191 := ![0,80,2,45,79,15,115,7,75,9,10,52,126,98,55]

theorem node532 : Proves ledger selector532 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node527 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node528 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node529 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node530 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node531 (by decide +kernel)

def selector533 : Fin 15 → Fin 191 := ![0,80,2,45,79,15,50,7,75,9,10,52,12,98,55]

def test533 : PaidTree.Plan ledger 15 :=
  (.fork r103 6 12 (.fork r79 4 12 (.endCut face215) (.proved selector526 node526)) (.fork r104 11 6 (.fork r101 6 14 (.endCut face329) (.endCut face255)) (.proved selector532 node532)))

theorem node533 : Proves ledger selector533 :=
  PaidTree.accepted (P := test533) (by decide +kernel)

def selector534 : Fin 15 → Fin 191 := ![0,1,2,45,79,15,50,7,75,9,10,52,12,98,55]

theorem node534 : Proves ledger selector534 := by
  refine divide (g := {0,2,9,5,7,4,1}) (t := 80) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 80) node509 (by decide +kernel)
  · exact take_child (i := 2) (t := 80) node510 (by decide +kernel)
  · exact take_child (i := 9) (t := 80) node511 (by decide +kernel)
  · exact take_child (i := 5) (t := 80) node512 (by decide +kernel)
  · exact take_child (i := 7) (t := 80) node513 (by decide +kernel)
  · exact take_child (i := 4) (t := 80) node520 (by decide +kernel)
  · exact take_child (i := 1) (t := 80) node533 (by decide +kernel)

def selector535 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,50,45,75,9,10,52,12,98,55]

def test535 : PaidTree.Plan ledger 15 :=
  (.endCut face315)

theorem node535 : Proves ledger selector535 :=
  PaidTree.accepted (P := test535) (by decide +kernel)

def selector536 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,50,7,75,9,10,52,12,98,55]

theorem node536 : Proves ledger selector536 := by
  refine divide (g := {0,2,9,3,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node506 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node507 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node508 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node534 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node535 (by decide +kernel)

def selector537 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,49,7,75,9,10,11,12,18,14]

def test537 : PaidTree.Plan ledger 15 :=
  (.fork r34 6 14 (.proved selector419 node419) (.fork r60 6 13 (.proved selector454 node454) (.fork r28 6 11 (.proved selector465 node465) (.fork r71 1 6 (.fork r103 1 12 (.fork r30 6 12 (.fork r79 4 12 (.endCut face267) (.proved selector477 node477)) (.fork r82 6 11 (.proved selector488 node488) (.proved selector494 node494))) (.fork r82 6 11 (.fork r102 1 11 (.proved selector505 node505) (.fork r101 1 14 (.fork r100 0 14 (.endCut face88) (.endCut face335)) (.fork r81 1 10 (.endCut face335) (.endCut face333)))) (.fork r101 1 14 (.fork r100 0 14 (.endCut face402) (.endCut face335)) (.fork r81 1 10 (.endCut face335) (.endCut face333))))) (.proved selector536 node536)))))

theorem node537 : Proves ledger selector537 :=
  PaidTree.accepted (P := test537) (by decide +kernel)

def selector538 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,48,7,75,9,10,11,12,18,14]

theorem node538 : Proves ledger selector538 := by
  refine divide (g := {0,2,9,7,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node405 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node406 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node407 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node408 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node537 (by decide +kernel)

def selector539 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,48,7,75,9,10,11,12,13,14]

def test539 : PaidTree.Plan ledger 15 :=
  (.fork r70 6 4 (.proved selector404 node404) (.fork r4 0 13 (.endCut face402) (.proved selector538 node538)))

theorem node539 : Proves ledger selector539 :=
  PaidTree.accepted (P := test539) (by decide +kernel)

def selector540 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,48,7,8,9,10,11,12,13,14]

theorem node540 : Proves ledger selector540 := by
  refine divide (g := {0,9,2,3,7,1,6,8}) (t := 75) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 75) node191 (by decide +kernel)
  · exact take_child (i := 9) (t := 75) node192 (by decide +kernel)
  · exact take_child (i := 2) (t := 75) node193 (by decide +kernel)
  · exact take_child (i := 3) (t := 75) node316 (by decide +kernel)
  · exact take_child (i := 7) (t := 75) node317 (by decide +kernel)
  · exact take_child (i := 1) (t := 75) node340 (by decide +kernel)
  · exact take_child (i := 6) (t := 75) node374 (by decide +kernel)
  · exact take_child (i := 8) (t := 75) node539 (by decide +kernel)

def selector541 : Fin 15 → Fin 191 := ![0,1,2,42,112,4,47,7,8,9,10,11,12,13,14]

def test541 : PaidTree.Plan ledger 15 :=
  (.endCut face341)

theorem node541 : Proves ledger selector541 :=
  PaidTree.accepted (P := test541) (by decide +kernel)

def selector542 : Fin 15 → Fin 191 := ![0,1,47,42,112,4,43,7,8,9,10,11,12,13,14]

def test542 : PaidTree.Plan ledger 15 :=
  (.endCut face342)

theorem node542 : Proves ledger selector542 :=
  PaidTree.accepted (P := test542) (by decide +kernel)

def selector543 : Fin 15 → Fin 191 := ![47,1,2,42,112,4,43,7,8,9,10,11,12,13,14]

def test543 : PaidTree.Plan ledger 15 :=
  (.fork r105 4 5 (.endCut face343) (.endCut face344))

theorem node543 : Proves ledger selector543 :=
  PaidTree.accepted (P := test543) (by decide +kernel)

def selector544 : Fin 15 → Fin 191 := ![0,1,2,42,112,4,43,47,8,9,10,11,12,13,14]

def test544 : PaidTree.Plan ledger 15 :=
  (.fork r106 4 1 (.endCut face355) (.endCut face397))

theorem node544 : Proves ledger selector544 :=
  PaidTree.accepted (P := test544) (by decide +kernel)

def selector545 : Fin 15 → Fin 191 := ![0,1,2,42,112,4,43,7,8,47,10,11,12,13,14]

def test545 : PaidTree.Plan ledger 15 :=
  (.endCut face695)

theorem node545 : Proves ledger selector545 :=
  PaidTree.accepted (P := test545) (by decide +kernel)

def selector546 : Fin 15 → Fin 191 := ![0,1,44,42,112,4,43,7,47,9,10,11,12,13,14]

def test546 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node546 : Proves ledger selector546 :=
  PaidTree.accepted (P := test546) (by decide +kernel)

def selector547 : Fin 15 → Fin 191 := ![44,1,2,42,112,4,43,7,47,9,10,11,12,13,14]

def test547 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node547 : Proves ledger selector547 :=
  PaidTree.accepted (P := test547) (by decide +kernel)

def selector548 : Fin 15 → Fin 191 := ![0,1,2,42,112,4,44,7,47,9,10,11,12,13,14]

def test548 : PaidTree.Plan ledger 15 :=
  (.endCut face341)

theorem node548 : Proves ledger selector548 :=
  PaidTree.accepted (P := test548) (by decide +kernel)

def selector549 : Fin 15 → Fin 191 := ![0,1,2,42,112,4,43,44,47,9,10,11,12,13,14]

def test549 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node549 : Proves ledger selector549 :=
  PaidTree.accepted (P := test549) (by decide +kernel)

def selector550 : Fin 15 → Fin 191 := ![0,1,2,42,112,4,43,7,47,9,10,11,12,13,14]

theorem node550 : Proves ledger selector550 := by
  refine divide (g := {2,0,6,7}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 44) node546 (by decide +kernel)
  · exact take_child (i := 0) (t := 44) node547 (by decide +kernel)
  · exact take_child (i := 6) (t := 44) node548 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node549 (by decide +kernel)

def selector551 : Fin 15 → Fin 191 := ![0,47,44,42,112,4,43,7,8,9,10,11,12,13,14]

def test551 : PaidTree.Plan ledger 15 :=
  (.endCut face342)

theorem node551 : Proves ledger selector551 :=
  PaidTree.accepted (P := test551) (by decide +kernel)

def selector552 : Fin 15 → Fin 191 := ![44,47,2,42,112,4,43,7,8,9,10,11,12,13,14]

def test552 : PaidTree.Plan ledger 15 :=
  (.endCut face396)

theorem node552 : Proves ledger selector552 :=
  PaidTree.accepted (P := test552) (by decide +kernel)

def selector553 : Fin 15 → Fin 191 := ![0,47,2,42,112,4,44,7,8,9,10,11,12,13,14]

def test553 : PaidTree.Plan ledger 15 :=
  (.endCut face341)

theorem node553 : Proves ledger selector553 :=
  PaidTree.accepted (P := test553) (by decide +kernel)

def selector554 : Fin 15 → Fin 191 := ![0,47,2,42,112,4,43,44,8,9,10,11,12,13,14]

def test554 : PaidTree.Plan ledger 15 :=
  (.endCut face397)

theorem node554 : Proves ledger selector554 :=
  PaidTree.accepted (P := test554) (by decide +kernel)

def selector555 : Fin 15 → Fin 191 := ![0,47,2,42,112,4,43,7,8,9,10,11,12,13,14]

theorem node555 : Proves ledger selector555 := by
  refine divide (g := {2,0,6,7}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 44) node551 (by decide +kernel)
  · exact take_child (i := 0) (t := 44) node552 (by decide +kernel)
  · exact take_child (i := 6) (t := 44) node553 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node554 (by decide +kernel)

def selector556 : Fin 15 → Fin 191 := ![0,1,2,42,112,4,43,7,8,9,10,11,12,13,14]

theorem node556 : Proves ledger selector556 := by
  refine divide (g := {6,2,0,7,9,8,1}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 47) node541 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node542 (by decide +kernel)
  · exact take_child (i := 0) (t := 47) node543 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node544 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node545 (by decide +kernel)
  · exact take_child (i := 8) (t := 47) node550 (by decide +kernel)
  · exact take_child (i := 1) (t := 47) node555 (by decide +kernel)

def selector557 : Fin 15 → Fin 191 := ![0,1,112,42,15,4,43,7,8,9,10,11,12,13,14]

def test557 : PaidTree.Plan ledger 15 :=
  (.fork r106 2 1 (.endCut face351) (.endCut face352))

theorem node557 : Proves ledger selector557 :=
  PaidTree.accepted (P := test557) (by decide +kernel)

def selector558 : Fin 15 → Fin 191 := ![112,1,2,42,15,4,43,7,8,9,10,11,12,13,14]

def test558 : PaidTree.Plan ledger 15 :=
  (.fork r107 0 8 (.endCut face353) (.endCut face354))

theorem node558 : Proves ledger selector558 :=
  PaidTree.accepted (P := test558) (by decide +kernel)

def selector559 : Fin 15 → Fin 191 := ![0,1,2,42,15,4,43,112,8,9,10,11,12,13,14]

def test559 : PaidTree.Plan ledger 15 :=
  (.fork r107 7 8 (.endCut face355) (.endCut face356))

theorem node559 : Proves ledger selector559 :=
  PaidTree.accepted (P := test559) (by decide +kernel)

def selector560 : Fin 15 → Fin 191 := ![0,1,2,42,15,4,43,7,8,9,10,11,12,13,14]

theorem node560 : Proves ledger selector560 := by
  refine divide (g := {4,2,0,7}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 112) node556 (by decide +kernel)
  · exact take_child (i := 2) (t := 112) node557 (by decide +kernel)
  · exact take_child (i := 0) (t := 112) node558 (by decide +kernel)
  · exact take_child (i := 7) (t := 112) node559 (by decide +kernel)

def selector561 : Fin 15 → Fin 191 := ![49,1,2,48,16,4,5,7,8,9,10,11,12,13,14]

def test561 : PaidTree.Plan ledger 15 :=
  (.fork r17 4 5 (.endCut face402) (.endCut face357))

theorem node561 : Proves ledger selector561 :=
  PaidTree.accepted (P := test561) (by decide +kernel)

def selector562 : Fin 15 → Fin 191 := ![0,1,2,48,16,4,5,7,8,49,10,11,12,13,14]

def test562 : PaidTree.Plan ledger 15 :=
  (.fork r17 4 5 (.endCut face64) (.fork r15 4 13 (.endCut face64) (.fork r11 4 11 (.endCut face64) (.fork r5 4 1 (.endCut face404) (.endCut face371)))))

theorem node562 : Proves ledger selector562 :=
  PaidTree.accepted (P := test562) (by decide +kernel)

def selector563 : Fin 15 → Fin 191 := ![0,1,2,48,16,4,5,49,8,9,10,11,12,13,14]

def test563 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.endCut face65) (.fork r11 4 11 (.endCut face65) (.fork r25 5 4 (.fork r15 4 13 (.endCut face65) (.fork r21 4 11 (.endCut face65) (.fork r19 1 12 (.fork r8 4 12 (.endCut face65) (.fork r9 4 14 (.endCut face65) (.endCut face382))) (.fork r18 1 14 (.fork r9 4 14 (.endCut face65) (.endCut face382)) (.endCut face382))))) (.endCut face65))))

theorem node563 : Proves ledger selector563 :=
  PaidTree.accepted (P := test563) (by decide +kernel)

def selector564 : Fin 15 → Fin 191 := ![0,1,49,48,16,4,5,7,8,9,10,11,12,13,14]

def test564 : PaidTree.Plan ledger 15 :=
  (.fork r11 4 11 (.fork r30 2 12 (.endCut face384) (.fork r28 2 11 (.endCut face384) (.endCut face362))) (.fork r5 4 1 (.fork r30 2 12 (.endCut face384) (.endCut face362)) (.fork r8 4 12 (.endCut face68) (.fork r21 4 11 (.endCut face68) (.fork r15 4 13 (.endCut face68) (.fork r17 4 5 (.endCut face68) (.endCut face388)))))))

theorem node564 : Proves ledger selector564 :=
  PaidTree.accepted (P := test564) (by decide +kernel)

def selector565 : Fin 15 → Fin 191 := ![0,1,2,49,16,4,5,7,8,9,10,11,12,13,14]

def test565 : PaidTree.Plan ledger 15 :=
  (.fork r5 4 1 (.fork r108 3 5 (.endCut face33) (.fork r51 3 13 (.endCut face33) (.endCut face365))) (.fork r11 4 11 (.fork r28 3 11 (.endCut face33) (.endCut face366)) (.fork r8 4 12 (.endCut face366) (.fork r15 4 13 (.endCut face490) (.fork r21 4 11 (.endCut face490) (.fork r9 4 14 (.endCut face490) (.endCut face367)))))))

theorem node565 : Proves ledger selector565 :=
  PaidTree.accepted (P := test565) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
