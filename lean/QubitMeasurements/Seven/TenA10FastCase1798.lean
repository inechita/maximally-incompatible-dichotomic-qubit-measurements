import QubitMeasurements.Seven.TenA10FastTree1798Part03

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem ready1798_0 : Bounded source1798 ((Finset.univ : Finset (Fin 12)).erase 0) := by
  refine transfer (C := {1,6}) (D := {2,5}) (by decide) (by decide)
    (by decide) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact face1798D
  · exact face1798C

theorem ready1798_4 : Bounded source1798 ((Finset.univ : Finset (Fin 12)).erase 4) := by
  refine transfer (C := {1,6}) (D := {2,5}) (by decide) (by decide)
    (by decide) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact face1798B
  · exact pooledFace1798A

theorem ready1798 : Bounded source1798 (Finset.univ : Finset (Fin 12)) := by
  refine transfer (C := {0,4}) (D := {2,3}) (by decide) (by decide)
    (by decide) (by decide +kernel) ?_
  intro j hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact ready1798_0
  · exact ready1798_4

theorem strict1798 : Nine.Canonical (· < benchmark) 4503677005203487 :=
  canonical reads1798 ready1798 key1798 binding1798

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
