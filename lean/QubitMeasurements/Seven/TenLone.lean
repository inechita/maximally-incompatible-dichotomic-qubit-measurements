import QubitMeasurements.Seven.TenPair
import QubitMeasurements.Seven.TenMorePages

/-! The exceptional row is sent to zero by a signed permutation.
The same test includes the case where the aligned pair never occurs. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Motion

set_option maxHeartbeats 4000000

def isolated : List ℕ := [1915419, 6443282645, 6622806607, 7526679783, 7549767239, 34363036703, 274895344091, 549772927719, 1099515432219, 17592186974807, 562949970412775, 867505878289744919]

theorem isolated_bound {k : ℕ} (hk : k ∈ isolated) : Nine.Canonical (· < R 7) k := by
  simp only [isolated,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- ID 1
    exact switched (S := {32, 33, 35, 36, 41, 43, 44, 45, 48, 50, 51, 52}) ((Equiv.swap 1 1).trans (Equiv.swap 0 0))
      (Slack.word 32) (by decide +kernel) (by decide +kernel)
  · -- ID 10
    exact switched (S := {0, 32, 34, 36, 38, 39, 44, 45, 47, 50, 51, 63}) ((Equiv.swap 1 1).trans (Equiv.swap 0 0))
      (Slack.word 32) (by decide +kernel) (by decide +kernel)
  · -- ID 21
    exact switched (S := {0, 32, 33, 34, 35, 38, 41, 54, 55, 57, 59, 63}) ((Equiv.swap 1 1).trans (Equiv.swap 0 0))
      (Slack.word 32) (by decide +kernel) (by decide +kernel)
  · -- ID 31
    exact switched (S := {0, 32, 33, 34, 37, 38, 39, 42, 53, 55, 62, 63}) ((Equiv.swap 1 1).trans (Equiv.swap 0 0))
      (Slack.word 32) (by decide +kernel) (by decide +kernel)
  · -- ID 33
    exact switched (S := {0, 32, 33, 34, 38, 41, 42, 43, 46, 57, 62, 63}) ((Equiv.swap 1 1).trans (Equiv.swap 0 0))
      (Slack.word 32) (by decide +kernel) (by decide +kernel)
  · -- ID 190
    exact switched (S := {0, 32, 33, 34, 35, 39, 41, 45, 47, 50, 54, 55}) ((Equiv.swap 1 1).trans (Equiv.swap 0 0))
      (Slack.word 35) (by decide +kernel) (by decide +kernel)
  · -- ID 407
    exact switched (S := {0, 32, 33, 34, 37, 38, 39, 42, 46, 53, 55, 62}) ((Equiv.swap 1 1).trans (Equiv.swap 0 0))
      (Slack.word 38) (by decide +kernel) (by decide +kernel)
  · -- ID 479
    exact switched (S := {0, 32, 33, 34, 37, 38, 39, 42, 46, 53, 55, 63}) ((Equiv.swap 1 1).trans (Equiv.swap 0 0))
      (Slack.word 39) (by decide +kernel) (by decide +kernel)
  · -- ID 548
    exact switched (S := {0, 32, 34, 35, 40, 41, 43, 44, 57, 59, 60, 61}) ((Equiv.swap 1 1).trans (Equiv.swap 0 0))
      (Slack.word 40) (by decide +kernel) (by decide +kernel)
  · -- ID 917
    exact switched (S := {0, 32, 33, 37, 40, 42, 44, 45, 46, 61, 62, 63}) ((Equiv.swap 1 1).trans (Equiv.swap 0 0))
      (Slack.word 44) (by decide +kernel) (by decide +kernel)
  · -- ID 1469
    exact switched (S := {0, 32, 33, 41, 48, 49, 51, 52, 54, 55, 59, 63}) ((Equiv.swap 1 1).trans (Equiv.swap 0 0))
      (Slack.word 49) (by decide +kernel) (by decide +kernel)
  · -- ID 2935
    exact switched (S := {0, 32, 33, 34, 42, 49, 50, 53, 55, 58, 62, 63}) ((Equiv.swap 1 4).trans (Equiv.swap 0 0))
      (Slack.word 32) (by decide +kernel) (by decide +kernel)

def pending : List ℕ := Auxiliary.remaining.filter fun k => decide (k ∉ isolated)

theorem mem_pending (k : ℕ) :
    k ∈ pending ↔ k ∈ Auxiliary.remaining ∧ k ∉ isolated := by
  simp [pending]

theorem pending_distinct : pending.Nodup :=
  Auxiliary.remaining_distinct.sublist List.filter_sublist

set_option maxRecDepth 65536 in
set_option maxHeartbeats 40000000 in
theorem pending_length : pending.length = 167 := by decide +kernel

theorem pending_count : pending.toFinset.card = 167 := by
  rw [List.toFinset_card_of_nodup pending_distinct,pending_length]

end QubitSettings.Seven.Census.Deletion.Ten.Motion
