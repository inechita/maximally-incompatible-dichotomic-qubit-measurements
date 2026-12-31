import QubitMeasurements.Seven.TenPaidBank

/-! Multiple verified pages can pay the same direction factor. Rewriting
their exact union as a literal bit set makes every later use inexpensive. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.PaidTree
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

variable {N d : ℕ} {A : Data N} {l : List (Row 7)}

structure Certified (B : Data N) (u : List (Row 7)) where
  mask : ℕ
  diag : ∀ i, entry u i i ≤ 100000000
  bound : ∀ i : Fin N, mask.testBit i.val = true →
    0 ≤ B.credit i ∧ 261060000 * (B.mass i : ℤ) ≤
      Thirteen.NineGroups.price B u i + 153680000 * B.credit i

def certify {p : Fin d → Fin N} (h : Thirteen.Loss.Test (select A p) l) :
    Certified A l where
  mask := bits ((List.finRange d).map p)
  diag := h.1
  bound := by
    intro i hi
    have he : i ∈ (List.finRange d).map p := member hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    simpa only [Thirteen.NineGroups.price, Thirteen.NineGroups.crossEntry,
      select, Function.comp_apply] using h.2 j

def union (u v : Certified A l) : Certified A l where
  mask := u.mask ||| v.mask
  diag := u.diag
  bound := by
    intro i h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (u.bound i) (v.bound i)

def finishCover (u : Certified A l) (m : ℕ) (he : u.mask = m) : Ticket A where
  mask := m
  sound := by
    intro k r h
    apply Thirteen.Loss.terminal (l := l)
    refine ⟨u.diag, ?_⟩
    intro i
    have hm : u.mask.testBit (r i).val = true := by rw [he]; exact h i
    simpa only [Thirteen.NineGroups.price, Thirteen.NineGroups.crossEntry,
      select, Function.comp_apply] using u.bound (r i) hm

end QubitSettings.Seven.Census.Deletion.Ten.PaidTree
