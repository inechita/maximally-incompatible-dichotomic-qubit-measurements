import QubitMeasurements.Seven.TenA10FastBridge

/-!
# Sharing payments in a binary cone subdivision

A terminal contains an audited cut on bank indices. It accepts every
selector taking values there, even with repeated entries. An internal
node checks its two distinct slots against an exact sum, then visits
both choices of a minimum. Already proved subtrees can be substituted
only after checking the complete selector in its original order.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.PaidTree

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
variable {N n d : ℕ} {A : Data N}

def bits : List (Fin N) → ℕ
  | [] => 0
  | i :: is => 2 ^ i.val ||| bits is

theorem member {i : Fin N} {l : List (Fin N)}
    (h : (bits l).testBit i.val = true) : i ∈ l := by
  induction l with
  | nil => simp [bits] at h
  | cons j js ih =>
    rw [bits, Nat.testBit_or, Nat.testBit_two_pow] at h
    rw [Bool.or_eq_true] at h
    rcases h with h|h
    · exact List.mem_cons.mpr (.inl (Fin.ext (of_decide_eq_true h)).symm)
    · exact List.mem_cons.mpr (.inr (ih h))

structure Ticket (B : Data N) where
  mask : ℕ
  sound : ∀ {k : ℕ} (r : Fin k → Fin N),
    (∀ j, mask.testBit (r j).val = true) → Proves B r

def ticket {p : Fin d → Fin N} {l : List (Row 7)}
    (h : Thirteen.Loss.Test (select A p) l) : Ticket A where
  mask := bits ((List.finRange d).map p)
  sound := by
    intro k r hr
    have hl (j : Fin k) : ∃ i, r j = p i := by
      have e : r j ∈ (List.finRange d).map p := member (hr j)
      obtain ⟨i,_,hi⟩ := List.mem_map.mp e
      exact ⟨i,hi.symm⟩
    choose f hf using hl
    exact A10Plain.thin h f hf

structure Rule (B : Data N) where
  a : Fin N
  b : Fin N
  c : Fin N
  sum : A10Plain.PairEq B a b c

inductive Plan (B : Data N) (k : ℕ) where
  | endCut (t : Ticket B)
  | fork (e : Rule B) (i j : Fin k) (lo hi : Plan B k)
  | proved (s : Fin k → Fin N) (hs : Proves B s)

def run : Plan A n → (Fin n → Fin N) → Bool
  | .endCut t, r => decide (∀ j, t.mask.testBit (r j).val = true)
  | .fork e i j lo hi, r =>
      decide (i ≠ j ∧ r i = e.a ∧ r j = e.b) &&
        (run lo (Function.update r i e.c) && run hi (Function.update r j e.c))
  | .proved s _, r => decide (∀ i, r i = s i)

theorem accepted {P : Plan A n} {r : Fin n → Fin N}
    (h : run P r = true) : Proves A r := by
  induction P generalizing r with
  | endCut t =>
    rw [run] at h
    exact t.sound r (of_decide_eq_true h)
  | fork e i j lo hi ih₁ ih₂ =>
    rw [run] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨ok,hl,hr⟩ := h
    obtain ⟨hne,ha,hb⟩ := of_decide_eq_true ok
    exact A10Plain.by_pair i j e.sum (ih₁ hl) (ih₂ hr)
      ⟨hne,ha,hb,fun _ => rfl,fun _ => rfl⟩
  | proved s hs =>
    rw [run] at h
    have eq : r = s := funext (of_decide_eq_true h)
    rw [eq]
    exact hs

end QubitSettings.Seven.Census.Deletion.Ten.PaidTree
