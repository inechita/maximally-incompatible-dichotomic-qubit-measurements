import QubitMeasurements.Seven.TenA10PlainBridge

/-!
# Reusing a common terminal and merge

A projection to the larger terminal support need only reproduce each
bank index. Distinct positions can coincide and no coefficient is divided.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

variable {n d N : ℕ} {A : Data N} {r s q : Fin n → Fin N}

theorem thin {l : List (Row 7)} {p : Fin d → Fin N}
    (ht : Thirteen.Loss.Test (select A p) l)
    (f : Fin n → Fin d) (hf : ∀ i, r i = p (f i)) : Proves A r := by
  apply Thirteen.Loss.terminal (l := l)
  refine ⟨ht.1, ?_⟩
  intro i
  simpa only [Thirteen.NineGroups.price, Thirteen.NineGroups.crossEntry, select,
    Function.comp_apply, hf i] using ht.2 (f i)

def PairEq (B : Data N) (u v t : Fin N) : Prop :=
  B.mass t = B.mass u + B.mass v ∧
  ∀ a b, B.form t a b = B.form u a b + B.form v a b

theorem by_pair {u v t : Fin N} (i j : Fin n) (hm : PairEq A u v t)
    (hl : Proves A s) (hr : Proves A q)
    (ok : i ≠ j ∧ r i = u ∧ r j = v ∧
      (∀ k, Function.update r i t k = s k) ∧
      (∀ k, Function.update r j t k = q k)) : Proves A r := by
  obtain ⟨hij,hi,hj,ha,hb⟩ := ok
  have hne : i ∉ ({j} : Finset (Fin n)) := by simpa using hij
  have hp : Merge A r {i,j} t := by
    refine ⟨⟨i, by simp⟩, ?_, ?_⟩
    · rw [Finset.sum_insert hne, Finset.sum_singleton, hi, hj]
      exact hm.1
    · intro a b
      rw [Finset.sum_insert hne, Finset.sum_singleton, hi, hj]
      exact hm.2 a b
  apply divide hp
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · rw [funext ha]
    exact hl
  · rw [funext hb]
    exact hr

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
