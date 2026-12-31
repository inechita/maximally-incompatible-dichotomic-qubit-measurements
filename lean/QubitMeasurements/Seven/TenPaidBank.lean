import QubitMeasurements.Seven.TenPaidTree

/-! Independent payments on short pages of a common bank.
The page lookup is total. Its choice of index cannot invalidate payment.
All uses of a selected form are checked separately in the tree. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.PaidTree
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

structure Cell where
  form : Fin 7 → Fin 7 → ℤ
  mass : ℕ
  credit : ℤ
  payment : Payment

def Cell.safe (u : Cell) : Prop :=
  0 < u.payment.den ∧
    (∀ i j, i ≠ j → entry u.payment.rows i j = u.payment.den * u.form i j) ∧
    3 * (∑ i, entry u.payment.rows i i) ≤
      u.payment.den * (9 * (u.mass : ℤ) - u.credit)

instance (u : Cell) : Decidable u.safe := by unfold Cell.safe; infer_instance

structure Bank where
  get : ℕ → Cell
  safe : ∀ i, (get i).safe

namespace Bank

def page {d : ℕ} (start : ℕ) (f : Fin (d+1) → Cell)
    (h : ∀ i, (f i).safe) : Bank where
  get i := f (Fin.ofNat (d+1) (i-start))
  safe _ := h _

def join (atIndex : ℕ) (left right : Bank) : Bank where
  get i := if i < atIndex then left.get i else right.get i
  safe i := by
    split
    · exact left.safe i
    · exact right.safe i

def data (a : Bank) (N : ℕ) : Data N :=
  ⟨fun i => (a.get i.val).form, fun i => (a.get i.val).mass,
    fun i => (a.get i.val).credit⟩

theorem payable (a : Bank) (N : ℕ) : Payable (a.data N) := by
  intro i
  refine ⟨(a.get i.val).payment, ?_⟩
  simpa only [Valid, Finset.sum_singleton, sub_zero, data, Cell.safe]
    using a.safe i.val

end Bank
end QubitSettings.Seven.Census.Deletion.Ten.PaidTree
