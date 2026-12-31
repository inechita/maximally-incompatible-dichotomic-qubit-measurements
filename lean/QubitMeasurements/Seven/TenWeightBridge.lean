import QubitMeasurements.Seven.TenWeight1956

/-!
# One book for all least-core choices

In the scarce region, the ordinary coefficients have a zero at the chosen
core minimum. Every block coefficient has a separate image in the book.
Redirect just that unused ordinary slot and keep the remaining positions
fixed. This works for any minimum, including ties.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Weighted

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

variable {n N : ℕ} {B : Data n} {A : Data N} {C D : Finset (Fin n)}
variable {s t : Fin n → Fin N}

structure Common (B : Data n) (C D : Finset (Fin n)) (A : Data N)
    (s t : Fin n → Fin N) : Prop where
  diag : ∀ j a, A.form j a a = 0
  first : ∀ j a b, component A a b (s j) = (60 : ℤ) * component B a b j
  second : ∀ j ∈ D, ∀ a b,
    component A a b (t j) = (60 : ℤ) * packRow C (component B a b) j
  separate : ∀ i ∈ C, ∀ j, j ≠ i → s j ≠ s i
  fresh : ∀ i ∈ C, ∀ j ∈ D, t j ≠ s i

def redirect (s : Fin n → Fin N) (i : Fin n) (u : Fin N) (j : Fin N) : Fin N :=
  if j = s i then u else j

theorem Common.placement (h : Common B C D A s t) {i : Fin n} (hi : i ∈ C)
    (u : Fin N) :
    MapOK B C D Finset.univ i (select A (redirect s i u)) s t 60 60 := by
  refine ⟨by decide, by decide, fun j a => h.diag (redirect s i u j) a, ?_, ?_⟩
  · intro j hj a b
    have hz : redirect s i u (s j) = s j := if_neg (h.separate i hi j (Finset.mem_erase.mp hj).1)
    simpa [component, select, hz] using h.first j a b
  · intro j hj a b
    have hz : redirect s i u (t j) = t j := if_neg (h.fresh i hi j hj)
    simpa [component, select, hz] using h.second j hj a b

theorem common_ready (hb : Body B) (hd : Disjoint C D)
    (hp : Paid B C D Finset.univ) (h : Common B C D A s t)
    (pa : Payable A) (u : Fin N) (cuts : Fin n → List (Row 7))
    (ht : ∀ i ∈ C, Test (select A (redirect s i u)) (cuts i)) :
    Ready B Finset.univ := by
  refine solve hb hd (Finset.subset_univ _) hp ?_
  intro i hi
  exact use_cone (h.placement hi u) pa (Thirteen.Loss.terminal (ht i hi))

end QubitSettings.Seven.Census.Deletion.Ten.Weighted
