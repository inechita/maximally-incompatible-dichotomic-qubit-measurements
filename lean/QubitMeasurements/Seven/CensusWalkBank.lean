import QubitMeasurements.Seven.CensusWalkClause

/-! Clause banks are independent of traversal order. Each 83-bit entry gives a full 64-word mask, a center, a kind bit, and four three-bit indices. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open ContactRank (Passes)

structure Bank where
  count : ℕ
  data : ℕ

def Bank.entry (b : Bank) (j : ℕ) := b.data >>> (83*j)
def Bank.bits (b : Bank) (j : ℕ) := b.entry j % 2^64

def test (a : Fin 11) (m w : ℕ) : Bool :=
  let t := Fin.ofNat 64 ((w >>> 64) % 64)
  if w.testBit 70 then
    decide (Star m t (Arrangement.digit w 71) (Arrangement.digit w 74)
      (Arrangement.digit w 77) (Arrangement.digit w 80))
  else decide (Support a m t)

def Bank.Valid (b : Bank) (a : Fin 11) : Prop :=
  ∀ i : Fin b.count, test a (b.bits i.val) (b.entry i.val) = true

instance (b : Bank) (a : Fin 11) : Decidable (b.Valid a) := by
  unfold Bank.Valid
  infer_instance

theorem test_sound {a : Fin 11} {S : Finset W} {m w : ℕ} (hp : Passes S)
    (hs : S ⊆ (template a).toFinset) (h : test a m w = true) : Hit S m := by
  unfold test at h
  dsimp only at h
  split at h
  · simp only [decide_eq_true_eq] at h
    exact star_hit hp h
  · simp only [decide_eq_true_eq] at h
    exact support_hit hp hs h

theorem Bank.hit {a : Fin 11} {b : Bank} {S : Finset W} (h : b.Valid a)
    (hp : Passes S) (hs : S ⊆ (template a).toFinset) (j : ℕ) (hj : j < b.count) :
    Hit S (b.bits j) :=
  test_sound hp hs (h ⟨j,hj⟩)

end QubitSettings.Seven.Census.Deletion
