import QubitMeasurements.Seven.ChamberMapTransfer

/-! Branch rejection is justified by a violated packet on four already assigned triples. Undecided signs cannot cause rejection. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

def Consistent (q : ℕ) (a b c d : Fin 7) : Prop :=
  let A := bits q a b c = 1
  let B := bits q a b d = 1
  let C := bits q a c d = 1
  let D := bits q b c d = 1
  Between A B C ∧ Between A B D ∧ Between A C D ∧ Between B C D

def Violation (n q : ℕ) (a b c d : Fin 7) : Prop :=
  0 < a ∧ a < b ∧ b < c ∧ c < d ∧
  ix a b c < n ∧ ix a b d < n ∧ ix a c d < n ∧ ix b c d < n ∧ ¬ Consistent q a b c d

instance (n q : ℕ) (a b c d : Fin 7) : Decidable (Violation n q a b c d) := by
  unfold Violation Consistent
  dsimp only
  unfold Between
  infer_instance

theorem prune {x : Cols} {n q : ℕ} {a b c d : Fin 7}
    (hn : Normal x) (hk : Known x n q) (h : Violation n q a b c d) : False := by
  obtain ⟨ha,hab,hbc,hcd,h1,h2,h3,h4,bad⟩ := h
  apply bad
  unfold Consistent
  dsimp only
  rw [← hk a b c hab hbc (.inr h1),← hk a b d hab (hbc.trans hcd) (.inr h2),
      ← hk a c d (hab.trans hbc) hcd (.inr h3),← hk b c d hbc hcd (.inr h4)]
  exact packet_signs hn a b c d ha hab hbc hcd

def reject (n q w : ℕ) : Bool :=
  decide (Violation n q (digit w 0) (digit w 3) (digit w 6) (digit w 9))

def triples : List Triple :=
  [(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,2,3), (0,2,4), (0,2,5), (0,2,6), (0,3,4), (0,3,5), (0,3,6), (0,4,5), (0,4,6), (0,5,6)] ++ order

theorem exhaustive : ∀ i j k : Fin 7, i < j → j < k → (i,j,k) ∈ triples := by decide +kernel

def col (w : ℕ) (i : Fin 7) : Fin 7 := digit w (3*i.val)
def invCol (w : ℕ) (i : Fin 7) : Fin 7 := digit w (21+3*i.val)
def turn (w : ℕ) (i : Fin 7) : ℤˣ := if w.testBit (42+i.val) then -1 else 1
def row (w : ℕ) : Fin 11 := Fin.ofNat 11 ((w >>> 49) % 16)

def compares (q w : ℕ) (t : Triple) : Bool :=
  let (i,j,k) := t
  decide (chi (row w) i j k * (turn w i : ℤ) * (turn w j : ℤ) * (turn w k : ℤ) =
    alt (bits q) (col w i) (col w j) (col w k))

def accept (q w : ℕ) : Bool :=
  decide (∀ i, invCol w (col w i) = i) && triples.all (compares q w)

theorem certify {q w : ℕ} (h : accept q w = true) : Placed (bits q) := by
  obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp h
  have e : Function.LeftInverse (invCol w) (col w) := (of_decide_eq_true hp : ∀ i, invCol w (col w i) = i)
  let p := Equiv.ofBijective (col w) (Finite.injective_iff_bijective.mp e.injective)
  refine ⟨p,turn w,row w,?_⟩
  intro i j k hij hjk
  have hc := List.all_eq_true.mp ht _ (exhaustive i j k hij hjk)
  exact of_decide_eq_true (show decide (chi (row w) i j k * (turn w i : ℤ) *
    (turn w j : ℤ) * (turn w k : ℤ) =
    alt (bits q) (p i) (p j) (p k)) = true from hc)

end QubitSettings.Seven.Census.Arrangement
