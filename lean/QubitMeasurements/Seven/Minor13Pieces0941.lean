import QubitMeasurements.Seven.Minor13Chunk
import QubitMeasurements.Seven.Minor13Data0941

/-!
# The six summands of the signed minor at (13,941)

The signs in the determinant expansion are +, −, +, +, −, +.
Include the strict witness in the first demand fragment.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary.Pieces0941

open Minor

def matrix : Entries := fun i j =>
  entry (primes 11) checked0941.family.directions (test0941.rows i) (test0941.cols j)

def a := (double matrix 0 1 0 1).mul (double matrix 2 3 2 3)
def b := (double matrix 0 1 0 2).mul (double matrix 2 3 1 3)
def c := (double matrix 0 1 0 3).mul (double matrix 2 3 1 2)
def d := (double matrix 0 1 1 2).mul (double matrix 2 3 0 3)
def e := (double matrix 0 1 1 3).mul (double matrix 2 3 0 2)
def f := (double matrix 0 1 2 3).mul (double matrix 2 3 0 1)

def withLeader : List ℕ := test0941.leading (primes 11) :: a.neg

theorem supply_eq : Split.supply test0941 checked0941.family.directions =
    a.pos ++ b.neg ++ c.pos ++ d.pos ++ e.neg ++ f.pos := rfl

theorem distribute (x : ℕ) (u v w r s t : List ℕ) :
    x :: (u ++ v ++ w ++ r ++ s ++ t) = (x :: u) ++ v ++ w ++ r ++ s ++ t := by
  simp only [List.cons_append]

theorem demand_eq : Split.demand test0941 checked0941.family.directions =
    withLeader ++ b.pos ++ c.neg ++ d.neg ++ e.pos ++ f.neg :=
  distribute (test0941.leading (primes 11)) a.neg b.pos c.neg d.neg e.pos f.neg

end QubitSettings.Seven.Census.Thirteen.Ordinary.Pieces0941
