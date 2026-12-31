import QubitMeasurements.Seven.CycleTriple

/-!
# Literal triple indices and signed combinations of volumes

The first two fields use zero-based lexicographic indices. The third
field chooses a plain volume, sum or difference. Products on these
vertices are bilinear in the mixed Gram determinants.
-/

namespace QubitSettings.Seven.Census.Cycle

open Minor
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def indices : Fin 35 → Fin 7 × Fin 7 × Fin 7 :=
  ![(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6),
    (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (0, 3, 4),
    (0, 3, 5), (0, 3, 6), (0, 4, 5), (0, 4, 6), (0, 5, 6),
    (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 3, 4),
    (1, 3, 5), (1, 3, 6), (1, 4, 5), (1, 4, 6), (1, 5, 6),
    (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 4, 5), (2, 4, 6),
    (2, 5, 6), (3, 4, 5), (3, 4, 6), (3, 5, 6), (4, 5, 6)]

def lex : List (Fin 7 × Fin 7 × Fin 7) :=
  let r := List.finRange 7
  r.flatMap fun i => r.flatMap fun j =>
    r.filterMap fun k => if i < j ∧ j < k then some (i, j, k) else none

theorem indices_eq : List.ofFn indices = lex := by decide +kernel

def pick (i : Fin 35) : Triple :=
  let a := indices i
  ![a.1, a.2.1, a.2.2]

inductive Mix
  | plain
  | add
  | sub
  deriving DecidableEq

structure Node where
  i : Fin 35
  j : Fin 35
  mix : Mix
  deriving DecidableEq

def Node.code (u : Node) : ℕ × ℕ × ℤ :=
  (u.i, u.j, match u.mix with | .plain => 0 | .add => 1 | .sub => -1)

def combine (p q : Terms) : Mix → Terms
  | .plain => p
  | .add => p.plus q
  | .sub => p.minus q

noncomputable def chooseValue (p q : ℝ) : Mix → ℝ
  | .plain => p
  | .add => p + q
  | .sub => p - q

noncomputable def value (x : Fin 7 → V3) (u : Node) :=
  chooseValue (volume x (pick u.i)) (volume x (pick u.j)) u.mix

theorem eval_combine (p q : Terms) (s : Mix) (v : ℕ → ℝ) :
    (combine p q s).eval v = chooseValue (p.eval v) (q.eval v) s := by
  cases s <;> simp [combine, chooseValue, Terms.eval_plus, Terms.eval_minus]

variable {n : ℕ}

def pair (t : Labels n) (D : Directions n) (u w : Node) : Terms :=
  let part := fun i => combine (triple t D (pick i) (pick w.i))
    (triple t D (pick i) (pick w.j)) w.mix
  combine (part u.i) (part u.j) u.mix

theorem pair_eval {t : Labels n} {D : Directions n}
    {x : Fin 7 → V3} {c : Fin n → ℝ} {v : ℕ → ℝ}
    (ht : t.Good) (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hr : ∀ i, v (t.ray i) = c i) (hd : ∀ i, v (t.diag i) = ‖x i‖ ^ 2) (u w : Node) :
    (pair t D u w).eval v = value x u * value x w := by
  simp only [pair, eval_combine, triple_eval ht hg hr hd, value]
  cases u.mix <;> cases w.mix <;> simp only [chooseValue] <;> ring

end QubitSettings.Seven.Census.Cycle
