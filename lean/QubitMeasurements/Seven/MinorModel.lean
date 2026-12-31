import QubitMeasurements.Seven.MinorDet
import QubitMeasurements.Seven.MinorLabels

/-!
# A strict minor test with nonnegative diagonals

The off-diagonal entries use common ray weights. Each diagonal is an
independent nonnegative variable. The distinguished surviving term uses
only ray variables, so strict positivity of the diagonal is unnecessary.
-/

namespace QubitSettings.Seven.Census.Minor

abbrev Directions (n : ℕ) := Fin n → Fin 7 → Fin 7 → ℤ

variable {n : ℕ}

/-- Ordered row and column lists need not be disjoint. -/
structure Test (n : ℕ) where
  rows : Fin 4 → Fin 7
  cols : Fin 4 → Fin 7
  negative : Bool
  witness : Fin 4 → Fin n
  rest : List ℕ

def entry (t : Labels n) (D : Directions n) (i j : Fin 7) : Terms :=
  if i = j then Terms.atom (t.diag i) 1 else Terms.linear t.ray fun r => D r i j

def Test.leading (s : Test n) (t : Labels n) : ℕ :=
  t.ray (s.witness 0) * t.ray (s.witness 1) * t.ray (s.witness 2) * t.ray (s.witness 3)

def Test.check (s : Test n) (t : Labels n) (D : Directions n) : Bool :=
  (determinant fun i j => entry t D (s.rows i) (s.cols j)).check s.negative (s.leading t) s.rest

def Represents (D : Directions n) (g : Fin 7 → Fin 7 → ℝ)
    (c : Fin n → ℝ) (d : Fin 7 → ℝ) : Prop :=
  ∀ i j, g i j = if i = j then d i else ∑ r, c r * (D r i j : ℝ)

/-- The sign holds on the whole parameter domain, before imposing rank. -/
theorem Test.sign {s : Test n} {t : Labels n} {D : Directions n}
    (ht : t.Good) (hs : s.check t D = true)
    {g : Fin 7 → Fin 7 → ℝ} {c : Fin n → ℝ} {d : Fin 7 → ℝ}
    (hg : Represents D g c d) (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 ≤ d i) :
    let A := Matrix.of fun i j => g (s.rows i) (s.cols j)
    0 < if s.negative then -A.det else A.det := by
  obtain ⟨v, hv, hr, he⟩ := ht.assign c d (fun i => (hc i).le) hd
  have hp (i : Fin n) : mon v (t.ray i) = c i := (mon_atom v (ht.1 i)).trans (hr i)
  have hw : 0 < mon v (s.leading t) := by
    simp only [leading, mon_mul, hp]
    exact mul_pos (mul_pos (mul_pos (hc _) (hc _)) (hc _)) (hc _)
  refine signed_minor (B := fun i j => entry t D (s.rows i) (s.cols j)) ?_ hs hv hw
  intro i j
  simp only [Matrix.of_apply, entry, hg _ _]
  split
  · rw [Terms.eval_atom, mon_atom v (ht.2.1 _), he, Int.cast_one, one_mul]
  · rw [Terms.eval_linear]
    exact Finset.sum_congr rfl fun r _ => by rw [hp, mul_comm]

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- A three-dimensional Gram block cannot have either strict sign. -/
theorem Test.exclude {s : Test n} {t : Labels n} {D : Directions n}
    (ht : t.Good) (hs : s.check t D = true)
    {x : Fin 7 → V3} {c : Fin n → ℝ}
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hc : ∀ i, 0 < c i) : False := by
  have h := Test.sign ht hs hg hc (fun i => sq_nonneg _)
  change 0 < if s.negative then -(block x s.rows s.cols).det else (block x s.rows s.cols).det at h
  simp [block_det] at h

end QubitSettings.Seven.Census.Minor
