import QubitMeasurements.Seven.Minor14Sign

/-!
# Products of ordered triple volumes

A mixed Gram determinant factors through the two ordered coordinate
matrices. Both the factorization and its signed polynomial expansion
allow overlapping or repeated indices and zero volumes.
-/

namespace QubitSettings.Seven.Census.Cycle

open scoped Matrix

local notation "V3" => EuclideanSpace ℝ (Fin 3)

abbrev Triple := Fin 3 → Fin 7

noncomputable def rows (x : Fin 7 → V3) (I : Triple) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k => x (I i) k

noncomputable def volume (x : Fin 7 → V3) (I : Triple) : ℝ := (rows x I).det

theorem gram_det (x : Fin 7 → V3) (I J : Triple) :
    (Matrix.of fun i j => inner ℝ (x (I i)) (x (J j))).det = volume x I * volume x J := by
  have h : (Matrix.of fun i j => inner ℝ (x (I i)) (x (J j))) =
      rows x I * (rows x J)ᵀ := by
    ext i j
    simp [rows, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [h, Matrix.det_mul, Matrix.det_transpose]
  rfl

variable {n : ℕ}

/-- The same valuation realizes every entry, including all shared indices. -/
theorem entry_eval {t : Minor.Labels n} {D : Minor.Directions n}
    {g : Fin 7 → Fin 7 → ℝ} {c : Fin n → ℝ} {d : Fin 7 → ℝ} {v : ℕ → ℝ}
    (ht : t.Good) (hg : Minor.Represents D g c d)
    (hr : ∀ i, v (t.ray i) = c i) (hd : ∀ i, v (t.diag i) = d i) (i j : Fin 7) :
    (Minor.entry t D i j).eval v = g i j := by
  rw [hg i j, Minor.entry]
  split
  · rw [Minor.Terms.eval_atom, Minor.mon_atom v (ht.2.1 _), hd, Int.cast_one, one_mul]
  · rw [Minor.Terms.eval_linear]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Minor.mon_atom v (ht.1 r), hr, mul_comm]

/-- Laplace expansion along the first row, in the supplied column order. -/
def triple (t : Minor.Labels n) (D : Minor.Directions n) (I J : Triple) : Minor.Terms :=
  let e := fun i j => Minor.entry t D (I i) (J j)
  let two := fun k l => ((e 1 k).mul (e 2 l)).minus ((e 1 l).mul (e 2 k))
  let a := (e 0 0).mul (two 1 2)
  let b := (e 0 1).mul (two 0 2)
  let c := (e 0 2).mul (two 0 1)
  (a.minus b).plus c

theorem triple_eval {t : Minor.Labels n} {D : Minor.Directions n}
    {x : Fin 7 → V3} {c : Fin n → ℝ} {v : ℕ → ℝ}
    (ht : t.Good) (hg : Minor.Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hr : ∀ i, v (t.ray i) = c i) (hd : ∀ i, v (t.diag i) = ‖x i‖ ^ 2) (I J : Triple) :
    (triple t D I J).eval v = volume x I * volume x J := by
  rw [← gram_det, Matrix.det_fin_three]
  simp only [triple, Minor.Terms.eval_plus, Minor.Terms.eval_minus, Minor.Terms.eval_mul,
    entry_eval ht hg hr hd, Matrix.of_apply]
  ring

end QubitSettings.Seven.Census.Cycle
