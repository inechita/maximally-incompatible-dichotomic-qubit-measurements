import QubitMeasurements.Seven.MinorTerms

/-!
# Computing a determinant in signed lists

The six products use the same row and column order as the real cross
minor. The valuation is common to every entry, including the diagonal.
-/

namespace QubitSettings.Seven.Census.Minor

namespace Terms

def atom (p : ℕ) (a : ℤ) : Terms :=
  ⟨List.replicate a.toNat p, List.replicate (-a).toNat p⟩

theorem eval_atom (p : ℕ) (a : ℤ) (v : ℕ → ℝ) :
    (atom p a).eval v = (a : ℝ) * mon v p := by
  simp only [eval, atom, total, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  rw [← sub_mul]
  congr 1
  exact_mod_cast (show (a.toNat : ℤ) - (-a).toNat = a by omega)

def collect : List Terms → Terms
  | [] => ⟨[], []⟩
  | p :: ps => p.plus (collect ps)

theorem eval_collect (ps : List Terms) (v : ℕ → ℝ) :
    (collect ps).eval v = (ps.map fun p => p.eval v).sum := by
  induction ps with
  | nil => simp [collect, eval, total]
  | cons p ps ih => rw [collect, eval_plus, ih, List.map_cons, List.sum_cons]

def linear {n : ℕ} (p : Fin n → ℕ) (a : Fin n → ℤ) : Terms :=
  collect (List.ofFn fun i => atom (p i) (a i))

theorem eval_linear {n : ℕ} (p : Fin n → ℕ) (a : Fin n → ℤ) (v : ℕ → ℝ) :
    (linear p a).eval v = ∑ i, (a i : ℝ) * mon v (p i) := by
  simp only [linear, eval_collect, List.map_ofFn, Function.comp_def, eval_atom, List.sum_ofFn]

end Terms

abbrev Entries := Fin 4 → Fin 4 → Terms

def double (B : Entries) (i j k l : Fin 4) : Terms :=
  ((B i k).mul (B j l)).minus ((B i l).mul (B j k))

def determinant (B : Entries) : Terms :=
  let a := (double B 0 1 0 1).mul (double B 2 3 2 3)
  let b := (double B 0 1 0 2).mul (double B 2 3 1 3)
  let c := (double B 0 1 0 3).mul (double B 2 3 1 2)
  let d := (double B 0 1 1 2).mul (double B 2 3 0 3)
  let e := (double B 0 1 1 3).mul (double B 2 3 0 2)
  let f := (double B 0 1 2 3).mul (double B 2 3 0 1)
  (((((a.minus b).plus c).plus d).minus e).plus f)

/-- Entrywise realization suffices, with no symmetry or nonsingularity assumptions. -/
theorem determinant_eval {B : Entries} {A : Matrix (Fin 4) (Fin 4) ℝ} {v : ℕ → ℝ}
    (h : ∀ i j, (B i j).eval v = A i j) :
    (determinant B).eval v = A.det := by
  rw [expand]
  simp only [determinant, double, Terms.eval_plus, Terms.eval_minus, Terms.eval_mul, two, h]

theorem signed_minor {B : Entries} {A : Matrix (Fin 4) (Fin 4) ℝ} {v : ℕ → ℝ}
    {negative : Bool} {w : ℕ} {rest : List ℕ}
    (h : ∀ i j, (B i j).eval v = A i j)
    (hc : (determinant B).check negative w rest = true)
    (hv : ∀ i, 0 ≤ v i) (hw : 0 < mon v w) :
    0 < if negative then -A.det else A.det := by
  rw [← determinant_eval h]
  exact Terms.check_sign hc hv hw

end QubitSettings.Seven.Census.Minor
