import QubitMeasurements.Seven.MinorExpand
import Mathlib.Data.Nat.Factors

/-!
# Signed polynomial certificates for cross minors

A product of variable labels represents one monomial. Lists retain
multiplicities. Separate positive and negative lists avoid choosing any
order on the real parameters. An exact multiset comparison after adding
a remainder to one side proves the sign for every nonnegative valuation.
-/

namespace QubitSettings.Seven.Census.Minor

/-- Evaluate a product of prime labels. The unused label zero maps to zero. -/
noncomputable def mon (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k.primeFactorsList.map v).prod

theorem mon_atom (v : ℕ → ℝ) {k : ℕ} (hk : Nat.Prime k) : mon v k = v k := by
  simp [mon, hk.ne_zero, Nat.primeFactorsList_prime hk]

theorem mon_mul (v : ℕ → ℝ) (a b : ℕ) : mon v (a * b) = mon v a * mon v b := by
  by_cases ha : a = 0
  · simp [ha, mon]
  by_cases hb : b = 0
  · simp [hb, mon]
  simp only [mon, ha, hb, mul_ne_zero ha hb, if_false]
  rw [((Nat.perm_primeFactorsList_mul ha hb).map v).prod_eq, List.map_append, List.prod_append]

theorem mon_nonneg {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) (k : ℕ) : 0 ≤ mon v k := by
  unfold mon
  split
  · exact le_rfl
  · exact List.prod_nonneg fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact hv i

def times (a b : List ℕ) := a.flatMap fun i => b.map (i * ·)

noncomputable def total (v : ℕ → ℝ) (a : List ℕ) : ℝ := (a.map (mon v)).sum

theorem total_add (v : ℕ → ℝ) (a b : List ℕ) :
    total v (a ++ b) = total v a + total v b := by
  simp [total]

theorem total_times (v : ℕ → ℝ) (a b : List ℕ) :
    total v (times a b) = total v a * total v b := by
  have h (i : ℕ) : total v (b.map (i * ·)) = mon v i * total v b := by
    induction b with
    | nil => simp [total]
    | cons b bs ih => simp [total] at ih ⊢; rw [mon_mul, ih, mul_add]
  induction a with
  | nil => simp [times, total]
  | cons i is ih =>
    rw [show times (i :: is) b = b.map (i * ·) ++ times is b by simp [times],
      total_add, h, ih, show total v (i :: is) = mon v i + total v is by simp [total], add_mul]

structure Terms where
  pos : List ℕ
  neg : List ℕ

namespace Terms

def plus (p q : Terms) : Terms := ⟨p.pos ++ q.pos, p.neg ++ q.neg⟩

def minus (p q : Terms) : Terms := ⟨p.pos ++ q.neg, p.neg ++ q.pos⟩

def mul (p q : Terms) : Terms :=
  ⟨times p.pos q.pos ++ times p.neg q.neg, times p.pos q.neg ++ times p.neg q.pos⟩

noncomputable def eval (p : Terms) (v : ℕ → ℝ) : ℝ := total v p.pos - total v p.neg

theorem eval_plus (p q : Terms) (v : ℕ → ℝ) :
    (p.plus q).eval v = p.eval v + q.eval v := by
  simp only [eval, plus, total_add]
  ring

theorem eval_minus (p q : Terms) (v : ℕ → ℝ) :
    (p.minus q).eval v = p.eval v - q.eval v := by
  simp only [eval, minus, total_add]
  ring

theorem eval_mul (p q : Terms) (v : ℕ → ℝ) :
    (p.mul q).eval v = p.eval v * q.eval v := by
  simp only [eval, mul, total_add, total_times]
  ring

/-- A structurally recursive partition works in kernel reduction.
The bit budget affects speed and completeness only. Comparing the
entire resulting lists cannot identify unequal labels. -/
def arrange : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | n+1, xs =>
    if xs.isEmpty then [] else
      let bit := fun x : ℕ => x.testBit n
      arrange n (xs.filter bit) ++ arrange n (xs.filter fun x => !bit x)

theorem arrange_perm (n : ℕ) (xs : List ℕ) : (arrange n xs).Perm xs := by
  induction n generalizing xs with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [arrange]
    split
    · rename_i h
      simp at h
      rw [h]
    · exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

/-- If negative is true the negative list has the extra terms. -/
def check (p : Terms) (negative : Bool) (w : ℕ) (rest : List ℕ) : Bool :=
  let a := if negative then p.neg else p.pos
  let b := if negative then p.pos else p.neg
  arrange 23 a == arrange 23 (w :: (rest ++ b))

theorem check_sign {p : Terms} {negative : Bool} {w : ℕ} {rest : List ℕ}
    (h : p.check negative w rest = true) {v : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hw : 0 < mon v w) :
    0 < if negative then -p.eval v else p.eval v := by
  let a := if negative then p.neg else p.pos
  let b := if negative then p.pos else p.neg
  have he : arrange 23 a = arrange 23 (w :: (rest ++ b)) := beq_iff_eq.mp h
  have hp : a.Perm (w :: (rest ++ b)) := by
    apply (arrange_perm 23 a).symm.trans
    rw [he]
    exact arrange_perm _ _
  have ht : total v a = mon v w + (total v rest + total v b) := by
    rw [← total_add]
    exact (hp.map (mon v)).sum_eq
  have hr : 0 ≤ total v rest := List.sum_nonneg fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact mon_nonneg hv _
  have hab : total v b < total v a := by linarith only [hw, ht, hr]
  cases negative <;> simp [a, b, eval] at hab ⊢ <;> linarith

end Terms

end QubitSettings.Seven.Census.Minor
