import QubitMeasurements.Seven.TriplePairChecks

/-! A nonnegative sum of squares pays a lower bound on a linear combination of eleven frame losses. The common integer scale is one million. -/

namespace QubitSettings.Seven.Census.Thirteen.TriplePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4 Interpolation
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}


structure Node where
  coeff : Fin 11 → ℤ
  lower : ℤ

def Node.eval (r : Node) (f : Fin 11 → ℝ) := ∑ a, (r.coeff a : ℝ) * f a

def Good (r : Node) : Prop :=
  ∀ {x u : Fin 7 → V3}, Directions x u → (r.lower : ℝ) ≤ 1000000 * r.eval (cost u)

theorem free_node {r : Node} (hz : r.lower = 0) (hn : ∀ a, 0 ≤ r.coeff a) : Good r := by
  intro x u hu
  rw [hz,Int.cast_zero]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
    mul_nonneg (by exact_mod_cast hn a) (sq_nonneg _))

structure Payment where
  rows : List (SixContacts.Row 7)
  den : ℤ
  diag : Fin 7 → ℤ

def charge (r : Node) (i j : Fin 7) : ℤ := ∑ a, r.coeff a * mixedTable a i j

def Payment.Valid (p : Payment) (r : Node) : Prop :=
  0 < p.den ∧ r.lower = ∑ i, p.diag i ∧
  ∀ i j, entry p.rows i j =
    p.den * (1000000 * charge r i j - if j = i then p.diag i else 0)

instance (p : Payment) (r : Node) : Decidable (p.Valid r) := by
  unfold Payment.Valid
  infer_instance

theorem charge_eq (r : Node) (u : Fin 7 → V3) :
    (∑ i, ∑ j, (charge r i j : ℝ) * inner ℝ (u i) (u j)) = r.eval (cost u) := by
  simp only [charge,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 7)) (t := Finset.univ (α := Fin 11))]
  simp only [Node.eval,cost_eq,mixedTable,Int.cast_mul,Finset.mul_sum,mul_assoc]

theorem Payment.paid {p : Payment} {r : Node} (hp : p.Valid r) : Good r := by
  intro x u hu
  have hd : (0 : ℝ) < p.den := by exact_mod_cast hp.1
  have he := entry_nonneg p.rows u
  have hb : (∑ i, ∑ j, (entry p.rows i j : ℝ) * inner ℝ (u i) (u j)) =
      (p.den : ℝ) * (1000000 * r.eval (cost u) - (r.lower : ℝ)) := by
    rw [← charge_eq,hp.2.1,Int.cast_sum]
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have aux : (p.den : ℝ) * p.diag i =
        ∑ j, (p.den : ℝ) * (if j = i then (p.diag i : ℝ) else 0) * inner ℝ (u i) (u j) := by
      rw [Finset.sum_eq_single i]
      · simp [hu.unit]
      · intro j _ hj
        simp [hj]
      · simp
    rw [mul_sub,Finset.mul_sum,aux,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp.2.2 i j]
    split_ifs <;> push_cast <;> ring
  rw [hb] at he
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he hd)

end

end QubitSettings.Seven.Census.Thirteen.TriplePair
