import QubitMeasurements.Seven.NineExtraGram

/-! A frame estimate for arbitrary signed rays. Each unit-vector loss can
pay a fixed credit. On a disjoint block the joint loss also pays a bonus. -/

namespace QubitSettings.Seven.Census.Thirteen.NineGroups

open SixContacts A4 Interpolation
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {n : ℕ} {x : Idx → V3} {w : Fin n → ℝ}

structure Data (n : ℕ) where
  form : Fin n → Idx → Idx → ℤ
  mass : Fin n → ℕ
  credit : Fin n → ℤ

variable (A : Data n)

def total (w : Fin n → ℝ) := ∑ a, w a * (A.mass a : ℝ)

structure Expansion (x : Idx → V3) (w : Fin n → ℝ) : Prop where
  pos : ∀ a, 0 ≤ w a
  diagonal : ∀ a i, A.form a i i = 0
  trace : (∑ i, ‖x i‖ ^ 2) + 2 * total A w = 1
  offdiag : ∀ {i j : Idx}, i ≠ j → inner ℝ (x i) (x j) =
    -∑ a, w a * (A.form a i j : ℝ)

def q (u : Idx → V3) (a : Fin n) : ℝ :=
  ∑ i, ∑ j, (A.form a i j : ℝ) * inner ℝ (u i) (u j)

def correction (w : Fin n → ℝ) (i j : Idx) := ∑ a, w a * (A.form a i j : ℝ)

def ordinary (u : Idx → V3) (a : Fin n) := q A u a + 3 * (A.mass a : ℝ)

def free (u : Idx → V3) (a : Fin n) := 3 * ordinary A u a - (A.credit a : ℝ)

theorem collect (w : Fin n → ℝ) (u : Idx → V3) :
    (∑ i, ∑ j, correction A w i j * inner ℝ (u i) (u j)) = ∑ a, w a * q A u a := by
  simp only [correction,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 7)) (t := Finset.univ (α := Fin n))]
  simp only [q,Finset.mul_sum,mul_assoc]

variable {A}

theorem Expansion.frame (h : Expansion A x w) {u : Fin 7 → V3} (hu : Directions x u) :
    2 * (∑ a, w a * ordinary A u a) ≤ originalBudget x := by
  have hf :
      (∑ i, ∑ j, inner ℝ (x i) (x j) * inner ℝ (u i) (u j)) +
      (∑ i, ∑ j, correction A w i j * inner ℝ (u i) (u j)) =
        (∑ i, ‖x i‖^2) + ∑ i, correction A w i i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp [hu.unit]
    · intro j _ hj
      simp [h.offdiag hj.symm,correction]
    · simp
  rw [frame_square hu,collect] at hf
  have hz : (∑ i, correction A w i i) = 0 := by simp [correction,h.diagonal]
  rw [hz] at hf
  have hsum : (∑ a, w a * ordinary A u a) = (∑ a, w a * q A u a) + 3 * total A w := by
    simp only [ordinary,total,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [mul_left_comm]
  have he := error_nonneg x u
  rw [trace_free hu] at he
  unfold originalBudget
  linarith only [he,h.trace,hf,hsum]

abbrev Payment := NineExtra.Payment

def Valid (p : Payment) (A : Data n) (g : Finset (Fin n)) (b : ℤ) : Prop :=
  0 < p.den ∧
  (∀ i j, i ≠ j → entry p.rows i j = p.den * ∑ a ∈ g, A.form a i j) ∧
  3 * (∑ i, entry p.rows i i) ≤ p.den * ((∑ a ∈ g, (9 * (A.mass a : ℤ) - A.credit a)) - b)

instance (p : Payment) (A : Data n) (g : Finset (Fin n)) (b : ℤ) :
    Decidable (Valid p A g b) := by unfold Valid; infer_instance

theorem paid {p : Payment} {g : Finset (Fin n)} {b : ℤ} (hp : Valid p A g b)
    (h : Expansion A x w) {u : Idx → V3} (hu : Directions x u) :
    (b : ℝ) ≤ ∑ a ∈ g, free A u a := by
  have hd : 0 < (p.den : ℝ) := by exact_mod_cast hp.1
  have hh : 3 * (∑ i, (entry p.rows i i : ℝ)) ≤
      (p.den : ℝ) * ((∑ a ∈ g, (9 * (A.mass a : ℝ) - (A.credit a : ℝ))) - b) := by
    exact_mod_cast hp.2.2
  have he (i j : Idx) :
      (entry p.rows i j : ℝ) * inner ℝ (u i) (u j) =
      (if j = i then (entry p.rows i i : ℝ) else 0) +
        (p.den : ℝ) * (∑ a ∈ g, (A.form a i j : ℝ) * inner ℝ (u i) (u j)) := by
    by_cases e : j = i
    · subst j
      simp [h.diagonal,hu.unit]
    rw [if_neg e,hp.2.1 i j (Ne.symm e),zero_add,← Finset.sum_mul]
    push_cast
    ring
  have hb := entry_nonneg p.rows u
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Finset.mul_sum] at hb
  have hc : (∑ i, ∑ j, ∑ a ∈ g, (A.form a i j : ℝ) * inner ℝ (u i) (u j)) =
      ∑ a ∈ g, q A u a := by
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Idx)) (t := g)]
    rfl
  rw [hc] at hb
  apply le_of_mul_le_mul_left _ hd
  simp only [free,ordinary,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_add_distrib] at hh ⊢
  linarith only [hh,hb]

end

end QubitSettings.Seven.Census.Thirteen.NineGroups
