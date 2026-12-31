import QubitMeasurements.Seven.MinorModel

/-!
# Inner products of disjoint column combinations

A disjoint pair has no unknown diagonal contribution. A zero coefficient
on every ray proves orthogonality. A weak sign on all rays and one strict
sign suffice to determine the strict sign of its inner product.
-/

namespace QubitSettings.Seven.Census.Minor

local notation "V3" => EuclideanSpace ℝ (Fin 3)
abbrev Combination := Fin 7 → ℤ
variable {n : ℕ}

noncomputable def blend (x : Fin 7 → V3) (f : Combination) : V3 :=
  ∑ i, (f i : ℝ) • x i

def pairing (D : Directions n) (f g : Combination) (r : Fin n) : ℤ :=
  ∑ i, ∑ j, f i * g j * D r i j

def Separate (f g : Combination) : Prop := ∀ i, f i * g i = 0

instance (f g : Combination) : Decidable (Separate f g) := by
  unfold Separate
  infer_instance

variable {D : Directions n} {x : Fin 7 → V3} {c : Fin n → ℝ} {f g : Combination}

theorem blend_inner (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (h : Separate f g) :
    inner ℝ (blend x f) (blend x g) = ∑ r, c r * (pairing D f g r : ℝ) := by
  have e (i j : Fin 7) : (f i : ℝ) * ((g j : ℝ) * inner ℝ (x i) (x j)) =
      ∑ r, c r * ((f i : ℝ) * g j * (D r i j : ℝ)) := by
    have h' := hg i j
    dsimp only at h'
    rw [h']
    split
    · rename_i hij
      subst j
      have he : (f i : ℝ) * g i = 0 := by exact_mod_cast h i
      rw [← mul_assoc, he]
      simp
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
  unfold blend
  rw [sum_inner]
  simp only [inner_sum]
  simp only [real_inner_smul_left]
  simp only [real_inner_smul_right, e,
    pairing, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

def Vanishes (D : Directions n) (f g : Combination) : Prop :=
  Separate f g ∧ ∀ r, pairing D f g r = 0

def StrictSign (D : Directions n) (f g : Combination) (s : ℤ) : Prop :=
  Separate f g ∧ (∀ r, 0 ≤ s * pairing D f g r) ∧ ∃ r, 0 < s * pairing D f g r

instance (D : Directions n) (f g : Combination) : Decidable (Vanishes D f g) := by
  unfold Vanishes
  infer_instance

instance (D : Directions n) (f g : Combination) (s : ℤ) :
    Decidable (StrictSign D f g s) := by
  unfold StrictSign
  infer_instance

theorem Vanishes.inner_eq (h : Vanishes D f g)
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2)) :
    inner ℝ (blend x f) (blend x g) = 0 := by
  rw [blend_inner hg h.1]
  simp [h.2]

theorem StrictSign.sign {s : ℤ} (h : StrictSign D f g s)
    (hg : Represents D (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2))
    (hc : ∀ i, 0 < c i) :
    0 < (s : ℝ) * inner ℝ (blend x f) (blend x g) := by
  rw [blend_inner hg h.1, Finset.mul_sum]
  obtain ⟨k, hk⟩ := h.2.2
  apply Finset.sum_pos'
  · intro i _
    rw [mul_left_comm]
    exact mul_nonneg (hc i).le (by exact_mod_cast h.2.1 i)
  · refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [mul_left_comm]
    exact mul_pos (hc k) (by exact_mod_cast hk)

end QubitSettings.Seven.Census.Minor
