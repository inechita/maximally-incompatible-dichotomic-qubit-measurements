import QubitMeasurements.Seven.NineGroupsLift

/-! A subdivision replaces the ray at a minimum by the sum of all rays
in the group, and subtracts the minimum from the others. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts A4 Interpolation NineGroups
noncomputable section
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "J" => Fin 7
variable {n N : ℕ} {x : J → V3} {w : Fin n → ℝ}

def select (A : Data N) (r : Fin n → Fin N) : Data n :=
  ⟨A.form ∘ r, A.mass ∘ r, A.credit ∘ r⟩

def Payable (A : Data N) : Prop := ∀ i, ∃ p, Valid p A {i} 0

def Proves (A : Data N) (r : Fin n → Fin N) : Prop :=
  Payable A → ∀ {x : J → V3} {w : Fin n → ℝ}, Expansion (select A r) x w → normSum x < benchmark

def Merge (A : Data N) (r : Fin n → Fin N) (g : Finset (Fin n)) (t : Fin N) : Prop :=
  g.Nonempty ∧ A.mass t = ∑ i ∈ g, A.mass (r i) ∧
    ∀ a b, A.form t a b = ∑ i ∈ g, A.form (r i) a b

instance (A : Data N) (r : Fin n → Fin N) (g : Finset (Fin n)) (t : Fin N) :
    Decidable (Merge A r g t) := by unfold Merge; infer_instance

def reweight (w : Fin n → ℝ) (g : Finset (Fin n)) (i j : Fin n) : ℝ :=
  w j - (if j ∈ g then w i else 0) + (if j = i then w i else 0)

theorem replace_sum {r : Fin n → Fin N} {g : Finset (Fin n)} {t : Fin N}
    {i : Fin n} (hi : i ∈ g) (w : Fin n → ℝ) (f : Fin N → ℝ)
    (hf : f t = ∑ j ∈ g, f (r j)) :
    ∑ j, reweight w g i j * f (Function.update r i t j) = ∑ j, w j * f (r j) := by
  have h (j : Fin n) :
      reweight w g i j * f (Function.update r i t j) =
        w j * f (r j) - (if j ∈ g then w i * f (r j) else 0) +
          (if j = i then w i * f t else 0) := by
    by_cases e : j = i
    · subst j
      simp [reweight,hi]
    simp only [reweight, if_neg e, add_zero,Function.update_of_ne e,sub_mul,ite_mul,zero_mul]
  simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,Finset.sum_ite_mem,Finset.univ_inter,hf,Finset.mul_sum]
  ring

variable {A : Data N} {r : Fin n → Fin N} {g : Finset (Fin n)} {t : Fin N}

theorem move_min (hm : Merge A r g t) (h : Expansion (select A r) x w)
    {i : Fin n} (hi : i ∈ g) (hw : ∀ j ∈ g, w i ≤ w j) :
    Expansion (select A (Function.update r i t)) x (reweight w g i) := by
  constructor
  · intro j
    refine add_nonneg (sub_nonneg.mpr ?_) (ite_nonneg (h.pos i) le_rfl)
    split
    · exact hw j ‹_›
    · exact h.pos j
  · intro j a
    change A.form (Function.update r i t j) a a = 0
    have hd (u) : A.form (r u) a a = 0 := h.diagonal u a
    by_cases e : j = i
    · subst j
      rw [Function.update_self,hm.2.2]
      exact Finset.sum_eq_zero fun u _ => hd u
    rw [Function.update_of_ne e]
    exact hd j
  · have he := replace_sum (r := r) (t := t) hi w (fun a => (A.mass a : ℝ))
      (by exact_mod_cast hm.2.1)
    rw [show NineGroups.total (select A (Function.update r i t)) (reweight w g i) =
      NineGroups.total (select A r) w from he]
    exact h.trace
  · intro a b hab
    have he := replace_sum (r := r) (t := t) hi w (fun u => (A.form u a b : ℝ))
      (by exact_mod_cast hm.2.2 a b)
    exact (h.offdiag hab).trans (congrArg Neg.neg he.symm)

/-- Every minimum choice is covered, including ties and zero. -/
theorem divide (hm : Merge A r g t)
    (hs : ∀ i ∈ g, Proves A (Function.update r i t)) : Proves A r := by
  intro hp x w h
  obtain ⟨i,hi,hw⟩ := Finset.exists_min_image g w hm.1
  exact hs i hi hp (move_min hm h hi hw)

end

end QubitSettings.Seven.Census.Thirteen.Loss
