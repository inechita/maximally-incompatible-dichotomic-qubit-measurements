import QubitMeasurements.Seven.NineGroupsBound
import QubitMeasurements.Seven.ThirteenGram

/-! Transfer the three-block certificate directly from native directions. -/

namespace QubitSettings.Seven.Census.Thirteen.NineGroups

open SixContacts A4 Interpolation
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {n : ℕ} {x : Idx → V3} {w : Fin n → ℝ}

variable {A : Data n} {a : Fin 11} {m : ℕ} {f : Family n a m}

structure Reads (A : Data n) (f : Family n a m) : Prop where
  diagonal : ∀ r i, A.form r i i = 0
  direction : ∀ i j : Idx, i ≠ j → ∀ r, f.directions r i j = -A.form r i j
  mass : ∀ i, (∑ t : Fin 64, digit (f.slack i) t) = 16 * A.mass i

theorem Reads.expand (hr : Reads A f) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained a m)) : ∃ w, Expansion A x w := by
  obtain ⟨c,hp,hg⟩ := f.gram hc he
  let v := fun t => c (f.points t) / 8
  refine ⟨v,fun t => (div_pos (hp _ (Finset.mem_image_of_mem _
    (Finset.mem_univ t))) (by norm_num : (0:ℝ) < 8)).le,hr.diagonal,?_,?_⟩
  · rw [hg.trace,Thirteen.Family.family,Finset.sum_image f.injective.injOn]
    have hs : (∑ t, c (f.points t) * ∑ u, f.points t u) / 64 = 2 * total A v := by
      rw [Finset.sum_div,total,Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hm : ∑ u, f.points t u = 16 * (A.mass t : ℝ) := by
        unfold Thirteen.Family.points Thirteen.point
        exact_mod_cast hr.mass t
      rw [hm]
      unfold v
      ring
    rw [hs]
    ring
  · intro i j hij
    have ho : inner ℝ (x i) (x j) = ∑ t, v t * (f.directions t i j : ℝ) :=
      (f.of_expansion hg _ _).trans (if_neg hij)
    simp only [ho,hr.direction i j hij,Int.cast_neg,mul_neg,Finset.sum_neg_distrib]

theorem Reads.bound {S T U : Finset (Fin n)} {k : ℕ}
    (hr : Reads A f) (c : Certificate A S T U) (key : Place)
    (hk : Transport.mask key.σ key.d (retained a m) = unpack k)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k))) :
    normSum x < benchmark := by
  let y := Transport.switch key.σ key.d (Transport.switch σ d x)
  have h₁ := Transport.switch_related key.σ key.d (Transport.switch σ d x)
  have h₂ := Transport.switch_related σ d x
  have hy : Transport.Exact y (retained a m) := by
    unfold y
    rwa [Transport.exact_switch_iff,hk,Transport.exact_switch_iff]
  obtain ⟨w,hw⟩ := hr.expand ((h₁.cap.trans h₂.cap).trans_le hc) hy
  exact (h₁.length.trans h₂.length).symm.trans_lt (c.strict hw)

end

end QubitSettings.Seven.Census.Thirteen.NineGroups
