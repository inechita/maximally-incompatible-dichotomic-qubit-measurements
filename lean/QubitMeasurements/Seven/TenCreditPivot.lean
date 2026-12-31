import QubitMeasurements.Seven.TenWeightBridge

/-!
# Removing a common minimum from two overlapping marked frames

A minimum on G replaces one slot by the sum over G. The cost of the
replacement is chosen so that the rich comparison on the original
weights is equivalent to the same comparison on the residual weights
whenever exactly three hot slots lie in G. On a shared minimum, an
ordinary price test suffices without any richness assumption.
-/
namespace QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss Weighted

local notation "J" => Fin 7
local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {B B' : Data n} {x : J → V}
variable {w : Fin n → ℝ} {C D G : Finset (Fin n)} {j : Fin n}

def pivot (B : Data n) (G : Finset (Fin n)) (j : Fin n) : Data n where
  form i a b := if i = j then 6 * ∑ t ∈ G, B.form t a b else 13 * B.form i a b
  mass i := if i = j then 6 * ∑ t ∈ G, B.mass t else 13 * B.mass i
  credit _ := 0

noncomputable def rest (w : Fin n → ℝ) (G : Finset (Fin n)) (j i : Fin n) : ℝ :=
  (w i - if i ∈ G then w j else 0) / 13 + if i = j then w j / 6 else 0

theorem rest_sum (hj : j ∈ G) (f : Fin n → ℝ) :
    ∑ i, rest w G j i * (if i = j then 6 * ∑ t ∈ G, f t else 13 * f i) =
      ∑ i, w i * f i := by
  have hi (i : Fin n) :
      rest w G j i * (if i = j then 6 * ∑ t ∈ G, f t else 13 * f i) =
        w i * f i - (if i ∈ G then w j * f i else 0) +
          if i = j then w j * ∑ t ∈ G, f t else 0 := by
    by_cases h : i = j
    · subst i
      simp [rest,hj]
      ring
    by_cases e : i ∈ G <;> simp [rest,h,e] <;> ring
  simp only [hi,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_mem,
    Finset.univ_inter,Finset.sum_ite_eq',Finset.mem_univ,if_true,← Finset.mul_sum]
  ring

theorem expanded (h : Expansion B x w) (hj : j ∈ G)
    (hm : ∀ i ∈ G, w j ≤ w i) :
    Expansion (pivot B G j) x (rest w G j) := by
  apply carry h
  · intro i
    unfold rest
    have hu : (if i ∈ G then w j else 0) ≤ w i := by
      split
      · exact hm i ‹_›
      · exact h.pos i
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hu) (by norm_num))
      (ite_nonneg (div_nonneg (h.pos j) (by norm_num)) le_rfl)
  · intro i a
    simp [pivot,h.diagonal]
  intro a b
  refine Eq.trans ?_ (rest_sum (w := w) hj (fun k => (component B a b k : ℝ)))
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h₁ : a = b <;> by_cases h₂ : i = j <;> simp [component,pivot,h₁,h₂]

theorem rest_hot (w : Fin n → ℝ) (hd : j ∈ D) (hc : (D ∩ G).card = 3) :
    ∑ i ∈ D, rest w G j i = (∑ i ∈ D, w i) / 13 - 3 * w j / 13 + w j / 6 := by
  simp only [rest,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,
    Finset.sum_ite_mem,hc,Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat,
    Finset.sum_ite_eq',if_pos hd]
  ring

/-- The same positive weights work after a permutation of the physical columns.
No uniqueness of the conic representation is required. -/
theorem reframe (σ : Equiv.Perm J)
    (hm : ∀ i, B'.mass i = B.mass i)
    (hf : ∀ k a b, B'.form k a b = B.form k (σ a) (σ b))
    (h : Expansion B x w) :
    Expansion B' (fun a => x (σ a)) w := by
  refine ⟨h.pos, fun k a => (hf k a a).trans (h.diagonal k _), ?_, ?_⟩
  · rw [Equiv.sum_comp σ (fun a => ‖x a‖^2)]
    simpa only [Thirteen.NineGroups.total,hm] using h.trace
  intro a b hab
  simpa only [hf] using h.offdiag (σ.injective.ne hab)

theorem score_reframe (σ : Equiv.Perm J) (x : J → V) :
    normSum (fun a => x (σ a)) = normSum x := by
  exact Equiv.sum_comp σ (fun a => ‖x a‖)

def Face (B : Data n) (C D G : Finset (Fin n)) (j : Fin n) : Prop :=
  ∀ i ∈ C, Scarce (pivot B G j) C D Finset.univ i

theorem bound (h : Expansion B x w) (hw : ∀ i, 0 < w i)
    (hb : Body B) (hp : Paid B C D Finset.univ) (hd : Disjoint C D)
    (hG : C ⊆ G) (hc : (D ∩ G).card = 3)
    (hj : j ∈ G) (hD : j ∈ D) (hm : ∀ i ∈ G, w j ≤ w i)
    (hs : Face B C D G j) :
    normSum x < benchmark := by
  by_cases hr : Rich w C D
  · exact rich_strict h hb (gap_of_positive hb hw) hd (Finset.subset_univ _)
      (fun i hi => (hi (Finset.mem_univ i)).elim) hp hr
  have hx := expanded h hj hm
  have hnr : ¬ Rich (rest w G j) C D := by
    intro ht
    apply hr
    intro i hi
    have hi' : i ≠ j := fun e => Finset.disjoint_left.mp hd hi (e.symm ▸ hD)
    have hh := ht i hi
    rw [rest_hot w hD hc, rest, if_pos (hG hi), if_neg hi'] at hh
    linarith only [hh]
  obtain ⟨i,hi,_,_,hblend⟩ := blend hx.pos
    (E := Finset.univ) (fun i hn => (hn (Finset.mem_univ i)).elim)
    hd (Finset.subset_univ _) hnr
  exact hs i hi hx hblend

theorem face_of_common {N : ℕ} {A : Data N} {s t : Fin n → Fin N}
    (h : Common (pivot B G j) C D A s t)
    (hp : Payable A) (z : Fin N) (cuts : Fin n → List (Row 7))
    (ht : ∀ i ∈ C, Test (select A (redirect s i z)) (cuts i)) :
    Face B C D G j :=
  fun _ hi => use_cone (h.placement hi z) hp (Thirteen.Loss.terminal (ht _ hi))

end QubitSettings.Seven.Census.Deletion.Ten.CreditPivot
