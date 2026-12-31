import QubitMeasurements.Companion.Ray

/-!
# Closed compatibility and operational thresholds

The normalized positive effects form a compact set of parents. Projecting
their joint signed moments gives a closed compatibility set. Thus the
greatest visibility exists even for biased or deterministic measurements.
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace QubitSettings.Companion
variable {g : ℕ}


private def parents (g : ℕ) : Set (Sign g → B) :=
  {J | (∀ s, Pos (J s)) ∧ ∑ s, J s = ident}

private lemma parents_compact (g : ℕ) : IsCompact (parents g) := by
  have hc : IsClosed (parents g) := by
    unfold parents
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun s => isClosed_le (continuous_apply s |>.snd.norm)
      (continuous_apply s |>.fst)).inter (isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_closedBall (0 : Sign g → B) 1).of_isClosed_subset hc
  rintro J ⟨hp,hs⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro s
  have hp' : ∀ t, 0 ≤ (J t).1 := fun t => (norm_nonneg _).trans (hp t)
  have hsum : ∑ t, (J t).1 = 1 := by simpa [ident, Prod.fst_sum] using congrArg Prod.fst hs
  have h := (single_le_sum (f := fun t => (J t).1) (fun t _ => hp' t)
    (mem_univ s)).trans_eq hsum
  rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg (hp' s)]
  exact max_le h ((hp s : ‖(J s).2‖ ≤ _).trans h)

theorem compatible_closed (g : ℕ) : IsClosed {A : Fin g → B | Compatible A} := by
  let f := fun (J : Sign g → B) (i : Fin g) => ∑ s, bit (s i) • J s
  have hf : Continuous f := by unfold f; fun_prop
  have h : {A : Fin g → B | Compatible A} = f '' parents g := by
    ext A
    simp only [Set.mem_ofPred_eq, Compatible, Parent, Set.mem_image, parents, f,
      funext_iff, and_assoc]
  exact h.symm ▸ ((parents_compact g).image hf).isClosed

variable {w : Fin g → ℝ} {A : Fin g → B}

theorem visibility_max (hg : 0 < g) (hw : ∀ i, 0 < w i) (ha : ∀ i, Binary (A i)) :
    IsGreatest (visibilities w A) (sSup (visibilities w A)) := by
  have h : IsClosed (visibilities w A) := by
    have hn : Continuous (fun η => noisy w η A) := by unfold noisy; fun_prop
    unfold visibilities ray
    rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (IsClosed.inter isClosed_Ici ?_) ((compatible_closed g).preimage hn)
    exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  let i : Fin g := ⟨0, hg⟩
  have hs : visibilities w A ⊆ Set.Icc 0 (1 / w i) :=
    fun _ he => ⟨he.1.1, (le_div_iff₀ (hw i)).mpr (he.1.2 i)⟩
  exact (isCompact_Icc.of_isClosed_subset h hs).isGreatest_sSup ⟨_, universal hg hw ha⟩

end QubitSettings.Companion
