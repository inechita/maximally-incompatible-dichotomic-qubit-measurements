import QubitMeasurements.Seven.ActiveRankSieve

/-! One extreme optimizer passes all four finite tests. No universal lower bound on the number of contacts of unselected optimizers is required. The contact mask includes all ties. -/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.ContactRank

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → E}

open Thirteen.SixContacts (AtMax)
open Thirteen.Rectangle (normalize normalize_spec)
open CubeWinner (Carries)

/-- Strict realization of these words by open half-spaces in a single arrangement. -/
def Realized (S : Finset (Fin 64)) : Prop :=
  ∃ z : Fin 7 → E, ∀ t ∈ S, ∃ u : E, ∀ i, 0 < ⟪Slack.word t i • z i,u⟫

theorem realized (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) :
    Realized (contacts x) :=
  ⟨x,fun t ht => ⟨Parallel.probe x t,inward hf (nonzero_of_optimal hf hl) ht⟩⟩

theorem selected :
    ∃ x : Fin 7 → E, maxSignedSum x = 1 ∧ normSum x = R 7 ∧ ExtremeGram x ∧
      Submodule.span ℝ (Set.range x) = ⊤ ∧ (∀ i, x i ≠ 0) ∧
      Transport.Exact x (contacts x) ∧ Passes (contacts x) ∧ Realized (contacts x) := by
  obtain ⟨y,hf,hl,he⟩ := exists_extreme (g := 7)
  exact ⟨y,CubeWinner.optimizer_cap hf hl,hl,he,full_span hf hl,
    nonzero_of_optimal hf hl,exact_contacts y,passes hf hl (twelve hf hl he),realized hf hl⟩

theorem necessary {S : Finset (Fin 64)} (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (hs : Transport.Exact x S) (h : 12 ≤ S.card) : Passes S ∧ Realized S := by
  have he : S = contacts x := Finset.ext fun t => (hs t).symm.trans (exact_contacts x t)
  subst S
  exact ⟨passes hf hl h,realized hf hl⟩

theorem signed {S : Finset (Fin 64)} (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) (hs : Transport.Exact x S)
    (h : 12 ≤ S.card) : Passes (Transport.mask σ d S) ∧ Realized (Transport.mask σ d S) := by
  obtain ⟨y,⟨hy,he⟩,hm⟩ := (Transport.optimal_iff σ d S).mp ⟨x,⟨hf,hl⟩,hs⟩
  exact necessary hy he hm (by rwa [Transport.card_mask])

theorem selected_signed :
    ∃ x : Fin 7 → E, maxSignedSum x = 1 ∧ normSum x = R 7 ∧ ExtremeGram x ∧
      ∀ (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ),
        Passes (Transport.mask σ d (contacts x)) ∧ Realized (Transport.mask σ d (contacts x)) := by
  obtain ⟨y,hc,hl,he,_,_,ht,hp,_⟩ := selected
  exact ⟨y,hc,hl,he,fun σ d => signed σ d hc.le hl ht hp.1⟩

theorem signed_ratio {S : Finset (Fin 64)} (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (hl : normSum x / maxSignedSum x = R 7) (hm : AtMax x S) (h : 12 ≤ S.card) :
    Passes (Transport.mask σ d S) ∧ Realized (Transport.mask σ d S) := by
  obtain ⟨hc,hs,he⟩ := normalize_spec hx hm
  exact signed σ d hc (he.trans hl) hs h

theorem contacts_max (hc : maxSignedSum x = 1) : AtMax x (contacts x) := by
  intro t
  unfold contacts
  rw [hc, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

/-- A strict counterexample to the benchmark, if any, has a selected representative
with all the contact filters. Equality on another face is left possible here. -/
theorem alternative :
    (∃ x : Fin 7 → E, maxSignedSum x ≤ 1 ∧ normSum x = R 7 ∧ Carries x) ∨
    (∃ x : Fin 7 → E, maxSignedSum x = 1 ∧ normSum x = R 7 ∧ ExtremeGram x ∧
      Passes (contacts x) ∧ Realized (contacts x) ∧ ¬ Carries x ∧ benchmark < normSum x) := by
  obtain ⟨y,hc,hl,he,_,_,_,hp,hr⟩ := selected
  rcases benchmark_le_R.eq_or_lt with h | h
  · exact .inl (CubeWinner.value_iff.mp (h.symm.trans benchmark_eq))
  have hn : ¬ Carries y := fun hw => h.ne (CubeWinner.winning_optimizer hc.le hl hw).1.symm
  exact .inr ⟨y,hc,hl,he,hp,hr,hn,hl.symm ▸ h⟩

theorem value_iff :
    R 7 = 4 / 3 + 1 / √3 ↔
      ∀ x : Fin 7 → E, maxSignedSum x = 1 → ExtremeGram x →
        Passes (contacts x) → Realized (contacts x) → ¬ Carries x → normSum x ≤ benchmark := by
  constructor
  · intro he y hc _ _ _ _
    exact ((isGreatest_R 7).2 ⟨y,hc.le,rfl⟩).trans_eq (he.trans benchmark_eq.symm)
  · intro b
    rcases alternative with h | ⟨y,hc,_,he,hp,hr,hn,hg⟩
    · exact CubeWinner.value_iff.mpr h
    · exact (hg.not_ge (b y hc he hp hr hn)).elim

theorem ratio_iff :
    R 7 = 4 / 3 + 1 / √3 ↔
      ∀ (x : Fin 7 → E) (S : Finset (Fin 64)), x ≠ 0 → AtMax x S →
        Passes S → Realized S → ¬ Carries (normalize x) → normSum x / maxSignedSum x ≤ benchmark := by
  constructor
  · intro he y S hy hm _ _ _
    obtain ⟨hc,_,hl⟩ := normalize_spec hy hm
    rw [← hl]
    exact ((isGreatest_R 7).2 ⟨_,hc,rfl⟩).trans_eq (he.trans benchmark_eq.symm)
  · intro b
    apply value_iff.mpr
    intro y hc _ hp hr hn
    have hy : y ≠ 0 := by
      intro hz
      have h : maxSignedSum y ≤ 0 := maxSignedSum_le_iff.mpr (by intro ε; simp [hz])
      linarith only [hc,h]
    have e : normalize y = y := by
      funext i
      change (maxSignedSum y)⁻¹ • y i = y i
      rw [hc,inv_one,one_smul]
    have h := b y _ hy (contacts_max hc) hp hr (by rwa [e])
    rwa [hc,div_one] at h

end QubitSettings.Seven.Census.ContactRank
