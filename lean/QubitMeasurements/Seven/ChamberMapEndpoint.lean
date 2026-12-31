import QubitMeasurements.Seven.ChamberMapPart7

/-! Coverage of every strictly realized set. The original optimizer may be degenerate, and the exact mask retains every tied maximizer. Only the selected extreme optimizer needs the lower contact count. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

open Transport (mask Exact)
open ContactRank (Passes Realized contacts)
open Thirteen.SixContacts (AtMax)
open Thirteen.Rectangle (normalize_spec)

theorem exhaustive_regions : Region 0 0 :=
  (combine (n := 0) (q := 0)
    (combine (n := 1) (q := 0)
    (combine (n := 2) (q := 0)
    (combine (n := 3) (q := 0)
    (combine (n := 4) (q := 0)
    (combine (n := 5) (q := 0)
    (combine (n := 6) (q := 0) branch_7_0 branch_7_64) branch_6_32) branch_5_16)
    (combine (n := 4) (q := 8)
    (combine (n := 5) (q := 8) branch_6_8 branch_6_40) branch_5_24))
    (combine (n := 3) (q := 4) branch_4_4
    (combine (n := 4) (q := 12)
    (combine (n := 5) (q := 12) branch_6_12 branch_6_44) branch_5_28)))
    (combine (n := 2) (q := 2) branch_3_2
    (combine (n := 3) (q := 6) branch_4_6
    (combine (n := 4) (q := 14) branch_5_14 branch_5_30))))
    (combine (n := 1) (q := 1)
    (combine (n := 2) (q := 1)
    (combine (n := 3) (q := 1)
    (combine (n := 4) (q := 1) branch_5_1 branch_5_17) branch_4_9) branch_3_5)
    (combine (n := 2) (q := 3)
    (combine (n := 3) (q := 3)
    (combine (n := 4) (q := 3) branch_5_3
    (combine (n := 5) (q := 19) branch_6_19 branch_6_51)) branch_4_11)
    (combine (n := 3) (q := 7)
    (combine (n := 4) (q := 7) branch_5_7
    (combine (n := 5) (q := 23) branch_6_23 branch_6_55))
    (combine (n := 4) (q := 15) branch_5_15
    (combine (n := 5) (q := 31) branch_6_31
    (combine (n := 6) (q := 63) branch_7_63 branch_7_127)))))))

/-- Strict simultaneous realization suffices, regardless of contact count. -/
theorem chamber_coverage {S : Finset (Fin 64)} (h : Realized S) : Covered S :=
  realize exhaustive_regions h

/-- The original strict probes and four filters are preserved on the placed mask. -/
theorem placed_optimizer {x : Cols} {S : Finset (Fin 64)}
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) (hs : Exact x S)
    (hc : 12 ≤ S.card) :
    ∃ (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (a : Fin 11),
      mask σ d S ⊆ (template a).toFinset ∧ Passes (mask σ d S) ∧ Realized (mask σ d S) := by
  obtain ⟨σ,d,a,ha⟩ := chamber_coverage (ContactRank.necessary hf hl hs hc).2
  exact ⟨σ,d,a,ha,ContactRank.signed σ d hf hl hs hc⟩

theorem signed {x : Cols} {S : Finset (Fin 64)} (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) (hs : Exact x S) :
    Covered (mask σ d S) := by
  obtain ⟨y,⟨hy,he⟩,hm⟩ := (Transport.optimal_iff σ d S).mp ⟨x,⟨hf,hl⟩,hs⟩
  have eq : mask σ d S = contacts y :=
    Finset.ext fun t => (hm t).symm.trans (ContactRank.exact_contacts y t)
  rw [eq]
  exact chamber_coverage (ContactRank.realized hy he)

theorem signed_ratio {x : Cols} {S : Finset (Fin 64)} (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (hl : normSum x / maxSignedSum x = R 7) (hm : AtMax x S) :
    Covered (mask σ d S) := by
  obtain ⟨hc,hs,he⟩ := normalize_spec hx hm
  exact signed σ d hc (he.trans hl) hs

theorem selected_in_table :
    ∃ (x : Cols) (a : Fin 11), maxSignedSum x = 1 ∧ normSum x = R 7 ∧
      contacts x ⊆ (template a).toFinset ∧ Passes (contacts x) ∧ Realized (contacts x) := by
  obtain ⟨x,hf,hl,_,_,_,hs,hp,_⟩ := ContactRank.selected
  obtain ⟨σ,d,a,ha,hm,hr⟩ := placed_optimizer hf.le hl hs hp.1
  obtain ⟨y,⟨hy,he⟩,ht⟩ := (Transport.optimal_iff σ d _).mp ⟨x,⟨hf.le,hl⟩,hs⟩
  have eq : mask σ d (contacts x) = contacts y :=
    Finset.ext fun t => (ht t).symm.trans (ContactRank.exact_contacts y t)
  rw [eq] at ha hm hr
  exact ⟨y,a,CubeWinner.optimizer_cap hy he,he,ha,hm,hr⟩

theorem bitstring (n : ℕ) (b : ℕ → Bool) :
    ∃ m : ℕ, m < 2^n ∧ ∀ i < n, m.testBit i = b i := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨m,hb,hm⟩ := ih
    have ht := Nat.testBit_lt_two_pow hb
    rw [pow_succ]
    cases e : b n
    · refine ⟨m,by omega,fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact hm i h
      · exact ht.trans e.symm
    · refine ⟨2^n+m,by omega,fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact (Nat.testBit_two_pow_add_gt h m).trans (hm i h)
      · rw [Nat.testBit_two_pow_add_eq,ht,e]
        rfl

theorem retain_subset (l : List (Fin 64)) {S : Finset (Fin 64)} (hs : S ⊆ l.toFinset) :
    ∃ m : ℕ, m < 2^l.length ∧ (retain m l).toFinset = S := by
  let b (i : ℕ) := decide (l[i]?.getD 0 ∉ S)
  obtain ⟨m,hm,hb⟩ := bitstring l.length b
  refine ⟨m,hm,?_⟩
  have bit (i : ℕ) (u : Fin 64) (hi : l[i]? = some u) :
      m.testBit i = decide (u ∉ S) := by
    have hlt : i < l.length := by
      by_contra! h
      simp [List.getElem?_eq_none h] at hi
    rw [hb i hlt]
    simp [b,hi]
  ext t
  rw [List.mem_toFinset,retain,List.mem_filterMap]
  constructor
  · rintro ⟨⟨u,i⟩,hu,he⟩
    have hi : l[i]? = some u := List.mem_zipIdx_iff_getElem?.mp hu
    by_cases e : u ∈ S
    · have eq : u = t := by simpa [bit i u hi,e] using he
      exact eq ▸ e
    · simp [bit i u hi,e] at he
  · intro ht
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp (hs ht))
    exact ⟨(t,i),List.mem_zipIdx_iff_getElem?.mpr hi,by simp [bit i t hi,ht]⟩

/-- Use the original deletion-bit convention, with zero retaining a word. -/
theorem selected_deletion :
    ∃ (x : Cols) (a : Fin 11) (m : ℕ), m < 2^22 ∧ maxSignedSum x = 1 ∧ normSum x = R 7 ∧
      Exact x (retain m (template a)).toFinset ∧ Passes (retain m (template a)).toFinset ∧
      Realized (retain m (template a)).toFinset := by
  obtain ⟨x,a,hc,hl,ha,hp,hr⟩ := selected_in_table
  obtain ⟨m,hm,he⟩ := retain_subset _ ha
  rw [Interpolation.template_size] at hm
  exact ⟨x,a,m,hm,hc,hl,he.symm ▸ ContactRank.exact_contacts x,he.symm ▸ hp,he.symm ▸ hr⟩

theorem table_value_iff :
    R 7 = 4 / 3 + 1 / √3 ↔
      ∀ (x : Cols) (a : Fin 11), maxSignedSum x = 1 →
        contacts x ⊆ (template a).toFinset → Passes (contacts x) → Realized (contacts x) →
        normSum x ≤ benchmark := by
  constructor
  · intro h x _ hc _ _ _
    exact ((isGreatest_R 7).2 ⟨x,hc.le,rfl⟩).trans_eq (h.trans benchmark_eq.symm)
  · intro b
    obtain ⟨x,a,hc,hl,ha,hp,hr⟩ := selected_in_table
    exact (le_antisymm (hl.symm.le.trans (b x a hc ha hp hr)) benchmark_le_R).trans benchmark_eq

end QubitSettings.Seven.Census.Arrangement
