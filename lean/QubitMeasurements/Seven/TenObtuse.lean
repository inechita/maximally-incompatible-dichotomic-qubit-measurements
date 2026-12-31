import QubitMeasurements.Seven.CensusWalkGap

/-!
# Disjoint blocks with a common inward probe

Orient all seven columns by a tight word. Four nonempty blocks of them
point strictly inward above R 6. For each pair of blocks we can switch
some outside signs so that flipping either block gives a tight word.
The other two corners of the square satisfy the cap, making the block
sums pairwise obtuse. They would be independent in three dimensions.
-/

open scoped RealInnerProductSpace

namespace QubitSettings.Seven.Census.Deletion.Ten.Obtuse

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Fin 7

/-- Read the low seven bits in the same order as Slack.word. -/
def row (s : ℕ) (i : I) : ℤˣ := if s.testBit (6 - i.val) then -1 else 1

def normalized (s : ℕ) : ℕ :=
  let v := s % 128
  if v < 64 then v else 127 - v

/-- Bits 0–5 give the common contact. The next four seven-bit slots
are the blocks, then the six outside flips in lexicographic order. -/
def slot (w i : ℕ) := (w >>> (6 + 7*i)) % 128

def edge (k t a b r : ℕ) : Bool :=
  (r &&& a == 0) && (r &&& b == 0) && ((r ^^^ a) &&& b == 0) &&
    k.testBit (normalized (t ^^^ r ^^^ a)) && k.testBit (normalized (t ^^^ r ^^^ b))

def checks (k w : ℕ) : Bool :=
  let t := w % 64
  let a := slot w 0
  let b := slot w 1
  let c := slot w 2
  let d := slot w 3
  (k.testBit t && a != 0 && b != 0 && c != 0 && d != 0) &&
    (edge k t a b (slot w 4) && edge k t a c (slot w 5) && edge k t a d (slot w 6)) &&
    (edge k t b c (slot w 7) && edge k t b d (slot w 8) && edge k t c d (slot w 9))

set_option maxHeartbeats 1000000 in
theorem normalized_eq (s : ℕ) : normalized s = (Transport.encode (row s)).val := by
  have small : ∀ v : Fin 128, (if v.val < 64 then v.val else 127 - v.val) =
      (Transport.encode (row v.val)).val := by decide +kernel
  have e : row (s % 128) = row s := by
    funext i
    have h : 6 - i.val < 7 := by omega
    change row (s % 2^7) i = row s i
    simp only [row,Nat.testBit_mod_two_pow,h,decide_true,Bool.true_and]
  have hx := small ⟨s % 128,Nat.mod_lt _ (by decide)⟩
  change normalized s = (Transport.encode (row (s % 128))).val at hx
  rw [e] at hx
  exact hx

noncomputable def vec (x : I → V) (s : ℕ) : V := ∑ i, row s i • x i

noncomputable def block (x : I → V) (t a : ℕ) : V :=
  ∑ i : I, if a.testBit (6 - i.val) then row t i • x i else 0

variable {x : I → V} {k w t a b r : ℕ}

/-- The proof needs only the specified tight words, so additional ties are allowed. -/
theorem tight (ht : ∀ s ∈ unpack k, Slack.deficit x s = 0)
    {s : ℕ} (hs : k.testBit (normalized s) = true) : ‖vec x s‖ ^ 2 = 1 := by
  rw [normalized_eq] at hs
  have e := ht _ (mem.mpr hs)
  rw [ContactRank.defect,sub_eq_zero] at e
  exact e.symm

theorem flip (x : I → V) (t : ℕ) (h : r &&& a = 0) :
    vec x (t ^^^ r ^^^ a) = vec x (t ^^^ r) - (block x t a + block x t a) := by
  unfold vec block
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := congrArg (fun z : ℕ => z.testBit (6 - i.val)) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at e
  simp only [row,Nat.testBit_xor]
  cases ha : a.testBit (6 - i.val) <;> cases hr : r.testBit (6 - i.val) <;>
    cases hu : t.testBit (6 - i.val) <;> simp [ha,hr,Units.smul_def] at e ⊢

theorem corner (y u v : V) (h : ‖y‖ ≤ 1) (hs : ‖y - (u+u) - (v+v)‖ ≤ 1)
    (hu : ‖y - (u+u)‖ ^ 2 = 1) (hv : ‖y - (v+v)‖ ^ 2 = 1) : ⟪u,v⟫ ≤ 0 := by
  have e : ‖y‖ ^ 2 - ‖y - (u+u)‖ ^ 2 - ‖y - (v+v)‖ ^ 2 +
      ‖y - (u+u) - (v+v)‖ ^ 2 = 8 * ⟪u,v⟫ := by
    simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_sub_left,
      inner_add_right,inner_sub_right,real_inner_comm u v]
    ring
  linarith only [e,hu,hv,pow_le_pow_left₀ (norm_nonneg _) h 2,
    pow_le_pow_left₀ (norm_nonneg _) hs 2]

theorem edge_sound (hc : maxSignedSum x ≤ 1)
    (ht : ∀ s ∈ unpack k, Slack.deficit x s = 0) (h : edge k t a b r = true) :
    ⟪block x t a, block x t b⟫ ≤ 0 := by
  simp only [edge,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc'⟩,h1⟩,h2⟩ := h
  have cap (s : ℕ) : ‖vec x s‖ ≤ 1 := maxSignedSum_le_iff.mp hc (row s)
  refine corner (vec x (t ^^^ r)) _ _ (cap _) ?_ ?_ ?_
  · rw [← flip x t ha,Nat.xor_assoc t r a,← flip x t hc']
    exact cap _
  · rw [← flip x t ha]
    exact tight ht h1
  · rw [← flip x t hb]
    exact tight ht h2

theorem faces (hc : maxSignedSum x ≤ 1) (hg : R 6 < normSum x)
    (ht : ∀ s ∈ unpack k, Slack.deficit x s = 0) {t : Fin 64} (h : k.testBit t.val = true)
    (a : Fin 128) (ha : a.val ≠ 0) : 0 < ⟪block x t.val a.val, Parallel.probe x t⟫ := by
  have hm := (ContactRank.exact_contacts x t).mp (ht t (mem.mpr h))
  have hp (i : I) : 0 < ⟪row t.val i • x i, Parallel.probe x t⟫ :=
    ContactRank.inward hc (gap_nonzero hc hg) hm i
  have small : ∀ s : Fin 128, s.val ≠ 0 → ∃ i : I, s.val.testBit (6 - i.val) = true :=
    by decide +kernel
  obtain ⟨j,hj⟩ := small a ha
  rw [block,sum_inner]
  apply Finset.sum_pos'
  · intro i _
    split
    · exact (hp i).le
    · simp
  · exact ⟨j,Finset.mem_univ _,by rw [if_pos hj]; exact hp j⟩

theorem impossible {y u v p q : V}
    (hu : 0 < ⟪u,y⟫) (hv : 0 < ⟪v,y⟫) (hp : 0 < ⟪p,y⟫) (hq : 0 < ⟪q,y⟫)
    (huv : ⟪u,v⟫ ≤ 0) (hup : ⟪u,p⟫ ≤ 0) (huq : ⟪u,q⟫ ≤ 0)
    (hvp : ⟪v,p⟫ ≤ 0) (hvq : ⟪v,q⟫ ≤ 0) (hpq : ⟪p,q⟫ ≤ 0) : False := by
  have hl : LinearIndependent ℝ ![u,v,p,q] := by
    refine ContactRank.independence _ y ?_ ?_
    · intro i
      fin_cases i <;> first | exact hu | exact hv | exact hp | exact hq
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | assumption | (rw [real_inner_comm]; assumption)
  simpa using hl.fintype_card_le_finrank

theorem le_six (h : checks k w = true) (hc : maxSignedSum x ≤ 1)
    (ht : ∀ s ∈ unpack k, Slack.deficit x s = 0) : normSum x ≤ R 6 := by
  by_contra! hg
  simp only [checks,Bool.and_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨ht',ha⟩,hb⟩,hc'⟩,hd⟩,⟨⟨hab,hac⟩,had⟩⟩,⟨⟨hbc,hbd⟩,hcd⟩⟩ := h
  have pos (j : ℕ) (hj : slot w j ≠ 0) :=
    faces hc hg ht (t := ⟨w % 64,Nat.mod_lt _ (by decide)⟩) ht'
      ⟨slot w j,Nat.mod_lt _ (by decide)⟩ hj
  exact impossible (pos 0 ha) (pos 1 hb) (pos 2 hc') (pos 3 hd)
    (edge_sound hc ht hab) (edge_sound hc ht hac) (edge_sound hc ht had)
    (edge_sound hc ht hbc) (edge_sound hc ht hbd) (edge_sound hc ht hcd)

theorem strict {k w : ℕ} (h : checks k w = true) {x : I → V}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (unpack k)) :
    normSum x < benchmark :=
  (le_six h hc (fun s hs => (he s).mpr hs)).trans_lt six_lt_benchmark

end QubitSettings.Seven.Census.Deletion.Ten.Obtuse
