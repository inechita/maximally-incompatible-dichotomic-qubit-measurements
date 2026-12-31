import QubitMeasurements.Seven.NineGroupsCuts

/-! Three block minima suffice. All choices of a tied minimum are legal. -/

namespace QubitSettings.Seven.Census.Thirteen.NineGroups

open SixContacts A4 Interpolation
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {n : ℕ} {x : Idx → V3} {w : Fin n → ℝ}

variable {A : Data n}

structure Certificate (A : Data n) (S T U : Finset (Fin n)) : Prop where
  s : S.Nonempty
  t : T.Nonempty
  u : U.Nonempty
  st : Disjoint S T
  stu : Disjoint (S ∪ T) U
  credit : ∀ i, 0 ≤ A.credit i
  basic : ∀ a, ∃ p, Valid p A {a} 0
  one : ∃ p, Valid p A S 1
  two : ∃ p, Valid p A T 1
  three : ∃ p, Valid p A U 1
  cuts : ∀ i ∈ S, ∀ j ∈ T, ∀ k ∈ U, ∃ r, Cut A r i j k

theorem minimum (h : Expansion A x w) {u : Idx → V3} (hu : Directions x u)
    (hp : ∀ i, 0 ≤ free A u i) {S : Finset (Fin n)} (hg : ∃ p, Valid p A S 1)
    {j : Fin n} (hj : ∀ i ∈ S, w j ≤ w i) :
    w j ≤ ∑ i ∈ S, w i * free A u i := by
  obtain ⟨p,hh⟩ := hg
  have ht : 1 ≤ ∑ i ∈ S, free A u i := by simpa using paid hh h hu
  calc
    w j ≤ w j * ∑ i ∈ S, free A u i := le_mul_of_one_le_right (h.pos j) ht
    _ = ∑ i ∈ S, w j * free A u i := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hj i hi) (hp i)

theorem Certificate.strict {S T U : Finset (Fin n)} (c : Certificate A S T U)
    (h : Expansion A x w) : normSum x < benchmark := by
  by_contra! ha
  obtain ⟨u,hu⟩ := directions_exist x
  have hp (a) : 0 ≤ free A u a := by
    obtain ⟨p,hh⟩ := c.basic a
    simpa using paid hh h hu
  obtain ⟨i,hi,hwi⟩ := Finset.exists_min_image S w c.s
  obtain ⟨j,hj,hwj⟩ := Finset.exists_min_image T w c.t
  obtain ⟨k,hk,hwk⟩ := Finset.exists_min_image U w c.u
  have hn : w i + w j + w k ≤ ∑ a, w a * free A u a := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ((S ∪ T) ∪ U)) (fun t _ _ => mul_nonneg (h.pos t) (hp t)))
    rw [Finset.sum_union c.stu,Finset.sum_union c.st]
    exact add_le_add (add_le_add (minimum h hu hp c.one hwi) (minimum h hu hp c.two hwj))
      (minimum h hu hp c.three hwk)
  have he : (∑ a, w a * free A u a) =
      3 * (∑ a, w a * ordinary A u a) - fees A w := by
    simp only [free,fees,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    simp only [mul_left_comm]
  obtain ⟨r,hr⟩ := c.cuts i hi j hj k hk
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ha) 2
  have hf := h.frame hu
  unfold originalBudget at hf
  have hpos : 0 ≤ fees A w := Finset.sum_nonneg fun a _ =>
    mul_nonneg (h.pos a) (by exact_mod_cast c.credit a)
  linarith only [hs,h.trace,hn,he,hf,cut_bound hr h,hpos,h.pos i,h.pos j,h.pos k]

end

end QubitSettings.Seven.Census.Thirteen.NineGroups
