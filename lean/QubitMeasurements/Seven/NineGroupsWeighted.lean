import QubitMeasurements.Seven.NineGroupsLift

/-! The four-group certificate permits unequal weight shares within a group. -/

namespace QubitSettings.Seven.Census.Thirteen.NineGroups

open SixContacts A4 Interpolation
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {n : ℕ} {x : Idx → V3} {w : Fin n → ℝ}

variable {A : Data n}

def Weighted (p : Payment) (A : Data n) (z : Fin n → ℤ) (g : Finset (Fin n)) (b : ℤ) : Prop :=
  0 < p.den ∧
  (∀ i j, i ≠ j → entry p.rows i j = p.den * ∑ a ∈ g, z a * A.form a i j) ∧
  3 * (∑ i, entry p.rows i i) ≤ p.den * ((∑ a ∈ g, z a * (9 * (A.mass a : ℤ) - A.credit a)) - b)

instance (p : Payment) (A : Data n) (z : Fin n → ℤ) (g : Finset (Fin n)) (b : ℤ) :
    Decidable (Weighted p A z g b) := by unfold Weighted; infer_instance

theorem joint_loss {p : Payment} {z : Fin n → ℤ} {g : Finset (Fin n)} {b : ℤ} (hp : Weighted p A z g b)
    (h : Expansion A x w) {u : Idx → V3} (hu : Directions x u) :
    (b : ℝ) ≤ ∑ a ∈ g, (z a : ℝ) * free A u a := by
  have hd : 0 < (p.den : ℝ) := by exact_mod_cast hp.1
  have hh : 3 * (∑ i, (entry p.rows i i : ℝ)) ≤
      (p.den : ℝ) * ((∑ a ∈ g, (z a : ℝ) * (9 * (A.mass a : ℝ) - (A.credit a : ℝ))) - b) := by
    exact_mod_cast hp.2.2
  have he (i j : Idx) :
      (entry p.rows i j : ℝ) * inner ℝ (u i) (u j) =
      (if j = i then (entry p.rows i i : ℝ) else 0) +
        (p.den : ℝ) * (∑ a ∈ g, (z a : ℝ) * (A.form a i j : ℝ) * inner ℝ (u i) (u j)) := by
    by_cases e : j = i
    · subst j
      simp [h.diagonal,hu.unit]
    rw [if_neg e,hp.2.1 i j (Ne.symm e),zero_add,← Finset.sum_mul]
    push_cast
    ring
  have hb := entry_nonneg p.rows u
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    ← Finset.mul_sum] at hb
  have hc : (∑ i, ∑ j, ∑ a ∈ g, (z a : ℝ) * (A.form a i j : ℝ) * inner ℝ (u i) (u j)) =
      ∑ a ∈ g, (z a : ℝ) * q A u a := by
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Idx)) (t := g)]
    simp only [q,Finset.mul_sum,mul_assoc]
  rw [hc] at hb
  apply le_of_mul_le_mul_left _ hd
  have eq (i : Fin n) : (z i : ℝ) * free A u i =
      3 * ((z i : ℝ) * q A u i) + (z i : ℝ) * (9 * (A.mass i : ℝ) - (A.credit i : ℝ)) := by
    unfold free ordinary
    ring
  simp only [eq,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [hh,hb]

def cost (d : Fin n → ℤ) (w : Fin n → ℝ) (i : Fin n) : ℝ := w i * (d i : ℝ)

def FourCut (A : Data n) (d : Fin n → ℤ) (r : List (Row 7)) (i j k l : Fin n) : Prop :=
  (∀ l, entry r l l ≤ 100000000) ∧
  ∀ t, 1044240000 * (A.mass t : ℤ) ≤ 4 * price A r t + 153680000 *
    (4 * A.credit t + (if t = i then d i else 0) +
      (if t = j then d j else 0) + (if t = k then d k else 0) + (if t = l then d l else 0))

instance (A : Data n) (d : Fin n → ℤ) (r : List (Row 7)) (i j k l : Fin n) :
    Decidable (FourCut A d r i j k l) := by unfold FourCut; infer_instance

theorem four_bound {r : List (Row 7)} {d : Fin n → ℤ} {i j k l : Fin n} (hr : FourCut A d r i j k l)
    (h : Expansion A x w) :
    104424 * total A w ≤ 40000 * (∑ l, ‖x l‖^2) + 15368 * (4 * fees A w + cost d w i + cost d w j + cost d w k + cost d w l) := by
  have ht : (∑ l, (entry r l l : ℝ) * ‖x l‖^2) ≤
      100000000 * ∑ l, ‖x l‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast hr.1 l
  have hv (t) : 1044240000 * (A.mass t : ℝ) ≤ 4 * (price A r t : ℝ) + 153680000 *
      (4 * (A.credit t : ℝ) + (if t = i then (d i : ℝ) else 0) +
        (if t = j then (d j : ℝ) else 0) + (if t = k then (d k : ℝ) else 0) + (if t = l then (d l : ℝ) else 0)) := by
    exact_mod_cast hr.2 t
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun t _ => mul_le_mul_of_nonneg_left (hv t) (h.pos t))
  simp only [mul_left_comm (w _) 1044240000,mul_left_comm (w _) 153680000,mul_left_comm (w _) 4,
    mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,← Finset.mul_sum] at hs
  unfold total fees cost
  linarith only [hs,ht,h.cross_bound r]

structure Four (A : Data n) (d z : Fin n → ℤ) (S T U V : Finset (Fin n)) : Prop where
  s : S.Nonempty
  t : T.Nonempty
  u : U.Nonempty
  v : V.Nonempty
  st : Disjoint S T
  stu : Disjoint (S ∪ T) U
  stuv : Disjoint (S ∪ T ∪ U) V
  rates : ∀ i, 0 ≤ d i ∧ 0 ≤ z i ∧ d i * z i = 12
  credit : ∀ i, 0 ≤ A.credit i
  basic : ∀ a, ∃ p, Valid p A {a} 0
  one : ∃ p, Weighted p A z S 3
  two : ∃ p, Weighted p A z T 3
  three : ∃ p, Weighted p A z U 3
  four : ∃ p, Weighted p A z V 3
  cuts : ∀ i ∈ S, ∀ j ∈ T, ∀ k ∈ U, ∀ l ∈ V, ∃ r, FourCut A d r i j k l

variable {d z : Fin n → ℤ}

theorem weighted_min (h : Expansion A x w) {u : Idx → V3} (hu : Directions x u)
    (hp : ∀ i, 0 ≤ free A u i) (hz : ∀ i, 0 ≤ d i ∧ 0 ≤ z i ∧ d i * z i = 12)
    {S : Finset (Fin n)} (hg : ∃ p, Weighted p A z S 3)
    {j : Fin n} (hj : ∀ i ∈ S, cost d w j ≤ cost d w i) :
    cost d w j ≤ 4 * ∑ i ∈ S, w i * free A u i := by
  obtain ⟨p,hh⟩ := hg
  have ht : 3 ≤ ∑ i ∈ S, (z i : ℝ) * free A u i := by simpa using joint_loss hh h hu
  have h0 : 0 ≤ cost d w j :=
    mul_nonneg (h.pos _) (by exact_mod_cast (hz j).1)
  have h1 := mul_le_mul_of_nonneg_left ht h0
  rw [Finset.mul_sum] at h1
  have h2 : (∑ i ∈ S, cost d w j * ((z i : ℝ) * free A u i)) ≤
      12 * ∑ i ∈ S, w i * free A u i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    refine (mul_le_mul_of_nonneg_right (hj i hi)
      (mul_nonneg (by exact_mod_cast (hz i).2.1 : 0 ≤ (z i : ℝ)) (hp i))).trans ?_
    have hi' : (d i : ℝ) * z i = 12 := by exact_mod_cast (hz i).2.2
    unfold cost
    exact le_of_eq (by linear_combination w i * free A u i * hi')
  linarith only [h1,h2]

set_option maxHeartbeats 1200000 in
theorem Four.strict {S T U V : Finset (Fin n)} (c : Four A d z S T U V)
    (h : Expansion A x w) : normSum x < benchmark := by
  by_contra! ha
  obtain ⟨u,hu⟩ := directions_exist x
  have hp (a) : 0 ≤ free A u a := by
    obtain ⟨p,hh⟩ := c.basic a
    simpa using paid hh h hu
  obtain ⟨i,hi,hwi⟩ := Finset.exists_min_image S (cost d w) c.s
  obtain ⟨j,hj,hwj⟩ := Finset.exists_min_image T (cost d w) c.t
  obtain ⟨k,hk,hwk⟩ := Finset.exists_min_image U (cost d w) c.u
  obtain ⟨l,hl,hwl⟩ := Finset.exists_min_image V (cost d w) c.v
  have hn : cost d w i + cost d w j + cost d w k + cost d w l ≤
      4 * ∑ a, w a * free A u a := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (S ∪ T ∪ U ∪ V)) (fun t _ _ => mul_nonneg (h.pos t) (hp t)))
      (by norm_num : (0:ℝ) ≤ 4))
    rw [Finset.sum_union c.stuv,Finset.sum_union c.stu,Finset.sum_union c.st]
    simp only [mul_add]
    exact add_le_add (add_le_add (add_le_add
      (weighted_min h hu hp c.rates c.one hwi)
      (weighted_min h hu hp c.rates c.two hwj))
      (weighted_min h hu hp c.rates c.three hwk))
      (weighted_min h hu hp c.rates c.four hwl)
  have he : (∑ a, w a * free A u a) =
      3 * (∑ a, w a * ordinary A u a) - fees A w := by
    simp only [free,fees,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    simp only [mul_left_comm]
  obtain ⟨r,hr⟩ := c.cuts i hi j hj k hk l hl
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ha) 2
  have hf := h.frame hu
  unfold originalBudget at hf
  have hpos : 0 ≤ fees A w := Finset.sum_nonneg fun a _ =>
    mul_nonneg (h.pos a) (by exact_mod_cast c.credit a)
  have h0 : 0 ≤ ∑ a, w a * free A u a := Finset.sum_nonneg fun a _ => mul_nonneg (h.pos a) (hp a)
  linarith only [hs,h.trace,hn,he,hf,four_bound hr h,hpos,h0]

variable {a : Fin 11} {m : ℕ} {f : Family n a m}

theorem Reads.four_bound {S T U V : Finset (Fin n)} {k : ℕ}
    (hr : Reads A f) (c : Four A d z S T U V) (key : Place)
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
