import QubitMeasurements.Seven.FourteenDim
import QubitMeasurements.Seven.FourteenPlan

/-!
# Soundness of pivot trees

At a node we need nonnegativity only on the rows still eligible to
become pivots. A minimum of zero is allowed. Ties may be resolved by
any minimizing child. Regardless of the minimum value, one more
independent equation is imposed on the residual subspace.
-/

namespace QubitSettings.Seven.Census.Fourteen

open Cone

def Generated (R : Finset Vec) (x : Vec) : Prop :=
  ∃ c : Vec → ℝ, (∀ r ∈ R, 0 ≤ c r) ∧ x = ∑ r ∈ R, c r • r

theorem Generated.add_back {R : Finset Vec} {x r : Vec} {b : ℝ}
    (h : Generated R (x - b • r)) (hr : r ∈ R) (hb : 0 ≤ b) : Generated R x := by
  classical
  obtain ⟨c, hc, hx⟩ := h
  refine ⟨fun u => c u + if u = r then b else 0, fun u hu =>
    add_nonneg (hc u hu) (ite_nonneg hb le_rfl), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ← hx]
  rw [Finset.sum_eq_single_of_mem r hr]
  · simp
  · intro u _ hne
    simp [hne]

/-- All earlier zero rows are enforced on a candidate ray. Only the
surviving inequalities will be used on the next level. -/
theorem residual_nonneg {x : Vec} {p : ℕ} {ok : Word → Bool} {rows : List Word}
    {s : Word} (hx : ∀ u, ok u = true → 0 ≤ x u)
    (hp : ∀ u ∈ rows, digit p u = 1)
    (hm : ∀ u ∈ rows, x s ≤ x u) :
    ∀ u, keep ok p rows u = true → 0 ≤ (x - x s • point p) u := by
  intro u hu
  simp only [keep, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hu
  rcases hu with ⟨hy, hz | hr⟩
  · simpa [point, hz] using hx u hy
  · simpa [point, hp u hr] using sub_nonneg.mpr (hm u hr)

theorem verify_sound {n : ℕ} (p : Fin n → ℕ) (R : Finset Vec)
    (hr : ∀ i, point (p i) ∈ R)
    (d : ℕ) (tree : Plan n d) (past : List Word) (ok : Word → Bool)
    (h : verify p d tree past ok = true)
    (L : Space) (hd : Module.finrank ℝ L ≤ d)
    (hl : ∀ i, (∀ t ∈ past, digit (p i) t = 0) → point (p i) ∈ L)
    (x : Vec) (hx : x ∈ L) (hn : ∀ t, ok t = true → 0 ≤ x t) :
    Generated R x := by
  induction d generalizing past ok L x with
  | zero =>
    have hb : L = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    rw [hb, Submodule.mem_bot] at hx
    exact ⟨fun _ => 0, fun _ _ => le_rfl, by simp [hx]⟩
  | succ d ih =>
    change Fin n × List (Word × Plan n d) at tree
    obtain ⟨i, children⟩ := tree
    rw [verify, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.all_eq_true] at h
    have hi := hl i (fun t ht => beq_iff_eq.mp (h.1.2 t ht))
    let rows := children.map Prod.fst
    have hne : rows.toFinset.Nonempty := by
      obtain ⟨b, hb⟩ := List.isEmpty_eq_false_iff_exists_mem.mp h.1.1
      exact ⟨b.1, List.mem_toFinset.mpr (List.mem_map_of_mem hb)⟩
    obtain ⟨s, hs, hm⟩ := Finset.exists_min_image _ x hne
    obtain ⟨⟨s, child⟩, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hstep := h.2 _ hb
    obtain ⟨hok, hone⟩ := hstep.1
    have hone' : point (p i) s = 1 := by simp [point, hone]
    refine Generated.add_back (b := x s) ?_ (hr i) (hn s hok)
    apply ih child (s :: past) (keep ok (p i) rows) hstep.2 (vanish L s)
    · have hlt := drop (t := s) hi (by rw [hone']; exact one_ne_zero)
      omega
    · intro j hj
      refine mem_vanish.mpr ⟨hl j (fun t ht => hj t (List.mem_cons_of_mem _ ht)), ?_⟩
      simp [point, hj s (by simp)]
    · exact mem_vanish.mpr ⟨L.sub_mem hx (L.smul_mem _ hi), by simp [hone']⟩
    · apply residual_nonneg hn _ (fun t ht => hm t (List.mem_toFinset.mpr ht))
      intro t ht
      obtain ⟨b, hb', rfl⟩ := List.mem_map.mp ht
      exact (h.2 b hb').1.2

end QubitSettings.Seven.Census.Fourteen
