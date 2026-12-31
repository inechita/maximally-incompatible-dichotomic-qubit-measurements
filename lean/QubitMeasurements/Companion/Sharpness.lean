import QubitMeasurements.Companion.Ray

/-!
# Recovering sharpness from a common dual witness

A proof of Maley, Lemma 2.2 avoiding deletion parents. Choose coordinate
budgets qᵢ strictly between wᵢ/R and one. Reserve qᵢ |aᵢ| for a bias and
inflate the Bloch component by the reciprocal of the remaining mass.
If the inflated tuple has any support slack, it works at a higher common
visibility. Thus every column seen by an optimal test must be sharp.
-/

noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace QubitSettings.Companion
variable {g : ℕ}

variable {w : Fin g → ℝ} {A : Fin g → B}

def FullSupport (w : Fin g → ℝ) : Prop :=
  ∀ x ∈ cap g, lengthW w x = radius w → ∀ i, x i ≠ 0

lemma weight_lt (hg : 2 ≤ g) (hs : FullSupport w) (i : Fin g) : w i < radius w := by
  refine (weight_le w i).lt_of_ne fun h => ?_
  have he : lengthW w (probe i north) = radius w := by
    rw [← h]
    unfold lengthW
    rw [sum_eq_single i]
    · simp [probe, north_unit]
    · intro j _ hj
      simp [probe, Ne.symm hj]
    · simp
  let j : Fin g := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    unfold j
    split <;> intro h <;> have he := congrArg Fin.val h <;> simp only at he <;> omega
  exact hs _ (probe_mem i north_unit) he j (by simp [probe, hij])

/-- The retained part has norm one only for zero bias and a unit Bloch vector. -/
private lemma reserve {b : B} (hb : Binary b) {q : ℝ} (hq : 0 < q) (hlt : q < 1) :
    ∃ (r : ℝ) (v : V), 0 < r ∧ q * |b.1| + r = 1 ∧ ‖v‖ ≤ 1 ∧
      r • v = b.2 ∧ (‖v‖ = 1 → b = (0, v)) := by
  unfold Binary at hb
  let r := 1 - q * |b.1|
  have hr : 0 < r := by
    have hb1 : |b.1| ≤ 1 := by linarith [norm_nonneg b.2]
    exact sub_pos.mpr ((mul_le_of_le_one_right hq.le hb1).trans_lt hlt)
  have hin : ‖b.2‖ ≤ r := by
    unfold r
    linarith [mul_le_of_le_one_left (abs_nonneg b.1) hlt.le]
  refine ⟨r, r⁻¹ • b.2, hr, by unfold r; ring, ?_, smul_inv_smul₀ hr.ne' _, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr,
      mul_one]
    exact hin
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul,
      div_eq_iff hr.ne', one_mul]
    intro h
    have hz : b.1 = 0 := by
      by_contra hn
      unfold r at h
      linarith [mul_lt_of_lt_one_left (abs_pos.mpr hn) hlt]
    have he : r = 1 := by simp [r, hz]
    rw [he, inv_one, one_smul, ← hz]

theorem sharpness (hg : 2 ≤ g) (hw : ∀ i, 0 < w i) (hs : FullSupport w)
    (ha : ∀ i, Binary (A i)) :
    IsGreatest (visibilities w A) (radius w)⁻¹ ↔
      ∃ x ∈ cap g, lengthW w x = radius w ∧ A = sharp (dir ∘ x) := by
  constructor
  · intro h
    have hg' : 0 < g := by omega
    obtain ⟨j, _, hj⟩ := univ.exists_max_image w ⟨⟨0,hg'⟩,mem_univ _⟩
    obtain ⟨k,hjk,hk⟩ := exists_between (weight_lt hg hs j)
    have hp := (hw j).trans hjk
    have hk' (i) : w i < k := (hj i (mem_univ i)).trans_lt hjk
    choose r u hr hq hu hd he using fun i =>
      reserve (ha i) (div_pos (hw i) hp) ((div_lt_one hp).mpr (hk' i))
    have ht : support w u = radius w := by
      refine (support_le hw hu).eq_of_not_lt fun hlt => ?_
      let t := max k (support w u)
      have hkt : k ≤ t := le_max_left _ _
      have htr : t < radius w := max_lt hk hlt
      have ht0 := hp.trans_le hkt
      have ht' := ray_inv ht0 fun i => (hk' i).le.trans hkt
      apply (inv_lt_inv₀ (hp.trans hk) ht0).mpr htr |>.not_ge
      apply h.2
      refine ⟨ht', realize w _ r ?_ hd ?_⟩
      · intro i
        rw [abs_mul, abs_of_nonneg (mul_nonneg ht'.1 (hw i).le), abs_of_pos (hr i),
          ← hq i]
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rw [← div_eq_inv_mul]
        exact div_le_div_of_nonneg_left (hw i).le hp hkt
      · rw [unbiased_iff _ _ ht'.1, inv_mul_le_iff₀ ht0, mul_one]
        exact le_max_right _ _
    obtain ⟨x,hx,hval⟩ := (support_max w u).1
    have hh := hval.trans ht
    have hl := (score_le hw hu x).antisymm ((radius_max w).2 ⟨x,hx,rfl⟩ |>.trans_eq hh.symm)
    have hx' := hl.symm.trans hh
    refine ⟨x,hx,hx',funext fun i => ?_⟩
    have hn := hs _ hx hx' i
    have hui := score_eq hw hu hl i hn
    exact (he i (hui.symm ▸ dir_unit hn)).trans (by rw [hui]; rfl)
  · rintro ⟨x,hx,hl,rfl⟩
    exact maximizing_sharp (by omega) hw (fun i => dir_unit (hs x hx hl i))
      hx hl (fun _ _ => rfl)

end QubitSettings.Companion
