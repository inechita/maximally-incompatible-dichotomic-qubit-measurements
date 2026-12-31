import QubitMeasurements.Seven.LossExchange

/-! Read a signed frame on the actual native generators. Strict positivity
of the coefficients is obtained from the exact mask before any exchanges. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts A4 Interpolation NineGroups
noncomputable section
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "J" => Fin 7
variable {n N : ℕ} {x : J → V3} {w : Fin n → ℝ}
open MarkedPair (scaled size scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum
  eta eta_range length_bound)
variable {B : Data n} {C D E : Finset (Fin n)}
set_option maxHeartbeats 1500000

variable {a : Fin 11} {m : ℕ} {f : Family n a m} {chart : Place}

structure Marking (B : Data n) (f : Family n a m) (chart : Place) : Prop where
  diagonal : ∀ i j, B.form i j j = 0
  directions : ∀ i j : J, i ≠ j → ∀ t,
    (chart.d i : ℤ) * (chart.d j : ℤ) *
      f.directions t (chart.σ i) (chart.σ j) = -B.form t i j
  mass : ∀ i, (∑ t : Fin 64, Thirteen.digit (f.slack i) t) = 16 * B.mass i

theorem marked (hf : Marking B f chart) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained a m)) :
    ∃ w, (∀ i, 0 < w i) ∧ Expansion B (Transport.switch chart.σ chart.d x) w := by
  obtain ⟨c,hp,hg⟩ := f.gram hc he
  let v := fun t => c (f.points t) / 8
  have hv (t) : 0 < v t := div_pos
    (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))) (by norm_num)
  refine ⟨v,hv,fun i => (hv i).le,hf.diagonal,?_,?_⟩
  · simp only [Transport.switch,norm_units_zsmul]
    rw [Equiv.sum_comp chart.σ (fun i => ‖x i‖ ^ 2),hg.trace,Thirteen.Family.family,
      Finset.sum_image f.injective.injOn]
    have hs : (∑ t, c (f.points t) * ∑ u, f.points t u) / 64 = 2 * NineGroups.total B v := by
      rw [Finset.sum_div,NineGroups.total,Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hm : ∑ u, f.points t u = 16 * (B.mass t : ℝ) := by
        unfold Thirteen.Family.points Thirteen.point
        exact_mod_cast hf.mass t
      rw [hm]
      unfold v
      ring
    rw [hs]
    ring
  · intro i j hij
    have ho : inner ℝ (x (chart.σ i)) (x (chart.σ j)) =
        ∑ t, v t * (f.directions t (chart.σ i) (chart.σ j) : ℝ) :=
      (f.of_expansion hg _ _).trans (if_neg (chart.σ.injective.ne hij))
    simp only [Transport.switch,Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,
      real_inner_smul_left,real_inner_smul_right]
    rw [ho,Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hdir : ((chart.d i : ℤ) : ℝ) * ((chart.d j : ℤ) : ℝ) *
        (f.directions t (chart.σ i) (chart.σ j) : ℝ) =
        -(B.form t i j : ℝ) := by exact_mod_cast hf.directions i j hij t
    linear_combination v t * hdir

theorem marked_bound (hf : Marking B f chart) (hb : Body B) (hp : Ready B Finset.univ)
    {k : ℕ} (key : Place) (hk : Transport.mask key.σ key.d (retained a m) = unpack k)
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
  obtain ⟨w,hw,hh⟩ := marked hf ((h₁.cap.trans h₂.cap).trans_le hc) hy
  have h₃ := Transport.switch_related chart.σ chart.d y
  have hm := hp hh (gap_of_positive hb hw) (fun i hi => (hi (Finset.mem_univ i)).elim)
  exact (h₃.length.trans (h₁.length.trans h₂.length)).symm.trans_lt hm

end

end QubitSettings.Seven.Census.Thirteen.Loss
