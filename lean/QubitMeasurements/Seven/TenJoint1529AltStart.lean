import QubitMeasurements.Seven.TenWeight1956
import QubitMeasurements.Seven.TenRaysBase

/-! Marked-axis reduction for twelve-contact ID 1529. All signs are read
from its native template, and both minima remain available at a tie. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss

set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

section
open Thirteen Rays

def pivots : Pivots 12 where
  seeds := ![seed006,seed007,seed009,seed021,seed022,seed023,seed035,seed040,seed063,seed064,seed157,seed166]
  tree := fork 5 [(15, fork 8 [(49, fork 9 [(50, fork 0 [(35, fork 6 [(59, fork 7 [(60, fork 10 [(30, fork 1 [(19, fork 3 [(39, fork 4 [(23, leaf)])]), (39, fork 2 [(19, fork 4 [(55, leaf)])])])])])]), (39, fork 2 [(19, fork 4 [(55, fork 6 [(27, fork 7 [(37, fork 10 [(26, fork 11 [(35, leaf)])])])])])])])])])]

theorem certified : pivots.Good 1 874257 := by decide +kernel

def nativeFamily : Thirteen.Family 12 1 874257 := certified.family

end

def key : Place :=
  ⟨⟨![4,5,0,1,6,2,3], ![2,3,5,6,0,1,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,1]⟩

theorem binding :
    Transport.mask key.σ key.d (Interpolation.retained 1 874257) =
      unpack 565148979971411 := by decide +kernel


/-- A shared coefficient vector can be read in every marked frame.
The frame is chosen after the coefficients have been compared. -/
theorem simultaneous {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Interpolation.retained 1 874257)) :
    ∃ w : Fin 12 → ℝ, (∀ i, 0 < w i) ∧
      ∀ (B : Data 12) (chart : Place), Marking B nativeFamily chart →
        Expansion B (Transport.switch chart.σ chart.d x) w := by
  let f := nativeFamily
  obtain ⟨c,hp,hg⟩ := f.gram hc he
  let v := fun t => c (f.points t) / 8
  have hv (t) : 0 < v t := div_pos
    (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))) (by norm_num)
  refine ⟨v,hv,?_⟩
  intro B chart hf
  change Marking B f chart at hf
  refine ⟨fun i => (hv i).le,hf.diagonal,?_,?_⟩
  · simp only [Transport.switch,norm_units_zsmul]
    rw [Equiv.sum_comp chart.σ (fun i => ‖x i‖ ^ 2),hg.trace,Thirteen.Family.family,
      Finset.sum_image f.injective.injOn]
    have hs : (∑ t, c (f.points t) * ∑ u, f.points t u) / 64 = 2 * Thirteen.NineGroups.total B v := by
      rw [Finset.sum_div,Thirteen.NineGroups.total,Finset.mul_sum]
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


/-- If the second coefficient is smaller, replace its ray by the sum,
and subtract its weight from the first. Only the first may become zero. -/
theorem in_half {A B : Data 12} {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}
    {w : Fin 12 → ℝ} {a b : Fin 12}
    (hab : a ≠ b) (hw : ∀ i, 0 < w i) (h : Expansion A x w)
    (hle : w b ≤ w a) (hd : ∀ i j, B.form i j j = 0)
    (hm : ∀ j l i, component B j l i =
      component A j l i + if i = b then component A j l a else 0)
    (hb : Body B) (ht : ∃ t, t ≠ a ∧ B.credit t < (B.mass t : ℤ))
    (hr : Ready B Finset.univ) : normSum x < benchmark := by
  let v (i : Fin 12) := w i - if i = a then w b else 0
  have hv (i) : 0 ≤ v i := by
    by_cases e : i = a
    · subst i
      simpa [v] using sub_nonneg.mpr hle
    · simpa [v,e] using (hw i).le
  refine hr (w := v) ?_ ?_ (fun i hi => (hi (Finset.mem_univ i)).elim)
  · refine Thirteen.Loss.carry h hv hd ?_
    intro j l
    have step (i) : v i * (component B j l i : ℝ) =
        w i * (component A j l i : ℝ) +
          (if i = b then w b * (component A j l a : ℝ) else 0) -
          (if i = a then w b * (component A j l a : ℝ) else 0) := by
      rw [hm j l i]
      by_cases e : i = a
      · subst i
        simp [v,hab]
        ring
      by_cases t : i = b
      · subst i
        simp [v,Ne.symm hab]
        ring
      simp [v,e,t]
    simp only [step, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · obtain ⟨t,hne,hlt⟩ := ht
    have hvt : 0 < v t := by simpa [v,hne] using hw t
    apply Finset.sum_lt_sum
    · exact fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hb.2.1 j) (hv j)
    · exact ⟨t,Finset.mem_univ _,mul_lt_mul_of_pos_left (by exact_mod_cast hlt) hvt⟩

end QubitSettings.Seven.Census.Deletion.Ten.Joint1529Alt
