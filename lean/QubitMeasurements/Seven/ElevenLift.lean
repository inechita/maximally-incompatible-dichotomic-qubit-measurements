import QubitMeasurements.Seven.ElevenBound
import QubitMeasurements.Seven.FourteenGram

/-! From literal 14-contact cones to the eleven common signed directions.
The fibre sum retains all ray weights, including those of coincident forms. -/

namespace QubitSettings.Seven.Census.Fourteen.Eleven

open Thirteen
open SixContacts A4
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum
  length_bound)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Fin 11 → ℝ}

open Interpolation

variable {n : ℕ} {a : Fin 11} {m : ℕ}

def gather (r : Fin n → Fin 11) (v : Fin n → ℝ) (i : Fin 11) :=
  ∑ j, if i = r j then v j else 0

theorem gather_sum (r : Fin n → Fin 11) (v : Fin n → ℝ) (g : Fin 11 → ℝ) :
    ∑ i, gather r v i * g i = ∑ j, v j * g (r j) := by
  simp only [gather,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

structure Fit (f : Fourteen.Family n a m) (chart : Place) (r : Fin n → Fin 11) : Prop where
  charged : ∃ i, r i = 1
  directions : ∀ i j : Idx, i ≠ j → ∀ t,
    (chart.d i : ℤ) * (chart.d j : ℤ) *
      f.directions t (chart.σ i) (chart.σ j) = -mixedTable (r t) i j
  mass : ∀ i, ((∑ t : Fin 64, Fourteen.digit (f.slack i) t : ℕ) : ℤ) =
    16 * multiplicity (r i)

theorem Fit.expand {f : Fourteen.Family n a m} {chart : Place} {r : Fin n → Fin 11}
    (hf : Fit f chart r) (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained a m)) :
    ∃ w, Expansion (Transport.switch chart.σ chart.d x) w := by
  obtain ⟨c,hp,hg⟩ := f.gram hc he
  let v := fun t => c (f.points t) / 8
  have hv (t) : 0 < v t := div_pos
    (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))) (by norm_num)
  have hn (i j) : 0 ≤ (if i = r j then v j else 0) := by
    split
    · exact (hv j).le
    · exact le_rfl
  refine ⟨gather r v,fun i => Finset.sum_nonneg (fun j _ => hn i j),?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := hf.charged
    unfold gather
    exact Finset.sum_pos' (fun j _ => hn 1 j)
      ⟨i,Finset.mem_univ _,by rw [if_pos hi.symm]; exact hv i⟩
  · simp only [Transport.switch,norm_units_zsmul]
    rw [Equiv.sum_comp chart.σ (fun i => ‖x i‖ ^ 2),hg.trace,Fourteen.Family.family,
      Finset.sum_image f.injective.injOn]
    have hs : (∑ t, c (f.points t) * ∑ u, f.points t u) / 64 = 2 * total (gather r v) := by
      rw [Finset.sum_div,total,gather_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hm : ∑ u, f.points t u = 16 * (multiplicity (r t) : ℝ) := by
        unfold Fourteen.Family.points Fourteen.point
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
    rw [ho,Finset.mul_sum,Finset.mul_sum,gather_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hdir : ((chart.d i : ℤ) : ℝ) * ((chart.d j : ℤ) : ℝ) *
        (f.directions t (chart.σ i) (chart.σ j) : ℝ) =
        -(mixedTable (r t) i j : ℝ) := by exact_mod_cast hf.directions i j hij t
    linear_combination v t * hdir

theorem Fit.bound {f : Fourteen.Family n a m} {chart : Place} {r : Fin n → Fin 11} {k : ℕ}
    (hf : Fit f chart r) (key : Place)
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
  have cap : maxSignedSum y ≤ 1 := (h₁.cap.trans h₂.cap).trans_le hc
  obtain ⟨v,h⟩ := hf.expand cap hy
  have hz := (Transport.switch_related chart.σ chart.d y).length
  exact (hz.trans (h₁.length.trans h₂.length)).symm.trans_lt h.strict

end

end QubitSettings.Seven.Census.Fourteen.Eleven
