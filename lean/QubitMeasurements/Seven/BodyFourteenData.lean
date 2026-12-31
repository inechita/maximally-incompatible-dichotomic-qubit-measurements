import QubitMeasurements.Seven.FifteenBodyEndpoint
import QubitMeasurements.Seven.FourteenGram
import QubitMeasurements.Seven.FourteenCases10

/-!
# Two omitted type II words, (14,196)

This is the eleven-contact criterion of Appendix A with all twelve
type I words present. In the oriented frame the two missing words are
7 and 32. The pentagon has twice the mean of a triangle. Its weighted
diagonal cost is sixteen, strictly less than twice ten.
-/

namespace QubitSettings.Seven.Census.Fourteen.Body

open Thirteen
open SixContacts A4
open Interpolation
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Fin 9 → ℝ}

def chart : Place :=
  ⟨⟨![5,3,4,1,2,6,0], ![6,3,4,1,2,0,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,-1,-1,1,-1]⟩

def key : Place :=
  ⟨⟨![6,2,5,0,3,4,1], ![3,6,1,4,5,2,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,1,1,1]⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem chamber_binding :
    Transport.mask chart.σ chart.d ((CubeWinner.face.erase 7).erase 32) =
      retained 2 1675556 := by decide +kernel

theorem key_binding :
    Transport.mask key.σ key.d (retained 2 1675556) =
      unpack 2342471048669036807 := by decide +kernel

def factors : Fin 9 → Idx → ℤ :=
  ![![0,0,0,1,-1,0,1],
    ![1,1,0,0,0,0,1],
    ![0,1,-1,0,1,0,0],
    ![0,0,1,0,0,-1,1],
    ![1,0,1,0,0,0,1],
    ![1,0,1,1,-1,0,1],
    ![1,0,0,0,-1,1,0],
    ![1,0,1,0,-1,0,0],
    ![1,0,1,-1,0,0,0]]

def mixedTable (a : Fin 9) (i j : Idx) := factors a i * factors a j

def multiplicity : Fin 9 → ℕ := ![1,1,1,1,1,2,1,1,1]

def total (w : Fin 9 → ℝ) := ∑ a, w a * (multiplicity a : ℝ)

theorem directions : ∀ i j : Idx, i ≠ j → ∀ a : Fin 9,
    (chart.d i : ℤ) * (chart.d j : ℤ) *
      checked196.family.directions a (chart.σ i) (chart.σ j) = -mixedTable a i j := by
  decide +kernel

theorem mass (a : Fin 9) :
    ∑ t, checked196.family.points a t = 16 * (multiplicity a : ℝ) := by
  have hn : ∀ i, ∑ t : Fin 64, Fourteen.digit (checked196.family.slack i) t =
      16 * multiplicity i := by decide +kernel
  unfold Fourteen.Family.points Fourteen.point
  exact_mod_cast hn a

structure Expansion (x : Idx → V3) (w : Fin 9 → ℝ) : Prop where
  pos : ∀ a, 0 < w a
  trace : (∑ i, ‖x i‖ ^ 2) + 2 * total w = 1
  offdiag : ∀ {i j : Idx}, i ≠ j → inner ℝ (x i) (x j) =
    -∑ a, w a * (mixedTable a i j : ℝ)

theorem expand (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained 2 1675556)) :
    ∃ w, Expansion (Transport.switch chart.σ chart.d x) w := by
  let f := checked196.family
  obtain ⟨c,hp,hg⟩ := f.gram hc he
  let v := fun a => c (f.points a) / 8
  refine ⟨v,fun a => div_pos (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    (by norm_num),?_,?_⟩
  · simp only [Transport.switch,norm_units_zsmul]
    rw [Equiv.sum_comp chart.σ (fun i => ‖x i‖ ^ 2),hg.trace,Fourteen.Family.family,
      Finset.sum_image f.injective.injOn]
    have hs : (∑ a, c (f.points a) * ∑ t, f.points a t) / 64 = 2 * total v := by
      rw [Finset.sum_div,total,Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hm : ∑ t, f.points a t = 16 * (multiplicity a : ℝ) := mass a
      rw [hm]
      unfold v
      ring
    rw [hs]
    ring
  · intro i j hij
    have ho : inner ℝ (x (chart.σ i)) (x (chart.σ j)) =
        ∑ a, v a * (f.directions a (chart.σ i) (chart.σ j) : ℝ) :=
      (f.of_expansion hg _ _).trans (if_neg (chart.σ.injective.ne hij))
    simp only [Transport.switch,Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,
      real_inner_smul_left,real_inner_smul_right]
    rw [ho,Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hdir : ((chart.d i : ℤ) : ℝ) * ((chart.d j : ℤ) : ℝ) *
        (f.directions a (chart.σ i) (chart.σ j) : ℝ) =
        -(mixedTable a i j : ℝ) := by exact_mod_cast directions i j hij a
    linear_combination v a * hdir

end

end QubitSettings.Seven.Census.Fourteen.Body
