import QubitMeasurements.Seven.CubeWinnerEndpoint
import QubitMeasurements.Seven.MinorChamber
import QubitMeasurements.Seven.ConeCodes

/-!
# Fifteen contacts with one missing type II word

Work on the closed chamber cone with arbitrary extra ties. Six ordinary
triangles have one axis each. The seventh has three body coordinates,
so it will cost nine instead of ten in the weighted frame estimate.
-/

namespace QubitSettings.Seven.Census.FifteenBody

open Thirteen
open SixContacts A4
open CubeWinner (face TightOn)
open Cone Interpolation
open Cone.High (chart13 good13 codes13 fits13)
open scoped Matrix
noncomputable section
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Idx" => Fin 7
variable {x y : Idx → V3} {w : Idx → ℝ}

def chartMove : Place :=
  ⟨⟨![0,1,4,6,5,3,2], ![0,1,6,5,2,4,3], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,1,-1,-1,-1,-1,-1]⟩

def keyMove : Place :=
  ⟨⟨![3,2,4,0,5,1,6], ![3,5,1,0,2,4,6], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,-1,1,1,1,1,1]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem chamber_binding :
    Transport.mask chartMove.σ chartMove.d (face.erase 7) = retained 2 1675300 := by
  decide +kernel

theorem key_binding :
    Transport.mask keyMove.σ keyMove.d (face.erase 7) = unpack 613053263964668179 := by
  decide +kernel

def factors : Idx → Idx → ℤ :=
  ![![1,1,0,0,0,0,1],
    ![1,0,0,0,-1,1,0],
    ![0,0,1,0,0,-1,1],
    ![1,0,1,-1,0,0,0],
    ![1,0,1,0,-1,0,0],
    ![0,0,0,1,-1,0,1],
    ![0,1,-1,0,1,0,0]]

def mixedTable (a i j : Idx) : ℤ := factors a i * factors a j

theorem directions : ∀ i j : Idx, i ≠ j → ∀ a : Idx,
    (chartMove.d i : ℤ) * (chartMove.d j : ℤ) *
      Minor.decode codes13 a (chartMove.σ i) (chartMove.σ j) = -mixedTable a i j := by
  decide +kernel

/-- Each primitive slack has mean one quarter. -/
theorem mass (a : Idx) : ∑ t, chart13.points 2 a t = 16 := by
  have h := congrArg (fun v => Vᵀ *ᵥ v) (fits13 a).expand
  rw [Matrix.mulVec_mulVec, orthogonal, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul] at h
  have he := congrFun h 0
  change 64 * (Cone.Normal.coeff (codes13 a) 0 : ℝ) =
    4 * ∑ t, V t 0 * chart13.points 2 a t at he
  have e : ∀ i, Cone.Normal.coeff (codes13 i) 0 = 1 := by decide +kernel
  simp only [e,Int.cast_one,constant,one_mul] at he
  linarith only [he]

def weight (y : Idx → V3) (i : Idx) : ℝ := chart13.coeff 0 (Slack.deficit y) i / 8

structure Native (y : Idx → V3) : Prop where
  cap : maxSignedSum y ≤ 1
  tight : TightOn y (retained 2 1675300)

theorem Native.nonneg (h : Native y) (i : Idx) : 0 ≤ weight y i := by
  have hn (t) : 0 ≤ Slack.deficit y t := by
    have he := pow_le_pow_left₀ (norm_nonneg _) (maxSignedSum_le_iff.mp h.cap (Slack.word t)) 2
    rw [one_pow] at he
    exact sub_nonneg.mpr he
  have hz : ∀ a, chart13.subtract a = false := by decide +kernel
  unfold weight Chart.coeff
  rw [hz, if_neg (by decide : false ≠ true), sub_zero]
  exact div_nonneg (hn _) (by norm_num)

theorem Native.recovers (h : Native y) :
    Slack.deficit y = fun t => ∑ a, (8 * weight y a) * chart13.points 2 a t := by
  have he := good13.reconstruct 0 (x := Slack.deficit y)
    (mem_section.mpr ⟨interpolate_deficit _ _, h.tight⟩)
  funext t
  have ht := congrFun he t
  rw [Finset.sum_apply] at ht
  refine ht.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, weight]
  ring

theorem Native.trace (h : Native y) :
    (∑ i, ‖y i‖ ^ 2) + 2 * (∑ a, weight y a) = 1 := by
  rw [trace_deficit, h.recovers, Finset.sum_comm]
  simp_rw [← Finset.mul_sum,mass,← Finset.sum_mul,← Finset.mul_sum]
  ring

theorem Native.off (h : Native y) {i j : Idx} (hij : i ≠ j) :
    inner ℝ (y i) (y j) =
      ∑ a, weight y a * (Minor.decode codes13 a i j : ℝ) := by
  obtain ⟨hk, hor⟩ := Minor.index_spec i j hij
  have hi : inner ℝ (y i) (y j) =
      inner ℝ (y (pairs (Minor.index i j)).1) (y (pairs (Minor.index i j)).2) := by
    rcases hor with h' | h' <;> rw [h']
    exact real_inner_comm _ _
  have hn : (pairs (Minor.index i j)).1 ≠ (pairs (Minor.index i j)).2 := by
    rcases hor with h' | h' <;> rw [h']
    · exact hij
    · exact Ne.symm hij
  rw [hi,← off_deficit y hn,h.recovers,off_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold Chart.points
  rw [((fits13 a).gram _ hk).1]
  unfold Minor.decode
  ring

structure Expansion (x : Idx → V3) (w : Idx → ℝ) : Prop where
  pos : ∀ a, 0 ≤ w a
  missing : Slack.deficit x 7 = 8 * w 4
  trace : (∑ i, ‖x i‖ ^ 2) + 2 * (∑ a, w a) = 1
  offdiag : ∀ {i j : Idx}, i ≠ j → inner ℝ (x i) (x j) =
    -∑ a, w a * (mixedTable a i j : ℝ)

theorem Native.expand (h : Native y) :
    Expansion (Transport.switch chartMove.σ chartMove.d y) (weight y) := by
  refine ⟨h.nonneg,?_,?_,?_⟩
  · have he : SixContacts.index chartMove (Slack.word 7) = chart13.pick 0 4 := by decide +kernel
    unfold Slack.deficit
    rw [eval_index,he,weight,Chart.coeff]
    rw [show chart13.subtract 4 = false by decide +kernel,if_neg (by decide : false ≠ true)]
    ring
  · simp only [Transport.switch,norm_units_zsmul]
    rw [Equiv.sum_comp chartMove.σ (fun i => ‖y i‖ ^ 2)]
    exact h.trace
  · intro i j hij
    simp only [Transport.switch,Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,
      real_inner_smul_left,real_inner_smul_right]
    rw [h.off (chartMove.σ.injective.ne hij), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have he : ((chartMove.d i : ℤ) : ℝ) * ((chartMove.d j : ℤ) : ℝ) *
        (Minor.decode codes13 a (chartMove.σ i) (chartMove.σ j) : ℝ) =
        -(mixedTable a i j : ℝ) := by exact_mod_cast directions i j hij a
    linear_combination weight y a * he

theorem expand (hc : maxSignedSum x ≤ 1) (ht : TightOn x (face.erase 7)) :
    ∃ w, Expansion x w := by
  obtain ⟨y,rfl⟩ := Transport.switch_surjective chartMove.σ chartMove.d x
  rw [(Transport.switch_related chartMove.σ chartMove.d y).cap] at hc
  have hn : Native y := by
    refine ⟨hc, ?_⟩
    rw [← chamber_binding]
    intro j hj
    obtain ⟨i,rfl⟩ := (Transport.perm chartMove.σ chartMove.d).surjective j
    have hi := (Transport.mem_mask chartMove.σ chartMove.d (face.erase 7) i).mp hj
    exact (Transport.deficit_eq (O := LinearIsometryEquiv.refl ℝ _) (σ := chartMove.σ)
      (d := chartMove.d) (x := Transport.switch chartMove.σ chartMove.d y) (y := y)
      (fun _ => rfl) i).symm.trans (ht i hi)
  exact ⟨_,hn.expand⟩

end

end QubitSettings.Seven.Census.FifteenBody
