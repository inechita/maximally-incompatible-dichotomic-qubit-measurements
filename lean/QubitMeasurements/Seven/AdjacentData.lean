import QubitMeasurements.Seven.MarkedClosedKeys
import QubitMeasurements.Seven.FourteenCases04
import QubitMeasurements.Seven.FourteenGram

/-! Adjacent omissions (14,74). Fold the ninth ray using the signed identity between four triangles. Either orientation is valid on the shared boundary. -/

namespace QubitSettings.Seven.Census.Fourteen.Adjacent

open Thirteen
open SixContacts A4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 8 → ℝ}

open Cone Interpolation
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000

def toKey : Place :=
  ⟨⟨![3,0,2,4,6,5,1],![1,6,2,0,3,5,4],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩,![-1,1,1,1,-1,1,1]⟩

def orientL : Place :=
  ⟨⟨![2,1,3,4,0,6,5],![4,1,0,2,3,6,5],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩,![1,-1,-1,-1,-1,1,1]⟩

def orientR : Place :=
  ⟨⟨![0,1,5,4,2,6,3],![0,1,4,6,3,2,5],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩,![1,1,1,1,-1,1,-1]⟩

def face : Finset (Fin 64) := {7,23,31,32,33,35,48,50,51,55,56,58,62,63}

theorem binding : Transport.mask toKey.σ toKey.d (retained 1 606449) =
    unpack 15698108743763 := by decide +kernel

theorem charts :
    Transport.mask orientL.σ orientL.d face = retained 1 606449 ∧
    Transport.mask orientR.σ orientR.d face = retained 1 606449 := by decide +kernel

def factors : Fin 8 → Fin 7 → ℤ := ![
  ![0,1,-1,0,1,0,0],
  ![1,0,1,-1,0,0,0],
  ![0,0,0,1,-1,0,1],
  ![1,0,0,0,-1,1,0],
  ![0,0,1,0,0,-1,1],
  ![1,1,0,0,0,0,1],
  ![1,1,0,0,1,0,0],
  ![1,1,0,0,0,1,0]]

def mixedTable (a : Fin 8) (i j : Fin 7) : ℤ := factors a i * factors a j

def raw (p : Place) (a : Fin 9) (i j : Fin 7) : ℤ :=
  -((p.d i : ℤ) * (p.d j : ℤ) * checked074.family.directions a (p.σ i) (p.σ j))

theorem ray_mass (a : Fin 9) :
    ∑ t, checked074.family.points a t = 16 := by
  have hn : ∀ i, ∑ t : Fin 64, Fourteen.digit (checked074.family.slack i) t =
      16 := by decide +kernel
  unfold Fourteen.Family.points Fourteen.point
  exact_mod_cast hn a

def mass (w : Fin 8 → ℝ) := 2 * ∑ a, w a

structure Expansion (x : Fin 7 → V3) (w : Fin 8 → ℝ) : Prop where
  pos : ∀ a, 0 ≤ w a
  positive : 0 < w 6
  total_trace : (∑ i, ‖x i‖ ^ 2) + mass w = 1
  offdiag : ∀ {i j : Fin 7}, i ≠ j →
    inner ℝ (x i) (x j) = -∑ a, w a * (mixedTable a i j : ℝ)

theorem sum8 (f : Fin 8 → ℝ) :
    ∑ i, f i = f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7 := by
  simp [Fin.sum_univ_succ,add_assoc]

def fitted (p : Place) (c : Fin 9 → ℝ) (w : Fin 8 → ℝ) : Prop :=
  (∑ a, c a) = (∑ a, w a) ∧ ∀ i j : Fin 7, i ≠ j →
    ∑ a, c a * (raw p a i j : ℝ) = ∑ a, w a * (mixedTable a i j : ℝ)

def foldL (c : Fin 9 → ℝ) : Fin 8 → ℝ :=
  ![c 4,c 3,c 5,c 7 + c 8,c 6,c 0,c 2 + c 8,c 1 - c 8]

def liftL (v : Fin 8 → ℤ) : Fin 9 → ℤ :=
  ![v 5,v 7,v 6,v 1,v 0,v 2,v 4,v 3,v 3 + v 6 - v 7]

theorem fitL (c : Fin 9 → ℝ) : fitted orientL c (foldL c) := by
  have ht : ∀ i j : Fin 7, i ≠ j → ∀ a, raw orientL a i j =
      liftL (fun b => mixedTable b i j) a := by decide +kernel
  constructor
  · rw [MarkedPair.sum9,sum8]
    simp [foldL]
    ring
  intro i j hij
  simp only [ht i j hij, MarkedPair.sum9, sum8]
  simp [liftL, foldL]
  ring

theorem positiveL {c : Fin 9 → ℝ} (hc : ∀ a, 0 < c a) (hle : c 8 ≤ c 1) :
    (∀ i, 0 ≤ foldL c i) ∧ 0 < foldL c 6 := by
  constructor
  · intro i
    fin_cases i <;> simp [foldL] <;>
      linarith only [hc 0,hc 1,hc 2,hc 3,hc 4,hc 5,hc 6,hc 7,hc 8,hle]
  · exact add_pos (hc 2) (hc 8)

def foldR (c : Fin 9 → ℝ) : Fin 8 → ℝ :=
  ![c 0,c 5,c 3,c 7 + c 1,c 6,c 4,c 2 + c 1,c 8 - c 1]

def liftR (v : Fin 8 → ℤ) : Fin 9 → ℤ :=
  ![v 0,v 3 + v 6 - v 7,v 6,v 2,v 5,v 1,v 4,v 3,v 7]

theorem fitR (c : Fin 9 → ℝ) : fitted orientR c (foldR c) := by
  have ht : ∀ i j : Fin 7, i ≠ j → ∀ a, raw orientR a i j =
      liftR (fun b => mixedTable b i j) a := by decide +kernel
  constructor
  · rw [MarkedPair.sum9,sum8]
    simp [foldR]
    ring
  intro i j hij
  simp only [ht i j hij, MarkedPair.sum9, sum8]
  simp [liftR, foldR]
  ring

theorem positiveR {c : Fin 9 → ℝ} (hc : ∀ a, 0 < c a) (hle : c 1 ≤ c 8) :
    (∀ i, 0 ≤ foldR c i) ∧ 0 < foldR c 6 := by
  constructor
  · intro i
    fin_cases i <;> simp [foldR] <;>
      linarith only [hc 0,hc 1,hc 2,hc 3,hc 4,hc 5,hc 6,hc 7,hc 8,hle]
  · exact add_pos (hc 2) (hc 1)


theorem prepare {y : Fin 7 → V3} (hc : maxSignedSum y ≤ 1)
    (he : Transport.Exact y (retained 1 606449)) :
    ∃ c : Fin 9 → ℝ, (∀ a, 0 < c a) ∧ ∀ (p : Place) (z : Fin 8 → ℝ),
      fitted p c z → ((∀ a, 0 ≤ z a) ∧ 0 < z 6) →
      Expansion (Transport.switch p.σ p.d y) z := by
  let f := checked074.family
  obtain ⟨c,hp,hg⟩ := f.gram hc he
  let v := fun a => c (f.points a) / 8
  refine ⟨v,fun a => div_pos (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    (by norm_num),?_⟩
  intro p z hf hz
  refine ⟨hz.1,hz.2,?_,?_⟩
  · simp only [Transport.switch,norm_units_zsmul]
    rw [Equiv.sum_comp p.σ (fun i => ‖y i‖ ^ 2),hg.trace,Fourteen.Family.family,
      Finset.sum_image f.injective.injOn]
    have hs : (∑ a, c (f.points a) * ∑ t, f.points a t) / 64 = mass z := by
      rw [Finset.sum_div,mass,← hf.1,Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hm : ∑ t, f.points a t = 16 := ray_mass a
      rw [hm]
      unfold v
      ring
    rw [hs]
    ring
  · intro i j hij
    have ho : inner ℝ (y (p.σ i)) (y (p.σ j)) =
        ∑ a, v a * (f.directions a (p.σ i) (p.σ j) : ℝ) :=
      (f.of_expansion hg _ _).trans (if_neg (p.σ.injective.ne hij))
    simp only [Transport.switch,Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,
      real_inner_smul_left,real_inner_smul_right]
    rw [← hf.2 i j hij,ho,Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold raw
    push_cast
    unfold f
    ring

theorem place074 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 15698108743763))) :
    ∃ y v, normSum y = normSum x ∧ Expansion y v := by
  let y := Transport.switch toKey.σ toKey.d (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related toKey.σ toKey.d _).cap,(Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained 1 606449) := by
    unfold y
    rwa [Transport.exact_switch_iff,binding,Transport.exact_switch_iff]
  have hl : normSum y = normSum x :=
    (Transport.switch_related toKey.σ toKey.d _).length.trans (Transport.switch_related σ d x).length
  obtain ⟨c,hp,hs⟩ := prepare hy ht
  rcases le_total (c 8) (c 1) with h|h
  · refine ⟨_,foldL c,(Transport.switch_related orientL.σ orientL.d y).length.trans hl,
      hs orientL _ (fitL c) (positiveL hp h)⟩
  · refine ⟨_,foldR c,(Transport.switch_related orientR.σ orientR.d y).length.trans hl,
      hs orientR _ (fitR c) (positiveR hp h)⟩

end

end QubitSettings.Seven.Census.Fourteen.Adjacent
