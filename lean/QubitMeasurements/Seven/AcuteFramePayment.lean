import QubitMeasurements.Seven.AcuteFrameWeighted

/-! Integer congruences for the three charged triangles. Every off-diagonal and diagonal entry is checked. -/

namespace QubitSettings.Seven.Census.Thirteen.AcuteFrame

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}


open MarkedPair (scaled size scaled_unit)

def gramSum (u : Fin 7 → V3) (D : Fin 7 → Fin 7 → ℝ) : ℝ :=
  ∑ i, ∑ j, D i j * inner ℝ (u i) (u j)

def outer (a : Fin 9) (i j : Fin 7) : ℝ := (mixedTable a i j : ℝ)
def cost (u : Fin 7 → V3) (a : Fin 9) := ‖combination u a‖^2
def mainCost (u : Fin 7 → V3) :=
  cost u 0 + cost u 2 + cost u 3 + cost u 4 + cost u 5 + cost u 8

theorem gram_outer (u : Fin 7 → V3) (a : Fin 9) :
    gramSum u (outer a) = cost u a := by
  unfold gramSum outer mixedTable cost combination
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,Int.cast_mul,mul_assoc,mul_left_comm]

def diagonal (b : Fin 7 → ℤ) (i j : Fin 7) : ℝ := if j = i then (b i : ℝ) else 0

theorem gram_diagonal (b : Fin 7 → ℤ) {u : Fin 7 → V3} (hu : Directions x u) :
    gramSum (scaled u) (diagonal b) = ((∑ i, b i * size i : ℤ) : ℝ) := by
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [diagonal,if_pos rfl,real_inner_self_eq_norm_sq,scaled_unit hu,Int.cast_mul]
  · intro j _ hj
    simp [diagonal,hj]
  · simp

structure Payment where
  rows : List (SixContacts.Row 7)
  den : ℤ
  diag : Fin 7 → ℤ

def Payment.Valid (p : Payment) (a : Fin 9) : Prop :=
  0 < p.den ∧ (∑ i, p.diag i * size i) = 441 ∧
  ∀ i j, entry p.rows i j = p.den *
    (300 * (mixedTable 0 i j + mixedTable 2 i j + mixedTable 3 i j +
            mixedTable 4 i j + mixedTable 5 i j + mixedTable 8 i j) +
     250 * mixedTable a i j - if j = i then p.diag i else 0)

instance (p : Payment) (a : Fin 9) : Decidable (p.Valid a) := by
  unfold Payment.Valid
  infer_instance

theorem gram_entry (u : Fin 7 → V3) (a : Fin 9) {p : Payment} (hp : p.Valid a) :
    gramSum u (fun i j => (entry p.rows i j : ℝ)) =
      (p.den : ℝ) * (300 * mainCost u + 250 * cost u a - gramSum u (diagonal p.diag)) := by
  unfold mainCost
  simp_rw [← gram_outer]
  unfold gramSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp.2.2 i j]
  unfold outer diagonal
  split_ifs <;> push_cast <;> ring

theorem Payment.bound {p : Payment} {a : Fin 9} (hp : p.Valid a)
    {u : Fin 7 → V3} (hu : Directions x u) :
    441 ≤ 300 * mainCost (scaled u) + 250 * cost (scaled u) a := by
  have hd : (0 : ℝ) < p.den := by exact_mod_cast hp.1
  have he : 0 ≤ gramSum (scaled u) (fun i j => (entry p.rows i j : ℝ)) :=
    entry_nonneg p.rows _
  rw [gram_entry _ _ hp,gram_diagonal _ hu,hp.2.1] at he
  have hs := sub_nonneg.mp (nonneg_of_mul_nonneg_right he hd)
  norm_num at hs
  exact hs

def pay1 : Payment where
  rows := [
    (1256522424510268527084599844295776,![239,75,75,-75,-75,75,75]),
    (1864708188408991587199114104,![0,168461,-153950,82250,94200,-22500,49200]),
    (187034897309437411801193,![0,0,14296752,-3968925,4333200,-13481800,11061800]),
    (239170185828193518679,![0,0,0,395217561,-431869200,5405000,320094200]),
    (2111622287289053081664,![0,0,0,0,4318142,-2000225,-1475]),
    (12638583079359602996616,![0,0,0,0,0,2751331,-1368800]),
    (88684612312347433346844582621888792,![0,0,0,0,0,0,1])]
  den := 75077214864488544493304840696672616
  diag := ![-56,51,-42,51,-56,39,113]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pay1_valid : pay1.Valid 1 := by decide +kernel

def pay6 : Payment where
  rows := [
    (28821617870068142649835907672441459803,![787,300,300,-300,-300,300,300]),
    (737949915167018818539952743620961,![0,117169,-108700,30000,108700,-30000,48700]),
    (57816235209982178044971863036,![0,0,13393391,-2330175,5822325,-15245175,10482675]),
    (197106454738994553525019,![0,0,0,8592146909,-6507439800,-2637280250,9095287550]),
    (6916958151899458667114,![0,0,0,0,3053277188,-2614073775,951773100]),
    (7346472453111932043136101,![0,0,0,0,0,36404117,-24103150]),
    (24300029051986730170678112012421824436012,![0,0,0,0,0,0,1])]
  den := 22682613263743628265420859338211428864961
  diag := ![113,39,-56,51,-56,51,-42]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pay6_valid : pay6.Valid 6 := by decide +kernel

def pay7 : Payment where
  rows := [
    (1256522424510268527084599844295776,![-75,75,-75,-75,239,-75,-75]),
    (1864708188408991587199114104,![153950,168461,-49200,22500,0,82250,94200]),
    (187034897309437411801193,![-14296752,0,-11061800,13481800,0,-3968925,4333200]),
    (239170185828193518679,![0,0,-320094200,-5405000,0,395217561,-431869200]),
    (2111622287289053081664,![0,0,1475,2000225,0,0,4318142]),
    (12638583079359602996616,![0,0,1368800,-2751331,0,0,0]),
    (88684612312347433346844582621888792,![0,0,-1,0,0,0,0])]
  den := 75077214864488544493304840696672616
  diag := ![-42,51,113,39,-56,51,-56]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pay7_valid : pay7.Valid 7 := by decide +kernel

end

end QubitSettings.Seven.Census.Thirteen.AcuteFrame
