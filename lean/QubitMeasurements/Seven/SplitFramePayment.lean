import QubitMeasurements.Seven.SplitFrameWeighted

/-! Integer congruences for the three charged triangles. Every off-diagonal and diagonal entry is checked. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitFrame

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
  240 * (cost u 0 + cost u 2 + cost u 4) + 360 * (cost u 3 + cost u 5 + cost u 8)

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
    (240 * (mixedTable 0 i j + mixedTable 2 i j + mixedTable 4 i j) +
     360 * (mixedTable 3 i j + mixedTable 5 i j + mixedTable 8 i j) +
     250 * mixedTable a i j - if j = i then p.diag i else 0)

instance (p : Payment) (a : Fin 9) : Decidable (p.Valid a) := by
  unfold Payment.Valid
  infer_instance

theorem gram_entry (u : Fin 7 → V3) (a : Fin 9) {p : Payment} (hp : p.Valid a) :
    gramSum u (fun i j => (entry p.rows i j : ℝ)) =
      (p.den : ℝ) * (mainCost u + 250 * cost u a - gramSum u (diagonal p.diag)) := by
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
    441 ≤ mainCost (scaled u) + 250 * cost (scaled u) a := by
  have hd : (0 : ℝ) < p.den := by exact_mod_cast hp.1
  have he : 0 ≤ gramSum (scaled u) (fun i j => (entry p.rows i j : ℝ)) :=
    entry_nonneg p.rows _
  rw [gram_entry _ _ hp,gram_diagonal _ hu,hp.2.1] at he
  have hs := sub_nonneg.mp (nonneg_of_mul_nonneg_right he hd)
  norm_num at hs
  exact hs

def pay1 : Payment where
  rows := [
    (85235724438030086822981975429400693608917226,![449,180,120,-120,-120,120,180]),
    (145427148737651699219905572421030826521,![0,293053,-263210,155450,150960,-43200,96840]),
    (1640338457981816819667675508095458,![0,0,79613801,-16835935,18479640,-74810340,67036140]),
    (5751434251966745918707472971,![0,0,0,41790107047,-45842979960,574122600,34915001760]),
    (4341387202701192326903506423,![0,0,0,0,1793019109,306155760,10083240]),
    (25751672101289818838300627,![0,0,0,0,0,24378036827,-16665823080]),
    (7729122307586983512848484599625123876811421416,![0,0,0,0,0,0,1])]
  den := 19135420136337754491759453483900455715201917237
  diag := ![-58,53,-44,53,-59,41,112]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pay1_valid : pay1.Valid 1 := by decide +kernel

def pay6 : Payment where
  rows := [
    (20393132112520774291511495935795018547341754351,![899,360,240,-240,-240,240,360]),
    (34747023123958770514908759941242451559017,![0,586903,-302160,86400,526910,-311150,194040]),
    (322138720380357553932022380120832378,![0,0,193938647,-37106760,36922440,-176734140,110048940]),
    (1067558338788357907420397180179,![0,0,0,88549812473,-94308540120,-40564800,96210045720]),
    (4989064367127694744879841986,![0,0,0,0,82997854741,-33833353235,-31834447740]),
    (9061039600112254668879567707,![0,0,0,0,0,24378036827,316074240]),
    (7405183114730119034076153238108216355792219051432,![0,0,0,0,0,0,1])]
  den := 18333425769156176088068834846279721674060237161549
  diag := ![-59,53,-58,41,-44,53,112]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pay6_valid : pay6.Valid 6 := by decide +kernel

def pay7 : Payment where
  rows := [
    (9161396662173408413507853642984463319917954,![567,180,120,-245,-120,245,180]),
    (1471473925822905302522944690488991859929,![0,28017,-19920,9800,19920,-9800,15480]),
    (589746045474450504893545407495541,![0,0,52397049,-2159840,2992560,-48270760,38538360]),
    (198401908341898694524278033,![0,0,0,83280020309,-90044684520,-1184174900,70501468320]),
    (1503060554367959023243422,![0,0,0,0,41498026741,-43379748480,10018377180]),
    (2567370670200612912434337,![0,0,0,0,0,24378036827,-23868473760]),
    (1049075943325483369495472463711476056683432312,![0,0,0,0,0,0,1])]
  den := 2597255953726161285229476507786095351196739959
  diag := ![-44,41,-59,53,-58,53,112]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pay7_valid : pay7.Valid 7 := by decide +kernel

end

end QubitSettings.Seven.Census.Thirteen.SplitFrame
