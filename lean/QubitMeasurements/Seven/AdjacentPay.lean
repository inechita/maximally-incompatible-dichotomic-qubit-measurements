import QubitMeasurements.Seven.AdjacentFrame

/-! Separate integral congruences for the two additional triangle costs. Each uses its own coefficient on the main directions. -/

namespace QubitSettings.Seven.Census.Fourteen.Adjacent

open Thirteen
open SixContacts A4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 8 → ℝ}

open MarkedPair (size scaled scaled_unit)
def gramSum (u : Fin 7 → V3) (D : Fin 7 → Fin 7 → ℝ) : ℝ :=
  ∑ i, ∑ j, D i j * inner ℝ (u i) (u j)

def outer (a : Fin 8) (i j : Fin 7) : ℝ := (mixedTable a i j : ℝ)
def cost (u : Fin 7 → V3) (a : Fin 8) := ‖combination u a‖^2
def mainCost (u : Fin 7 → V3) :=
  cost u 0 + cost u 1 + cost u 2 + cost u 3 + cost u 4 + cost u 5

theorem gram_outer (u : Fin 7 → V3) (a : Fin 8) :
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

def Payment.Valid (p : Payment) (a : Fin 8) (budget threshold : ℤ) : Prop :=
  0 < p.den ∧ (∑ i, p.diag i * size i)  = threshold ∧
  ∀ i j, entry p.rows i j = p.den *
    (budget * (mixedTable 0 i j + mixedTable 1 i j + mixedTable 2 i j +
            mixedTable 3 i j + mixedTable 4 i j + mixedTable 5 i j) +
     10000 * mixedTable a i j - if j = i then p.diag i else 0)

instance instPaymentValid (p : Payment) (a : Fin 8) (budget threshold : ℤ) : Decidable (p.Valid a budget threshold) := by
  unfold Payment.Valid
  infer_instance

theorem gram_entry (u : Fin 7 → V3) (a : Fin 8) {p : Payment} {budget threshold : ℤ} (hp : p.Valid a budget threshold) :
    gramSum u (fun i j => (entry p.rows i j : ℝ)) =
      (p.den : ℝ) * ((budget : ℝ) * mainCost u + 10000 * cost u a - gramSum u (diagonal p.diag)) := by
  unfold mainCost
  simp_rw [← gram_outer]
  unfold gramSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hp.2.2 i j]
  unfold outer diagonal
  split_ifs <;> push_cast <;> ring

theorem Payment.bound {p : Payment} {budget threshold : ℤ} {a : Fin 8} (hp : p.Valid a budget threshold)
    {u : Fin 7 → V3} (hu : Directions x u) :
    (threshold : ℝ) ≤ (budget : ℝ) * mainCost (scaled u) + 10000 * cost (scaled u) a := by
  have hd : (0 : ℝ) < p.den := by exact_mod_cast hp.1
  have he : 0 ≤ gramSum (scaled u) (fun i j => (entry p.rows i j : ℝ)) :=
    entry_nonneg p.rows _
  rw [gram_entry _ _ hp,gram_diagonal _ hu,hp.2.1] at he
  have hs := sub_nonneg.mp (nonneg_of_mul_nonneg_right he hd)
  exact hs


def pay6 : Payment where
  rows := [(11552956377449377090759455269838579679056314750014172811713,![21409,14500,4500,-4500,5500,4500,4500]),
    (125736911388385155508832692436956405152090918698249350,![0,4594099,-3231810,1305000,4613610,-1305000,621810]),
    (7134285962930226615130226649740731543277241218,![0,0,15092759387,-3239097750,4419024750,-17434347750,10510670250]),
    (101816074569170278682344701937947631605940,![0,0,0,3219100338203,-4521642330825,137895918750,4539416205825]),
    (2029947947604780998007948256408389243,![0,0,0,0,113551102407419,-124909286554500,-5178966072000]),
    (23892956829172799131238261552957255,![0,0,0,0,0,455825132303593,-243015561827100]),
    (2111763992215313161509276643322235206503747950220581503724979142,![0,0,0,0,0,0,1])]
  den := 247337243084813714136069177871974152348916642483053425725963617
  diag := ![2091,-1550,674,2620,2181,-1735,674]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem pay6_valid : pay6.Valid 6 4500 14200 := by decide +kernel

def pay7 : Payment where
  rows := [(64299492978029413020562403171225465955324743072244940629697844,![11157,5250,2750,-2750,-2750,5250,2750]),
    (77869573409614383840116211305846982660542223755302102887,![0,6812299,-5469000,1750000,5469000,40000,1969000]),
    (2131313006733940658037145283075757350052432453826,![0,0,32939938628,-10558827125,12000797875,-41081077125,33118452125]),
    (699362138874516768333801666065038196104026,![0,0,0,62281644904997,-67365970379125,-37245140625,67406876629125]),
    (11160792287115636312210189754594040334,![0,0,0,0,1032047964904246,-1088430514007375,310543438742625]),
    (38981989748414462993786952054811347,![0,0,0,0,0,8915816080332817,-5781820476071750]),
    (2088992858125967768095837275280418174663743363634407635786071708094,![0,0,0,0,0,0,1])]
  den := 179347360788968540267603683045340630915889539614259200651384711377
  diag := ![-1628,1969,4408,1508,-2172,1971,-2172]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem pay7_valid : pay7.Valid 7 11000 17100 := by decide +kernel

end

end QubitSettings.Seven.Census.Fourteen.Adjacent
