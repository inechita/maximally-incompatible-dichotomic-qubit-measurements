import QubitMeasurements.Seven.ElevenBound

/-!
# Five thirteen-contact charts with at least eleven type-I contacts

The first eleven factors are those of the earlier two-deletion bound.
The remaining six are the new body triangle and five signed pentagons.
Charge on row 1 may vanish. Each chart has at least one positive new row.
-/

namespace QubitSettings.Seven.Census.Thirteen.NineScore

open SixContacts A4
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum
  length_bound)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3} {w : Fin 17 → ℝ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def factors : Fin 17 → Idx → ℤ :=
  ![Fourteen.Eleven.factors 0, Fourteen.Eleven.factors 1, Fourteen.Eleven.factors 2,
    Fourteen.Eleven.factors 3, Fourteen.Eleven.factors 4, Fourteen.Eleven.factors 5,
    Fourteen.Eleven.factors 6, Fourteen.Eleven.factors 7, Fourteen.Eleven.factors 8,
    Fourteen.Eleven.factors 9, Fourteen.Eleven.factors 10,
    ![1,0,1,0,-1,-1,1],
    ![1,1,1,0,-1,0,1],
    ![1,0,1,1,-1,0,1],
    ![1,0,1,0,-1,1,1],
    ![0,0,1,0,-1,0,1],
    ![1,-1,1,0,-1,0,1]]

def mixedTable (a : Fin 17) (i j : Idx) := factors a i * factors a j

def multiplicity : Fin 17 → ℤ := ![1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,1,2]

def total (w : Fin 17 → ℝ) := ∑ a, w a * (multiplicity a : ℝ)

theorem sum17 (f : Fin 17 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 +
      f 11 + f 12 + f 13 + f 14 + f 15 + f 16 := by
  simp [Fin.sum_univ_succ,add_assoc]

structure Expansion (x : Idx → V3) (w : Fin 17 → ℝ) : Prop where
  pos : ∀ a, 0 ≤ w a
  extra : ∃ i : Fin 17, 11 ≤ i.val ∧ 0 < w i
  trace : (∑ i, ‖x i‖ ^ 2) + 2 * total w = 1
  offdiag : ∀ {i j : Idx}, i ≠ j → inner ℝ (x i) (x j) =
    -∑ a, w a * (mixedTable a i j : ℝ)

def combination (u : Fin 7 → V3) (a : Fin 17) : V3 := ∑ i, (factors a i : ℝ) • u i

def penalty (w : Fin 17 → ℝ) (u : Fin 7 → V3) : ℝ :=
  ∑ a, w a * ‖combination u a‖^2

def correction (w : Fin 17 → ℝ) (i j : Fin 7) : ℝ :=
  ∑ a, w a * (mixedTable a i j : ℝ)

theorem Expansion.correction_trace (h : Expansion x w) :
    ∑ i, correction w i i ≤ 3 * total w := by
  have hd : ∀ a, ∑ i, mixedTable a i i ≤ 3 * multiplicity a := by decide +kernel
  rw [total,Finset.mul_sum]
  unfold correction
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.mul_sum,← Int.cast_sum,mul_left_comm (3 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd a) (h.pos a)

theorem correction_square (w : Fin 17 → ℝ) (u : Fin 7 → V3) :
    (∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j)) = penalty w u := by
  simp only [correction,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 7)) (t := Finset.univ (α := Fin 17))]
  unfold penalty
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold combination
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum,
    mixedTable,Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Expansion.frame (h : Expansion x w) {u : Fin 7 → V3} (hu : Directions x u) :
    2 * penalty w u ≤ originalBudget x := by
  have hf :
      (∑ i, ∑ j, inner ℝ (x i) (x j) * inner ℝ (u i) (u j)) +
      (∑ i, ∑ j, correction w i j * inner ℝ (u i) (u j)) =
        (∑ i, ‖x i‖^2) + ∑ i, correction w i i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp [hu.unit]
    · intro j _ hj
      simp [h.offdiag hj.symm,correction]
    · simp
  rw [frame_square hu,correction_square] at hf
  have he := error_nonneg x u
  rw [trace_free hu] at he
  unfold originalBudget
  linarith only [he,h.trace,hf,h.correction_trace]

def least (w : Fin 17 → ℝ) (a b c : Fin 17) := min (w a) (min (w b) (w c))

def reserve (w : Fin 17 → ℝ) := least w 1 2 8

theorem triple_cost (h : Expansion x w) {u : Fin 7 → V3} (hu : Directions x u)
    (a b c : Fin 17) (j : Fin 7) (s : ℤ)
    (hs : ∀ i, factors a i + factors b i - factors c i = if i = j then s else 0)
    (hn : |s| = 1) :
    least w a b c ≤ 3 * (w a * ‖combination u a‖^2 + w b * ‖combination u b‖^2 +
      w c * ‖combination u c‖^2) := by
  have he : combination u a + combination u b - combination u c = (s : ℝ) • u j := by
    unfold combination
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp only [← add_smul, ← sub_smul, ← Int.cast_add, ← Int.cast_sub,hs]
    simp
  have hf := OffsetPair.triple (combination u a) (combination u b) (combination u c)
    (by rw [he,norm_smul,Real.norm_eq_abs,← Int.cast_abs,hn,hu.unit]; norm_num)
  have hm : 0 ≤ least w a b c := le_min (h.pos a) (le_min (h.pos b) (h.pos c))
  have ha : least w a b c ≤ w a := min_le_left _ _
  have hb : least w a b c ≤ w b := (min_le_right _ _).trans (min_le_left _ _)
  have hc : least w a b c ≤ w c := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left hf hm,
    mul_le_mul_of_nonneg_right ha (sq_nonneg ‖combination u a‖),
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖combination u b‖),
    mul_le_mul_of_nonneg_right hc (sq_nonneg ‖combination u c‖)]

theorem Expansion.loss (h : Expansion x w) : 2 / 3 * reserve w ≤ originalBudget x := by
  obtain ⟨u,hu⟩ := directions_exist x
  have hb := h.frame hu
  rw [penalty,sum17] at hb
  have hp (i) := mul_nonneg (h.pos i) (sq_nonneg ‖combination u i‖)
  unfold reserve
  linarith only [hb,triple_cost h hu 1 2 8 6 (-1) (by decide +kernel) (by decide),
    hp 0,hp 3,hp 4,hp 5,hp 6,hp 7,hp 9,hp 10,hp 11,hp 12,hp 13,hp 14,hp 15,hp 16]

theorem Expansion.score (h : Expansion x w) {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ reserve w)
    (he : 26106 * total w ≤ 10000 * (∑ j, ‖x j‖^2) + 15368 * r) :
    normSum x < benchmark := by
  have hb := h.loss
  unfold originalBudget at hb
  by_contra! ht
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47767/25000)
    (benchmark_lower.le.trans ht) 2
  linarith only [h.trace,he,hb,hs,hr,hl]

def crossEntry (l : List (SixContacts.Row 7)) (i j : Fin 7) (a : Fin 17) : ℤ :=
  if j = i then 0 else entry l i j * mixedTable a i j

def price (l : List (SixContacts.Row 7)) (a : Fin 17) : ℤ :=
  ∑ i, ∑ j, crossEntry l i j a

theorem Expansion.quadratic_entry (h : Expansion x w)
    (l : List (SixContacts.Row 7)) (i j : Fin 7) :
    (entry l i j : ℝ) * inner ℝ (x i) (x j) =
      (if j = i then (entry l i i : ℝ) * ‖x i‖^2 else 0) -
      ∑ a, w a * (crossEntry l i j a : ℝ) := by
  by_cases he : j = i
  · subst j
    simp [crossEntry]
  rw [if_neg he,h.offdiag (Ne.symm he),zero_sub,mul_neg,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [crossEntry,if_neg he,Int.cast_mul]
  ring

theorem collect_price (l : List (SixContacts.Row 7)) (w : Fin 17 → ℝ) :
    (∑ i, ∑ j, ∑ a, w a * (crossEntry l i j a : ℝ)) =
      ∑ a, w a * (price l a : ℝ) := by
  have hin (i : Fin 7) :
      (∑ j, ∑ a, w a * (crossEntry l i j a : ℝ)) =
        ∑ a, w a * (∑ j, (crossEntry l i j a : ℝ)) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  simp_rw [hin]
  rw [Finset.sum_comm]
  simp only [price,Int.cast_sum,Finset.mul_sum]

theorem Expansion.cross_bound (h : Expansion x w) (l : List (SixContacts.Row 7)) :
    (∑ a, w a * (price l a : ℝ)) ≤ ∑ i, (entry l i i : ℝ) * ‖x i‖^2 := by
  have hp := entry_nonneg l x
  simp_rw [h.quadratic_entry,Finset.sum_sub_distrib] at hp
  rw [collect_price] at hp
  simpa using sub_nonneg.mp hp


def Pays (r : MarkedPair.Receipt) (j : Fin 17) (a b k : ℤ) : Prop :=
  0 < k ∧ (∀ i, entry r.rows i i ≤ 10000*k) ∧
    ∀ t, 26106*k*multiplicity t ≤ price r.rows t +
      (if t = j then a else 0) + (if t = 1 then b else 0)

instance (r : MarkedPair.Receipt) (j : Fin 17) (a b k : ℤ) :
    Decidable (Pays r j a b k) := by unfold Pays; infer_instance

theorem Pays.bound {r : MarkedPair.Receipt} {j : Fin 17} {a b k : ℤ} (hr : Pays r j a b k)
    (h : Expansion x w) (z : ℝ)
    (hz : (a : ℝ)*w j + (b : ℝ)*w 1 ≤ 15368*(k : ℝ)*z) :
    26106 * total w ≤ 10000 * (∑ i, ‖x i‖^2) + 15368 * z := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hr.1
  have ht : (∑ i, (entry r.rows i i : ℝ) * ‖x i‖^2) ≤
      10000*(k : ℝ) * ∑ i, ‖x i‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast hr.2.1 i
  have hs : 26106*(k : ℝ)*total w ≤
      (∑ t, w t * (price r.rows t : ℝ)) + w j * (a : ℝ) + w 1 * (b : ℝ) := by
    have hv (t) : 26106*(k : ℝ)*(multiplicity t : ℝ) ≤ (price r.rows t : ℝ) +
        (if t = j then (a : ℝ) else 0) + (if t = 1 then (b : ℝ) else 0) := by
      exact_mod_cast hr.2.2 t
    have he := Finset.sum_le_sum (s := Finset.univ)
      (fun t _ => mul_le_mul_of_nonneg_left (hv t) (h.pos t))
    simp only [mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] at he
    rw [total,Finset.mul_sum]
    refine le_trans (le_of_eq ?_) he
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht,hs,hz,h.cross_bound r.rows]

end

end QubitSettings.Seven.Census.Thirteen.NineScore
