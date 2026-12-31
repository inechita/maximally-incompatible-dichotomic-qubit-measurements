import QubitMeasurements.Seven.TenQuint

namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
open Finset
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def degree : D := ⟨14,6,9,10,11⟩
def decode (i : ℕ) : D := ⟨i%15,(i/15)%7,(i/105)%10,(i/1050)%11,i/11550⟩

theorem layout {d : D} (h : d.le degree) :
    d.index < 138600 ∧ decode d.index = d := by
  rcases d with ⟨a,b,c⟩
  simp only [D.le,degree,D.index,decode,D.mk.injEq] at *
  omega

def coef (xs : List Mon) (i : ℕ) : ℤ :=
  (xs.map fun m => if i = m.exp.index then m.wt else 0).sum

theorem bound (xs : List Mon) (i : ℕ) :
    |coef xs i| ≤ ((xs.map weight).sum : ℕ) := by
  induction xs with
  | nil => simp [coef]
  | cons x xs ih =>
    rw [show coef (x::xs) i = (if i = x.exp.index then x.wt else 0) + coef xs i by
          simp [coef],List.map_cons,List.sum_cons,Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    unfold weight
    split <;> simp

theorem grouped {R : Type} [CommRing R] (f : Mon → R) (g : ℕ → R) (xs : List Mon)
    (hx : ∀ m ∈ xs, m.exp.le degree)
    (he : ∀ m ∈ xs, f m = (m.wt:R) * g m.exp.index) :
    (xs.map f).sum = ∑ i ∈ range 138600, (coef xs i : R) * g i := by
  induction xs with
  | nil => simp [coef]
  | cons x xs ih =>
    have hh := (layout (hx x (by simp))).1
    have hc (i : ℕ) : coef (x::xs) i =
        (if i = x.exp.index then x.wt else 0) + coef xs i := by simp [coef]
    simp only [hc, Int.cast_add, add_mul, sum_add_distrib]
    rw [List.map_cons,List.sum_cons,he x (by simp),
      ih (fun m hm => hx m (by simp [hm])) (fun m hm => he m (by simp [hm]))]
    refine congrArg (· + ∑ i ∈ range 138600, (coef xs i : R) * g i) ?_
    simp [ite_mul,mem_range,hh]

def Code.check (u : Code) : Bool :=
  decide (u.size+1 < 2^511) && Digits.check 511 138600 (u.raw + ↑(Digits.unitWord 511 138600))

theorem Shows.nonneg {p : P} {u : Code} {a : ℝ}
    (hs : Shows p degree u a) (ht : u.check = true) : 0 ≤ a := by
  obtain ⟨xs,hx,hp,hm,ha⟩ := hs
  simp only [Code.check, Bool.and_eq_true,decide_eq_true_eq] at ht
  have hb (i : ℕ) (_ : i < 138600) : |coef xs i + 1| < ↑((2:ℕ)^511) := by
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_one]
    apply lt_of_le_of_lt (add_le_add_left (bound xs i) _)
    rw [hm]
    exact_mod_cast ht.1
  have he := ht.2
  rw [← hp,grouped pack (fun i => (↑(Digits.radix 511 ^ i) : ℤ)) xs hx
    (by intro m _; unfold pack; rw [Int.cast_id, Nat.cast_pow])] at he
  have hu : (∑ i ∈ range 138600, (coef xs i+1) * ↑(Digits.radix 511 ^ i)) =
      (∑ i ∈ range 138600, coef xs i * ↑(Digits.radix 511 ^ i)) +
      (↑(Digits.unitWord 511 138600) : ℤ) := by
    simp only [Digits.units,Nat.cast_sum,add_mul,one_mul,sum_add_distrib]
  simp only [Int.cast_id] at he
  rw [← hu] at he
  rw [← ha,grouped _ (fun i => basis p degree (decode i)) xs hx
    (by intro m h; rw [(layout (hx m h)).2]; rfl)]
  apply sum_nonneg
  intro i hi
  have ht := Digits.sound (fun j => coef xs j + 1) hb he (mem_range.mp hi)
  have hc : 0 ≤ coef xs i := by omega
  apply mul_nonneg (by exact_mod_cast hc)
  have a1 := sub_nonneg.mpr p.k1
  have a2 := sub_nonneg.mpr p.r1
  have a3 := sub_nonneg.mpr p.w1
  have a4 := p.k0
  have a5 := p.r0
  have a6 := p.w0
  have a7 := p.j0
  have a8 := p.h0
  have a9 := sub_nonneg.mpr p.j1
  have a10 := sub_nonneg.mpr p.h1
  unfold basis
  positivity

end QubitSettings.Seven.Census.Deletion.Ten.Quint
