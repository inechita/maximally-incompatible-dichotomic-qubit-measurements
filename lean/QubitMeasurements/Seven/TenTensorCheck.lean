import QubitMeasurements.Seven.TenTensor

namespace QubitSettings.Seven.Census.Deletion.Ten.Tensor
open Finset
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def degree : D := ⟨13,14,10⟩
def decode (i : ℕ) : D := ⟨i%14,(i/14)%15,i/210⟩

theorem layout {d : D} (h : d.le degree) :
    d.index < 2310 ∧ decode d.index = d := by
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
    (xs.map f).sum = ∑ i ∈ range 2310, (coef xs i : R) * g i := by
  induction xs with
  | nil => simp [coef]
  | cons x xs ih =>
    have hh := (layout (hx x (by simp))).1
    have hc (i : ℕ) : coef (x::xs) i =
        (if i = x.exp.index then x.wt else 0) + coef xs i := by simp [coef]
    simp only [hc, Int.cast_add, add_mul, sum_add_distrib]
    rw [List.map_cons,List.sum_cons,he x (by simp),
      ih (fun m hm => hx m (by simp [hm])) (fun m hm => he m (by simp [hm]))]
    refine congrArg (· + ∑ i ∈ range 2310, (coef xs i : R) * g i) ?_
    simp [ite_mul,mem_range,hh]

theorem corner (p : P) : ∃ i ∈ range 2310, 0 < basis p degree (decode i) := by
  have pick (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 1) (n : ℕ) :
      ∃ i ≤ n, 0 < (1-x)^(n-i) * x^i := by
    rcases lo.eq_or_lt with he|hp
    · exact ⟨0,by omega,by simp [← he]⟩
    exact ⟨n,le_rfl,by simp [pow_pos hp]⟩
  obtain ⟨i,hi,hi'⟩ := pick _ p.k0 p.k1 13
  obtain ⟨j,hj,hj'⟩ := pick _ p.r0 p.r1 14
  obtain ⟨k,hk,hk'⟩ := pick _ p.w0 p.w1 10
  obtain ⟨a,b⟩ := layout (d := ⟨i,j,k⟩) ⟨hi,hj,hk⟩
  exact ⟨_,mem_range.mpr a,by rw [b]; exact mul_pos (mul_pos hi' hj') hk'⟩

def Code.check (u : Code) : Bool := decide (u.size < 2^511) && Digits.check 511 2310 u.raw

theorem Shows.positive {p : P} {u : Code} {a : ℝ}
    (hs : Shows p degree u a) (ht : u.check = true) : 0 < a := by
  obtain ⟨xs,hx,hp,hm,ha⟩ := hs
  simp only [Code.check, Bool.and_eq_true,decide_eq_true_eq] at ht
  have hb (i : ℕ) (_ : i < 2310) : |coef xs i| < ↑((2:ℕ)^511) := by
    exact (bound xs i).trans_lt (by rw [hm]; exact_mod_cast ht.1)
  have he := ht.2
  rw [← hp,grouped pack (fun i => (↑(Digits.radix 511 ^ i) : ℤ)) xs hx
    (by intro m _; unfold pack; rw [Int.cast_id, Nat.cast_pow])] at he
  simp only [Int.cast_id] at he
  have hc (i : ℕ) (hi : i ∈ range 2310) : 0 < (coef xs i : ℝ) := by
    exact_mod_cast Digits.sound (coef xs) hb he (mem_range.mp hi)
  rw [← ha,grouped _ (fun i => basis p degree (decode i)) xs hx
    (by intro m h; rw [(layout (hx m h)).2]; rfl)]
  apply sum_pos'
  · intro i hi
    refine mul_nonneg (hc i hi).le ?_
    have a1 := sub_nonneg.mpr p.k1
    have a2 := sub_nonneg.mpr p.r1
    have a3 := sub_nonneg.mpr p.w1
    have a4 := p.k0
    have a5 := p.r0
    have a6 := p.w0
    unfold basis
    positivity
  obtain ⟨i,hi,hb⟩ := corner p
  exact ⟨i,hi,mul_pos (hc i hi) hb⟩

end QubitSettings.Seven.Census.Deletion.Ten.Tensor
