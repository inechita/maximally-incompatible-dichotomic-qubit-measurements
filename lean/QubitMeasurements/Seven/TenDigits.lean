import QubitMeasurements.Basic

/-! Signed coefficient comparisons without carry.
The bits of the guard word are spaced one radix apart. A signed digit
with absolute value strictly below half the radix can be shifted into
a natural digit without carry. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Digits
open Finset
set_option maxHeartbeats 3000000

def radix (s : ℕ) := 2^(s+1)
def unitWord (s n : ℕ) := (radix s ^ n - 1) / (radix s - 1)
def word (s n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * radix s ^ i
def check (s n : ℕ) (x : ℤ) : Bool :=
  let u := unitWord s n
  let h := 2^s
  let b := h*u
  ((x + ↑((h-1)*u)).toNat &&& b) == b

variable {s n i : ℕ}

theorem units (s n : ℕ) : unitWord s n = ∑ i ∈ range n, radix s ^ i := by
  have hb : 1 < radix s := by unfold radix; exact one_lt_pow₀ (by decide) (by omega)
  have hh : (radix s-1)*(∑ i ∈ range n, radix s ^ i) = radix s ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih,Nat.sub_mul,one_mul,pow_succ]
      have h1 := Nat.pow_le_pow_left hb.le n
      rw [one_pow] at h1
      have h2 := Nat.mul_le_mul_right (radix s ^ n) hb.le
      rw [one_mul, mul_comm (radix s)] at h2
      rw [mul_comm (radix s)]
      omega
  unfold unitWord
  rw [← hh,Nat.mul_div_cancel_left _ (by omega)]

theorem shift_word (s n : ℕ) (f : ℕ → ℕ) :
    word s (n+1) f = f 0 + radix s * word s n (fun j => f (j+1)) := by
  unfold word
  rw [sum_range_succ',mul_sum,pow_zero,mul_one,add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem bit (f : ℕ → ℕ) (hb : ∀ j < n, f j < radix s) (hi : i < n) :
    (word s n f).testBit (s + (s+1)*i) = (f i).testBit s := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [shift_word]
    have hl := hb 0 (by omega)
    cases i with
    | zero =>
      rw [mul_zero, add_zero]
      have he : (f 0 + radix s * word s n (fun j => f (j+1))) % 2^(s+1) = f 0 := by
        unfold radix at *
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]
      have h := congrArg (fun t : ℕ => t.testBit s) he
      simpa using h
    | succ i =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.testBit_add]
      change Nat.testBit ((f 0 + radix s * word s n _) / radix s) _ = _
      rw [Nat.add_mul_div_left _ _ (by unfold radix; positivity),Nat.div_eq_of_lt hl,zero_add]
      exact ih (fun j => f (j+1)) (fun j hj => hb _ (by omega)) (by omega)

theorem mask_bit (hi : i < n) (s : ℕ) :
    (2^s*unitWord s n).testBit (s+(s+1)*i) = true := by
  have eq : 2^s*unitWord s n = word s n (fun _ => 2^s) := by
    rw [units,mul_sum]; rfl
  rw [eq,bit _ _ hi,Nat.testBit_two_pow_self]
  intro j _
  unfold radix
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem sound (f : ℕ → ℤ) (hb : ∀ j < n, |f j| < ↑((2:ℕ)^s))
    (h : check s n (∑ j ∈ range n, f j * ↑(radix s ^ j)) = true)
    (hi : i < n) : 0 < f i := by
  let a : ℕ := 2^s
  let g := fun j => (f j + ↑(a-1 : ℕ)).toNat
  have hp : 0 < (a:ℕ) := by unfold a; positivity
  have hg (j : ℕ) (hj : j < n) : (g j : ℤ) = f j + ↑(a-1 : ℕ) ∧ g j < radix s := by
    have hv : |f j| < (a:ℕ) := hb j hj
    have he : radix s = a*2 := by unfold radix a; rw [pow_succ]
    have hh := abs_lt.mp hv
    unfold g
    omega
  have eq : (∑ j ∈ range n, f j * ↑(radix s ^ j)) + ↑((a-1)*unitWord s n) =
      (word s n g : ℤ) := by
    rw [units,mul_sum,word,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [Nat.cast_mul,Nat.cast_mul,(hg j (mem_range.mp hj)).1,add_mul]
  dsimp only [check] at h
  rw [eq,Int.toNat_natCast,beq_iff_eq] at h
  have he := congrArg (fun v : ℕ => v.testBit (s+(s+1)*i)) h
  rw [Nat.testBit_and,mask_bit hi,bit g (fun j hj => (hg j hj).2) hi] at he
  have hv : a ≤ g i := by
    by_contra! lt
    rw [Nat.testBit_lt_two_pow lt] at he
    contradiction
  have := (hg i hi).1
  omega

theorem high_word : check 511 2310 (unitWord 511 2310) = true := by decide +kernel
theorem bad_middle : check 8 3 (1+512^2) = false := by decide +kernel
theorem false_sign : check 8 3 (1-512+512^2) = false := by decide +kernel

end QubitSettings.Seven.Census.Deletion.Ten.Digits
