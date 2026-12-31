import QubitMeasurements.Seven.TenQuintCheck

/-! Homogenize to the coordinatewise maximum at sums. Keeping the LCM
of scalar denominators is important to the proven no-carry test. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def zero : D := ⟨0,0,0,0,0⟩
def dk : D := ⟨1,0,0,0,0⟩
def dr : D := ⟨0,1,0,0,0⟩
def dw : D := ⟨0,0,1,0,0⟩
def dj : D := ⟨0,0,0,1,0⟩
def dh : D := ⟨0,0,0,0,1⟩
def D.times (x : D) (n : ℕ) : D := ⟨x.k*n,x.r*n,x.w*n,x.j*n,x.h*n⟩
def D.join (x y : D) : D := ⟨max x.k y.k,max x.r y.r,max x.w y.w,max x.j y.j,max x.h y.h⟩
def D.minus (x y : D) : D := ⟨x.k-y.k,x.r-y.r,x.w-y.w,x.j-y.j,x.h-y.h⟩
def Code.val (a : ℤ) := Code.atom zero a
def Code.ones (e : D) := (Code.val 1).add (Code.atom e 1)
def Code.pow (u : Code) : ℕ → Code
  | 0 => .val 1
  | n+1 => (u.pow n).mul u
def pad (e : D) : Code :=
  (((((Code.ones dk).pow e.k).mul ((Code.ones dr).pow e.r)).mul ((Code.ones dw).pow e.w)).mul
     ((Code.ones dj).pow e.j)).mul ((Code.ones dh).pow e.h)
def Code.align (u : Code) (d e : D) (n : ℕ) :=
  (u.mul (pad (e.minus d))).mul (.val n)

variable {p : P} {d e : D} {u v : Code} {a b : ℝ}

theorem constant (p : P) (z : ℤ) : Shows p zero (.val z) z := by
  simpa only [basis,zero,Nat.sub_self,pow_zero,mul_one,Code.val] using
    atom p (d:=zero) (e:=zero) ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩ z

theorem ones (p : P) (h : e = dk ∨ e = dr ∨ e = dw ∨ e = dj ∨ e = dh) : Shows p e (.ones e) 1 := by
  have g := (atom p (e:=zero) (d:=e)
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ 1).add
    (atom p (e:=e) ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩ 1)
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simpa [basis,zero,dk,dr,dw,dj,dh,Code.ones,Code.val] using g

theorem repeats (h : Shows p d u 1) (n : ℕ) : Shows p (d.times n) (u.pow n) 1 := by
  induction n with
  | zero => simpa [D.times,Code.pow,zero] using constant p 1
  | succ n ih =>
    simpa [D.times,D.add,Nat.mul_succ,Code.pow] using ih.mul h

theorem padding (p : P) (e : D) : Shows p e (pad e) 1 := by
  have g := ((((repeats (ones p (e:=dk) (.inl rfl)) e.k).mul
    (repeats (ones p (e:=dr) (.inr (.inl rfl))) e.r)).mul
    (repeats (ones p (e:=dw) (.inr (.inr (.inl rfl)))) e.w)).mul
    (repeats (ones p (e:=dj) (.inr (.inr (.inr (.inl rfl))))) e.j)).mul
    (repeats (ones p (e:=dh) (.inr (.inr (.inr (.inr rfl))))) e.h)
  simpa [dk,dr,dw,dj,dh,D.times,D.add,pad] using g

theorem Shows.align (h : Shows p d u a) (hde : d.le e) (n : ℕ) :
    Shows p e (u.align d e n) (a*n) := by
  have g := (h.mul (padding p (e.minus d))).mul (constant p n)
  have j : (d.add (e.minus d)).add zero = e := by
    simp only [D.add,D.minus,zero,Nat.add_zero,Nat.add_sub_of_le hde.1,
      Nat.add_sub_of_le hde.2.1,Nat.add_sub_of_le hde.2.2.1,
      Nat.add_sub_of_le hde.2.2.2.1,Nat.add_sub_of_le hde.2.2.2.2]
  rw [j, mul_one,Int.cast_natCast] at g
  exact g

structure Form where
  deg : D
  den : ℕ
  code : Code

def Form.rat (n : ℤ) (d : ℕ) : Form := ⟨zero,d,.val n⟩
def Form.mul (x y : Form) : Form :=
  ⟨x.deg.add y.deg,x.den*y.den,x.code.mul y.code⟩
def Form.add (x y : Form) : Form :=
  let j := x.deg.join y.deg
  let t := Nat.lcm x.den y.den
  ⟨j,t,(x.code.align x.deg j (t/x.den)).add (y.code.align y.deg j (t/y.den))⟩
def Form.good (x : Form) : Bool :=
  decide (x.deg.k ≤ 14 ∧ x.deg.r ≤ 6 ∧ x.deg.w ≤ 9 ∧ x.deg.j ≤ 10 ∧ x.deg.h ≤ 11) &&
    (x.code.align x.deg degree 1).check

def Rep (p : P) (x : Form) (a : ℝ) := 0 < x.den ∧ Shows p x.deg x.code (x.den*a)
variable {x y : Form}

theorem rat (p : P) (n : ℤ) {d : ℕ} (hd : 0 < d) :
    Rep p (.rat n d) (n/d) := by
  refine ⟨hd,?_⟩
  change Shows p zero (.val n) ((d:ℝ)*(n/d))
  rw [mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]
  exact constant _ _

theorem Rep.mul (h : Rep p x a) (g : Rep p y b) : Rep p (x.mul y) (a*b) := by
  refine ⟨Nat.mul_pos h.1 g.1,?_⟩
  have eq : (↑(x.mul y).den : ℝ)*(a*b) = x.den*a*(y.den*b) := by
    simp only [Form.mul,Nat.cast_mul];ring
  rw [eq]
  exact h.2.mul g.2

theorem Rep.lift (h : Rep p x a) {j : D} (hj : x.deg.le j) {t : ℕ} (ht : x.den ∣ t) :
    Shows p j (x.code.align x.deg j (t/x.den)) (t*a) := by
  have e : (x.den:ℝ)*↑(t/x.den) = t := by exact_mod_cast Nat.mul_div_cancel' ht
  rw [← e,mul_right_comm]
  exact h.2.align hj _

theorem Rep.add (h : Rep p x a) (g : Rep p y b) : Rep p (x.add y) (a+b) := by
  refine ⟨Nat.lcm_pos h.1 g.1,?_⟩
  rw [mul_add]
  exact (h.lift (j:=x.deg.join y.deg) ⟨le_max_left _ _,le_max_left _ _,le_max_left _ _,le_max_left _ _,le_max_left _ _⟩
    (Nat.dvd_lcm_left x.den y.den)).add
    (g.lift ⟨le_max_right _ _,le_max_right _ _,le_max_right _ _,le_max_right _ _,le_max_right _ _⟩
      (Nat.dvd_lcm_right x.den y.den))

theorem Rep.nonneg (h : Rep p x a) (ht : x.good = true) : 0 ≤ a := by
  simp only [Form.good,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hp := (h.2.align (e:=degree) ht.1 1).nonneg ht.2
  simp only [Nat.cast_one,mul_one] at hp
  exact nonneg_of_mul_nonneg_right hp (by exact_mod_cast h.1 : (0:ℝ) < x.den)

def Form.n (n : ℕ) := Form.rat n 1
def Form.neg (x : Form) := (Form.rat (-1) 1).mul x
def Form.sub (x y : Form) := x.add y.neg
def Form.div (x : Form) (n : ℕ) := x.mul (.rat 1 n)
def Form.sq (x : Form) := x.mul x

variable {p : P} {x y : Form} {a b : ℝ}

theorem nat (p : P) (n : ℕ) : Rep p (.n n) n := by
  simpa only [Int.cast_natCast,Nat.cast_one,div_one,Form.n] using rat p n (d:=1) Nat.zero_lt_one

theorem Rep.neg (h : Rep p x a) : Rep p x.neg (-a) := by
  simpa only [Form.neg,Int.cast_neg,Int.cast_one,Nat.cast_one,div_one,neg_one_mul] using
    (rat p (-1) (d:=1) Nat.zero_lt_one).mul h

theorem Rep.sub (h : Rep p x a) (g : Rep p y b) : Rep p (x.sub y) (a-b) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem Rep.div (h : Rep p x a) (n : ℕ) (hn : 0 < n) : Rep p (x.div n) (a/n) := by
  simpa only [Form.div,Int.cast_one,div_eq_mul_inv,one_mul] using h.mul (rat p 1 hn)

theorem Rep.sq (h : Rep p x a) : Rep p x.sq (a^2) := by
  rw [pow_two]
  exact h.mul h

def Form.ofQ (q : ℚ) := Form.rat q.num q.den

theorem rational (p : P) (q : ℚ) : Rep p (.ofQ q) q := by
  simpa only [Rat.cast_def q,Form.ofQ] using rat p q.num q.den_pos

def axis (d : D) (l h : ℚ) : Form :=
  ((Form.ofQ l).mul ⟨d,1,.val 1⟩).add ((Form.ofQ h).mul ⟨d,1,.atom d 1⟩)

theorem axis_rep (p : P) (d : D) (l h : ℚ) :
    Rep p (axis d l h) (↑l*basis p d zero + ↑h*basis p d d) := by
  have h₀ : Rep p ⟨d,1,.val 1⟩ (basis p d zero) := by
    refine ⟨Nat.zero_lt_one,?_⟩
    simpa only [Nat.cast_one,Int.cast_one,Code.val] using
      atom p (d:=d) (e:=zero) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ 1
  have h₁ : Rep p ⟨d,1,.atom d 1⟩ (basis p d d) := by
    refine ⟨Nat.zero_lt_one,?_⟩
    simpa only [Nat.cast_one,Int.cast_one,Code.val] using
      atom p (d:=d) (e:=d) ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩ 1
  exact ((rational p l).mul h₀).add ((rational p h).mul h₁)

theorem parameter {l h a : ℝ} (hl : l ≤ a) (hh : a ≤ h) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ l*(1-t)+h*t=a := by
  rcases (hl.trans hh).eq_or_lt with e|e
  · exact ⟨0,le_rfl,zero_le_one,by simp [hl.antisymm (hh.trans e.ge)]⟩
  have ep := sub_pos.mpr e
  refine ⟨(a-l)/(h-l),div_nonneg (sub_nonneg.mpr hl) ep.le,
    (div_le_one ep).mpr (sub_le_sub_right hh _),?_⟩
  field_simp;ring


theorem Rep.cube {p : P} {x : Form} {a : ℝ} (h : Rep p x a) : Rep p ((x.sq).mul x) (a^3) := by
  rw [pow_succ]
  exact h.sq.mul h

end QubitSettings.Seven.Census.Deletion.Ten.Quint
