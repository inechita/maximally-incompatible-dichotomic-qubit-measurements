import QubitMeasurements.Seven.TenDigits

/-! Kronecker substitution for five homogeneous binary forms.
The list of signed terms is existential and does not need to be expanded
by the evaluator. The mass bounds every collected coefficient. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 5000000

structure D where
  k : ℕ
  r : ℕ
  w : ℕ
  j : ℕ
  h : ℕ

def D.add (a b : D) : D := ⟨a.k+b.k,a.r+b.r,a.w+b.w,a.j+b.j,a.h+b.h⟩
def D.le (a b : D) := a.k ≤ b.k ∧ a.r ≤ b.r ∧ a.w ≤ b.w ∧ a.j ≤ b.j ∧ a.h ≤ b.h
def D.index (a : D) := a.k+15*a.r+105*a.w+1050*a.j+11550*a.h

structure P where
  k : ℝ
  r : ℝ
  w : ℝ
  j : ℝ
  h : ℝ
  k0 : 0 ≤ k
  k1 : k ≤ 1
  r0 : 0 ≤ r
  r1 : r ≤ 1
  w0 : 0 ≤ w
  w1 : w ≤ 1
  j0 : 0 ≤ j
  j1 : j ≤ 1
  h0 : 0 ≤ h
  h1 : h ≤ 1

def basis (p : P) (d a : D) :=
  (1-p.k)^(d.k-a.k)*p.k^a.k * ((1-p.r)^(d.r-a.r)*p.r^a.r) *
    ((1-p.w)^(d.w-a.w)*p.w^a.w) *
    ((1-p.j)^(d.j-a.j)*p.j^a.j) * ((1-p.h)^(d.h-a.h)*p.h^a.h)

theorem product (p : P) {a b d e : D} (h : a.le d) (g : b.le e) :
    basis p (d.add e) (a.add b) = basis p d a * basis p e b := by
  obtain ⟨x,y,z,t,u⟩ := h
  obtain ⟨x',y',z',t',u'⟩ := g
  unfold basis D.add
  dsimp
  rw [show d.k+e.k-(a.k+b.k)=(d.k-a.k)+(e.k-b.k) by omega,
    show d.r+e.r-(a.r+b.r)=(d.r-a.r)+(e.r-b.r) by omega,
    show d.w+e.w-(a.w+b.w)=(d.w-a.w)+(e.w-b.w) by omega,
    show d.j+e.j-(a.j+b.j)=(d.j-a.j)+(e.j-b.j) by omega,
    show d.h+e.h-(a.h+b.h)=(d.h-a.h)+(e.h-b.h) by omega]
  simp only [pow_add]
  ring

structure Mon where
  exp : D
  wt : ℤ

def Mon.times (x y : Mon) : Mon := ⟨x.exp.add y.exp, x.wt*y.wt⟩
def cross (xs ys : List Mon) : List Mon := xs.flatMap fun x => ys.map (x.times ·)

theorem cross_sum {R : Type} [CommSemiring R] (xs ys : List Mon) (f g h : Mon → R)
    (he : ∀ x ∈ xs, ∀ y ∈ ys, f (x.times y) = g x * h y) :
    ((cross xs ys).map f).sum = (xs.map g).sum * (ys.map h).sum := by
  induction xs with
  | nil => simp [cross]
  | cons x xs ih =>
    have eq : (ys.map (x.times ·)).map f = (ys.map h).map (g x * ·) := by
      rw [List.map_map,List.map_map]
      exact List.map_congr_left fun y hy => he x (by simp) y hy
    have hr := ih (fun t ht => he t (by simp [ht]))
    rw [show cross (x::xs) ys = (ys.map (x.times ·)) ++ cross xs ys from rfl,
      List.map_append, List.sum_append, eq, hr, List.map_cons, List.sum_cons, add_mul,
      List.sum_map_mul_left]
    rw [List.map_map]
    rfl

def pack (m : Mon) := m.wt * (Digits.radix 511 : ℤ)^m.exp.index
def weight (m : Mon) := m.wt.natAbs
def eval (p : P) (d : D) (m : Mon) : ℝ := m.wt * basis p d m.exp

structure Code where
  raw : ℤ
  size : ℕ

def Code.add (u v : Code) : Code := ⟨u.raw+v.raw,u.size+v.size⟩
def Code.mul (u v : Code) : Code := ⟨u.raw*v.raw,u.size*v.size⟩
def Code.atom (e : D) (n : ℤ) : Code := ⟨pack ⟨e,n⟩,n.natAbs⟩

def Shows (p : P) (d : D) (u : Code) (a : ℝ) : Prop :=
  ∃ xs : List Mon, (∀ m ∈ xs, m.exp.le d) ∧ (xs.map pack).sum = u.raw ∧
    (xs.map weight).sum = u.size ∧ (xs.map (eval p d)).sum = a

variable {p : P} {d e : D} {u v : Code} {a b : ℝ}

theorem atom (p : P) (h : e.le d) (n : ℤ) :
    Shows p d (.atom e n) (n * basis p d e) := by
  exact ⟨[⟨e,n⟩],by simpa using h,by simp [Code.atom],by simp [weight,Code.atom],
    by simp [eval]⟩

theorem Shows.add (h : Shows p d u a) (g : Shows p d v b) :
    Shows p d (u.add v) (a+b) := by
  obtain ⟨xs,hx,x1,x2,x3⟩ := h
  obtain ⟨ys,hy,y1,y2,y3⟩ := g
  refine ⟨xs++ys,?_,?_,?_,?_⟩
  · intro m hm
    exact (List.mem_append.mp hm).elim (hx m) (hy m)
  all_goals simp only [List.map_append,List.sum_append,x1,x2,x3,y1,y2,y3,Code.add]

theorem Shows.mul (h : Shows p d u a) (g : Shows p e v b) :
    Shows p (d.add e) (u.mul v) (a*b) := by
  obtain ⟨xs,hx,x1,x2,x3⟩ := h
  obtain ⟨ys,hy,y1,y2,y3⟩ := g
  refine ⟨cross xs ys,?_,?_,?_,?_⟩
  · intro m hm
    obtain ⟨x,hx',hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp hm
    obtain ⟨a1,a2,a3,a4,a5⟩ := hx x hx'
    obtain ⟨b1,b2,b3,b4,b5⟩ := hy y hy'
    exact ⟨Nat.add_le_add a1 b1,Nat.add_le_add a2 b2,Nat.add_le_add a3 b3,
      Nat.add_le_add a4 b4,Nat.add_le_add a5 b5⟩
  · rw [cross_sum xs ys pack pack pack _,x1,y1]
    · rfl
    intro x _ y _
    have eq : (x.exp.add y.exp).index = x.exp.index+y.exp.index := by
      simp [D.add,D.index]; omega
    simp only [pack,Mon.times,eq,pow_add]
    ring
  · rw [cross_sum xs ys weight weight weight _,x2,y2]
    · rfl
    intro x _ y _
    simp [weight,Mon.times,Int.natAbs_mul]
  · rw [cross_sum xs ys _ (eval p d) (eval p e) _,x3,y3]
    intro x h₁ y h₂
    simp only [eval,Mon.times,product p (hx x h₁) (hy y h₂),Int.cast_mul]
    ring

end QubitSettings.Seven.Census.Deletion.Ten.Quint
