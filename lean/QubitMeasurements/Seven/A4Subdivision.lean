import QubitMeasurements.Seven.A4Band

/-!
# Closed subdivision for a necessary condition on the A4 chart

The two children share their midpoint. Their endpoints are computed
from the parent, never supplied by the certificate. Every successful
node requires two checked children, including zero-width children.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4.Boxes

structure Box where
  f : Band
  d : Band
  p : Band

def root : Box := ⟨⟨293000000,800000000⟩, ⟨77000000,470000000⟩, ⟨0,470000000⟩⟩

structure Fits (b : Box) (s : Parameters) : Prop where
  f : In s.f b.f
  d : In s.d b.d
  p : In s.p b.p

def Free (b : Box) : Prop := ∀ s : Parameters, Fits b s → s.Domain → ¬ Pass s.bound6 s.bound7 s.T

inductive Axis where
  | f | d | p

def mid (a : Band) := (a.lo + a.hi) / 2
def lower (a : Band) : Band := ⟨a.lo, mid a⟩
def upper (a : Band) : Band := ⟨mid a, a.hi⟩

def changeBand (b : Box) (op : Band → Band) : Axis → Box
  | .f => {b with f := op b.f}
  | .d => {b with d := op b.d}
  | .p => {b with p := op b.p}

theorem covers {x : ℝ} {a : Band} (ha : In x a) : In x (lower a) ∨ In x (upper a) := by
  rcases le_total x (val (mid a)) with h|h
  · exact Or.inl ⟨ha.1,h⟩
  · exact Or.inr ⟨h,ha.2⟩

theorem midpoint {a : Band} (ha : a.lo ≤ a.hi) :
    In (val (mid a)) (lower a) ∧ In (val (mid a)) (upper a) := by
  have h : a.lo ≤ mid a ∧ mid a ≤ a.hi := by unfold mid; omega
  exact ⟨⟨val_le.mpr h.1, le_rfl⟩, ⟨le_rfl, val_le.mpr h.2⟩⟩

theorem join (b : Box) (i : Axis) (hl : Free (changeBand b lower i))
    (hr : Free (changeBand b upper i)) : Free b := by
  intro s h
  cases i with
  | f =>
    rcases covers h.f with e|e
    · exact hl s ⟨e,h.d,h.p⟩
    · exact hr s ⟨e,h.d,h.p⟩
  | d =>
    rcases covers h.d with e|e
    · exact hl s ⟨h.f,e,h.p⟩
    · exact hr s ⟨h.f,e,h.p⟩
  | p =>
    rcases covers h.p with e|e
    · exact hl s ⟨h.f,h.d,e⟩
    · exact hr s ⟨h.f,h.d,e⟩

inductive Plan where
  | leaf
  | missing
  | fork (i : Axis) (l r : Plan)

def run (check : Box → Bool) (b : Box) : Plan → Bool
  | .leaf => check b
  | .missing => false
  | .fork i l r => run check (changeBand b lower i) l && run check (changeBand b upper i) r

theorem run_sound {check : Box → Bool} (hc : ∀ b, check b = true → Free b)
    (b : Box) (e : Plan) (h : run check b e = true) : Free b := by
  induction e generalizing b with
  | leaf => exact hc b h
  | missing => contradiction
  | fork i l r ih jh =>
    rw [run, Bool.and_eq_true] at h
    exact join b i (ih _ h.1) (jh _ h.2)

def rad (b : Box) := minus (pt 1) (prod b.d b.d)
def large (b : Box) := plus b.f (prod b.d b.p)

def weak (b : Box) : Bool :=
  decide (b.f.hi ≤ b.p.lo) ||
  decide ((prod b.d (large b)).hi < (prod b.p (rad b)).lo)

theorem one_in : In 1 (pt 1) := by simpa using in_pt 1

theorem rad_in {s : Parameters} {b : Box} (h : Fits b s) (hd : s.Domain) :
    In s.r (rad b) :=
  one_in.sub h.d.square (sub_nonneg.mp hd.radius.le)

theorem weak_sound (b : Box) (hb : weak b = true) : Free b := by
  intro s h hd _
  simp only [weak, Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with e|e
  · have h1 := hd.lengths s.b (by simp)
    have hp := hd.slope.2
    have hf : s.f ≤ s.p := h.f.2.trans ((val_le.mpr e).trans h.p.1)
    unfold Parameters.f at hf
    linarith
  · have hr := h.p.mul (rad_in h hd)
    have hg := h.d.mul (h.f.add (h.d.mul h.p))
    exact e.not_ge (val_le.mp (hr.1.trans (hd.weak.trans hg.2)))

end QubitSettings.Seven.Census.Thirteen.A4.Boxes
