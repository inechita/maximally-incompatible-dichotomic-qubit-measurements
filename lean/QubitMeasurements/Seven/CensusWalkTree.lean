import QubitMeasurements.Seven.CensusWalkBank

/-! The high and low masks use absolute sign-word positions. A test at the deletion limit may use the entire high mask. Before saturation it may use only the forced low mask. The traversal has no trusted leaf. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

abbrev Matcher := ℕ → ℕ → Bool

def terminal (b : Bank) (accept : Matcher) (n lo hi w : ℕ) : Bool :=
  let j := (w >>> 1) % 128
  if j = 127 then (n == 0) && accept hi (w >>> 8)
  else decide (j < b.count) &&
    ((b.bits j &&& (if n = 0 then hi else lo)) == b.bits j)

def probe (w : ℕ) : W := Fin.ofNat 64 ((w >>> 1) % 64)
def firstSize (w : ℕ) : ℕ := (w >>> 7) % 65536
def deleted (w : ℕ) : ℕ := (w >>> 23) % (1 <<< firstSize w)
def retained (w : ℕ) : ℕ := w >>> (23 + firstSize w)

def walk (b : Bank) (accept : Matcher) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, lo, hi, w => terminal b accept n lo hi w
  | f+1, n, lo, hi, w =>
    if w.testBit 0 then
      let t := probe w
      hi.testBit t.val &&
        (walk b accept f (n-1) lo (hi ^^^ 2^t.val) (deleted w) &&
         walk b accept f n (lo ||| 2^t.val) hi (retained w))
    else terminal b accept n lo hi w

variable {S : Finset W} {n lo hi w f : ℕ} {b : Bank} {accept : Matcher}
variable {P : Finset W → Prop}

theorem terminal_sound
    (hb : ∀ j < b.count, Hit S (b.bits j))
    (ha : ∀ t z, accept t z = true → P (unpack t))
    (hs : Bounds S n lo hi) (h : terminal b accept n lo hi w = true) : P S := by
  unfold terminal at h
  dsimp only at h
  split at h
  · obtain ⟨hz,hw⟩ := Bool.and_eq_true_iff.mp h
    rw [hs.closed (eq_of_beq hz)]
    exact ha _ _ hw
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exfalso
    apply hb _ h.1
    apply Finset.Subset.trans (sub h.2)
    split
    · rename_i hz
      exact (hs.closed hz).symm.subset
    · exact hs.lower

theorem walk_sound
    (hb : ∀ j < b.count, Hit S (b.bits j))
    (ha : ∀ t z, accept t z = true → P (unpack t))
    (hs : Bounds S n lo hi) (h : walk b accept f n lo hi w = true) : P S := by
  induction f generalizing n lo hi w with
  | zero => exact terminal_sound hb ha hs h
  | succ f ih =>
    rw [walk] at h
    split at h
    · dsimp only at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨ht,h1,h2⟩ := h
      by_cases e : probe w ∈ S
      · exact ih (hs.keep e) h2
      · exact ih (hs.drop e (mem.mpr ht)) h1
    · exact terminal_sound hb ha hs h

end QubitSettings.Seven.Census.Deletion
