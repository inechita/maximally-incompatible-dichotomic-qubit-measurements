import QubitMeasurements.Seven.CensusWalkWinner

/-!
# Bitwise signed permutations on complete contact sets

One operation exchanges disjoint pairs of word positions at a common
distance. Six single flips and fifteen coordinate transpositions away
from the anchor each need one operation. Exchanging the anchor and the
last coordinate toggles the other five bits when the last bit is set.
-/

namespace QubitSettings.Seven.Census.Deletion.Exchange

local notation "W" => Fin 64

def stage (a d m : ℕ) : ℕ :=
  let z := (m ^^^ (m >>> d)) &&& a
  m ^^^ z ^^^ (z <<< d)

def readAt (a d i : ℕ) : ℕ :=
  if a.testBit i then d+i else if (a <<< d).testBit i then i-d else i

theorem stage_spec {a d : ℕ} (h : a &&& (a <<< d) = 0) (m i : ℕ) :
    (stage a d m).testBit i = m.testBit (readAt a d i) := by
  have he := congrArg (fun n : ℕ => n.testBit i) h
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit] at he
  simp only [stage,readAt,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Nat.testBit_and]
  by_cases hi : i ≥ d
  · rw [Nat.add_sub_of_le hi]
    cases h₁ : a.testBit i <;> cases h₂ : a.testBit (i-d) <;>
      simp [hi,h₁,h₂] at he ⊢
    cases m.testBit i <;> cases m.testBit (i-d) <;> rfl
  · cases h₁ : a.testBit i <;> simp [hi]

def low (s : Fin 22) : ℕ := (0xaaaaaaaaaaaaaaaa22222222222222220a0a0a0a0a0a0a0a0c0c0c0c0c0c0c0c00aa00aa00aa00aa00cc00cc00cc00cc00f000f000f000f00000aaaa0000aaaa0000cccc0000cccc0000f0f00000f0f00000ff000000ff0000000000aaaaaaaa00000000cccccccc00000000f0f0f0f000000000ff00ff0000000000ffff0000555555555555555533333333333333330f0f0f0f0f0f0f0f00ff00ff00ff00ff0000ffff0000ffff00000000ffffffff >>> (64*s.val)) % 2^64
def gap (s : Fin 22) : ℕ := (0xfc10c21c610f38c21f79c610042108420 >>> (6*s.val)) % 64
def label (s : Fin 22) : ℕ := (0x3003503402c03302b02303202a02201a0310290210190110760ad12421b412809 >>> (12*s.val)) % 4096

def swap (s : Fin 22) : Equiv.Perm (Fin 7) :=
  Equiv.swap (Fin.ofNat 7 (label s % 8)) (Fin.ofNat 7 ((label s >>> 3) % 8))

def signs (s : Fin 22) := Slack.word (Fin.ofNat 64 (label s >>> 6))

def change (s : Fin 22) (m : ℕ) : ℕ :=
  if s.val = 21 then
    stage 0xaaaaaaaa 32 (stage 0xaaaa0000aaaa 16 (stage 0xaa00aa00aa00aa 8 (stage 0xa0a0a0a0a0a0a0a 4 (stage 0x2222222222222222 2 (m)))))
  else stage (low s) (gap s) m

def origin (s : Fin 22) (i : ℕ) : ℕ :=
  if s.val = 21 then
    readAt 0x2222222222222222 2 (readAt 0xa0a0a0a0a0a0a0a 4 (readAt 0xaa00aa00aa00aa 8 (readAt 0xaaaa0000aaaa 16 (readAt 0xaaaaaaaa 32 (i)))))
  else readAt (low s) (gap s) i

theorem disjoint : ∀ s, low s &&& (low s <<< gap s) = 0 := by decide +kernel

theorem read_change (s : Fin 22) (m i : ℕ) :
    (change s m).testBit i = m.testBit (origin s i) := by
  unfold change origin
  split
  · rw [stage_spec (a := 0xaaaaaaaa) (d := 32) (by decide),
      stage_spec (a := 0xaaaa0000aaaa) (d := 16) (by decide),
      stage_spec (a := 0xaa00aa00aa00aa) (d := 8) (by decide),
      stage_spec (a := 0xa0a0a0a0a0a0a0a) (d := 4) (by decide),
      stage_spec (a := 0x2222222222222222) (d := 2) (by decide)]
  · exact stage_spec (disjoint s) m i

set_option maxHeartbeats 12000000 in
theorem route : ∀ (s : Fin 22) (t : W),
    origin s t.val = (Transport.perm (swap s) (signs s) t).val := by decide +kernel

theorem step (s : Fin 22) {m : ℕ} (h : Listed (unpack m)) :
    Listed (unpack (change s m)) := by
  apply listed_pull (σ := swap s) (d := signs s)
  convert h using 1
  ext u
  obtain ⟨t,rfl⟩ := (Transport.perm (swap s) (signs s)).surjective u
  rw [Transport.mem_mask,mem,mem,read_change,route]

def play : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => m
  | n+1, m, w => play n (change (Fin.ofNat 22 (w % 32)) m) (w >>> 5)

theorem play_sound (n m w : ℕ) (h : Listed (unpack m)) :
    Listed (unpack (play n m w)) := by
  induction n generalizing m w with
  | zero => exact h
  | succ _ ih => exact ih _ _ (step _ h)

end QubitSettings.Seven.Census.Deletion.Exchange
