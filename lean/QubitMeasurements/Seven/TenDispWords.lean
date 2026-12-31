import QubitMeasurements.Seven.TenDispProjection

/-! Literal pullbacks and second-flip branches for the seven A9 masks. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Displacement

local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem pullback {place : Thirteen.SixContacts.Place} {n : ℕ} {S : Finset (Fin 64)}
    {i j k : Fin 7} {p q : Fin 64} {x : Fin 7 → V}
    (bind : Transport.mask place.σ place.d S = unpack n) (h : Mark S i j k p q)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (unpack n))
    (ho : normSum x = R 7) :
    ∃ (u : Fin 7 → V) (s ξ μ : ℝ), Reduced (Transport.switch place.σ place.d x) u S i j p q s ξ μ := by
  have ht := Transport.switch_related place.σ place.d x
  rw [← bind] at he
  have hm := (Transport.exact_switch_iff place.σ place.d x S).mpr he
  have hy := ht.cap.trans_le hc
  have hz := ht.length.trans ho
  exact reduce hy hm hz (fun r => norm_pos_iff.mpr (nonzero_of_optimal hy hz r)) h

def S515 : Finset (Fin 64) := {3,12,13,15,17,19,21,48,49,51,52,60}

def place515 : Thirteen.SixContacts.Place :=
  ⟨⟨![5,4,1,0,2,6,3], ![3,2,4,6,1,0,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,1,1,-1]⟩

theorem bind515 : Transport.mask place515.σ place515.d S515 = unpack 687212596539 := by
  decide +kernel

theorem native515 : Mark S515 3 4 1 52 21 ∧
    (¬ Active S515 21 3) ∧ (Active S515 21 4) := by decide +kernel

theorem reduce515 {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (unpack 687212596539)) (ho : normSum x = R 7) :
    ∃ (u : Fin 7 → V) (s ξ μ : ℝ),
      Reduced (Transport.switch place515.σ place515.d x) u S515 3 4 52 21 s ξ μ :=
  pullback (place := place515) bind515 native515.1 hc he ho

def S748 : Finset (Fin 64) := {3,5,7,12,15,17,19,28,48,49,51,60}

def place748 : Thirteen.SixContacts.Place :=
  ⟨⟨![6,2,4,1,3,5,0], ![6,3,1,4,2,5,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

theorem bind748 : Transport.mask place748.σ place748.d S748 = unpack 3298542355795 := by
  decide +kernel

theorem native748 : Mark S748 3 4 5 7 5 ∧
    (¬ Active S748 5 3) ∧ (¬ Active S748 5 4) := by decide +kernel

theorem reduce748 {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (unpack 3298542355795)) (ho : normSum x = R 7) :
    ∃ (u : Fin 7 → V) (s ξ μ : ℝ),
      Reduced (Transport.switch place748.σ place748.d x) u S748 3 4 7 5 s ξ μ :=
  pullback (place := place748) bind748 native748.1 hc he ho

def S1324 : Finset (Fin 64) := {3,7,12,13,15,17,19,21,48,49,51,60}

def place1324 : Thirteen.SixContacts.Place :=
  ⟨⟨![4,3,2,0,1,6,5], ![3,4,2,1,0,6,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,1,1,-1,-1]⟩

theorem bind1324 : Transport.mask place1324.σ place1324.d S1324 = unpack 281483567815427 := by
  decide +kernel

theorem native1324 : Mark S1324 3 4 5 7 21 ∧
    (¬ Active S1324 21 3) ∧ (Active S1324 21 4) := by decide +kernel

theorem reduce1324 {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (unpack 281483567815427)) (ho : normSum x = R 7) :
    ∃ (u : Fin 7 → V) (s ξ μ : ℝ),
      Reduced (Transport.switch place1324.σ place1324.d x) u S1324 3 4 7 21 s ξ μ :=
  pullback (place := place1324) bind1324 native1324.1 hc he ho

def S1794 : Finset (Fin 64) := {0,5,7,16,20,21,24,28,30,31,32,39}

def place1794 : Thirteen.SixContacts.Place :=
  ⟨⟨![1,0,3,6,5,2,4], ![1,0,5,2,6,4,3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,-1,-1,1,1]⟩

theorem bind1794 : Transport.mask place1794.σ place1794.d S1794 = unpack 4503617345234991 := by
  decide +kernel

theorem native1794 : Mark S1794 0 1 4 39 32 ∧
    (Active S1794 32 0) ∧ (Active S1794 32 1) := by decide +kernel

theorem reduce1794 {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (unpack 4503617345234991)) (ho : normSum x = R 7) :
    ∃ (u : Fin 7 → V) (s ξ μ : ℝ),
      Reduced (Transport.switch place1794.σ place1794.d x) u S1794 0 1 39 32 s ξ μ :=
  pullback (place := place1794) bind1794 native1794.1 hc he ho

def S2170 : Finset (Fin 64) := {0,5,7,20,21,23,24,28,30,31,32,39}

def place2170 : Thirteen.SixContacts.Place :=
  ⟨⟨![2,0,3,6,1,4,5], ![1,4,0,2,5,6,3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,1,-1,-1,-1]⟩

theorem bind2170 : Transport.mask place2170.σ place2170.d S2170 = unpack 36099715519091163 := by
  decide +kernel

theorem native2170 : Mark S2170 0 1 4 39 32 ∧
    (Active S2170 32 0) ∧ (Active S2170 32 1) := by decide +kernel

theorem reduce2170 {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (unpack 36099715519091163)) (ho : normSum x = R 7) :
    ∃ (u : Fin 7 → V) (s ξ μ : ℝ),
      Reduced (Transport.switch place2170.σ place2170.d x) u S2170 0 1 39 32 s ξ μ :=
  pullback (place := place2170) bind2170 native2170.1 hc he ho

def S2403 : Finset (Fin 64) := {3,7,12,13,15,17,21,28,48,49,51,60}

def place2403 : Thirteen.SixContacts.Place :=
  ⟨⟨![5,1,3,0,2,6,4], ![3,1,4,2,6,0,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,1,-1,-1]⟩

theorem bind2403 : Transport.mask place2403.σ place2403.d S2403 = unpack 72626050139423975 := by
  decide +kernel

theorem native2403 : Mark S2403 3 4 5 7 21 ∧
    (¬ Active S2403 21 3) ∧ (Active S2403 21 4) := by decide +kernel

theorem reduce2403 {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (unpack 72626050139423975)) (ho : normSum x = R 7) :
    ∃ (u : Fin 7 → V) (s ξ μ : ℝ),
      Reduced (Transport.switch place2403.σ place2403.d x) u S2403 3 4 7 21 s ξ μ :=
  pullback (place := place2403) bind2403 native2403.1 hc he ho

def S2473 : Finset (Fin 64) := {3,12,13,15,17,21,28,48,49,51,52,60}

def place2473 : Thirteen.SixContacts.Place :=
  ⟨⟨![3,2,1,0,4,6,5], ![3,2,1,0,4,6,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,1,1,-1]⟩

theorem bind2473 : Transport.mask place2473.σ place2473.d S2473 = unpack 144680337053650503 := by
  decide +kernel

theorem native2473 : Mark S2473 3 4 1 52 21 ∧
    (¬ Active S2473 21 3) ∧ (Active S2473 21 4) := by decide +kernel

theorem reduce2473 {x : Fin 7 → V} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (unpack 144680337053650503)) (ho : normSum x = R 7) :
    ∃ (u : Fin 7 → V) (s ξ μ : ℝ),
      Reduced (Transport.switch place2473.σ place2473.d x) u S2473 3 4 52 21 s ξ μ :=
  pullback (place := place2473) bind2473 native2473.1 hc he ho

end QubitSettings.Seven.Census.Deletion.Ten.Displacement
