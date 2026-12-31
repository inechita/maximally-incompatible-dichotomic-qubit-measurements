import QubitMeasurements.Seven.ThirteenCheck
import QubitMeasurements.Seven.ThirteenSeeds8
import QubitMeasurements.Seven.ThirteenGram

/-!
# Ten omitted rows

The chamber separates on the retained rows together with its ten
omitted samples. The general dimension bound and pivot recursion
therefore apply with depth ten. Unit pivots use only rows
whose nonnegativity survives. The minimum may be zero or tied.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten.Rays

open Thirteen
open Cone (Feasible Spans sectionSpace mem_section)
open Interpolation (mem_retained)

structure Pivots (n : ℕ) where
  seeds : Fin n → Thirteen.Seed
  tree : Thirteen.Plan n 10

namespace Pivots

variable {n : ℕ} (r : Pivots n)

def slack (i : Fin n) := (r.seeds i).slack

def support (i : Fin n) := (r.seeds i).support

def distinct (i j : Fin n) : Bool :=
  i == j || (r.support j &&& r.support i) != r.support j

def localCheck (a : Fin 11) (m : ℕ) : Bool :=
  let z := marks a m (List.finRange 22)
  (List.finRange n).all fun i =>
    ((r.support i &&& z) == 0 && r.support i != 0) &&
      (List.finRange n).all (r.distinct i)

def Good (a : Fin 11) (m : ℕ) : Prop :=
  (∑ k : Fin 22, if m.testBit k.val then 1 else 0) = (10 : ℕ) ∧
  r.localCheck a m = true ∧
  Thirteen.verify r.slack 10 r.tree [] (fun _ => true) = true

instance (a : Fin 11) (m : ℕ) : Decidable (r.Good a m) := by
  unfold Good
  infer_instance

variable {r} {a : Fin 11} {m : ℕ}

theorem Good.row (h : r.Good a m) (i : Fin n) :
    (r.support i &&& marks a m (List.finRange 22) = 0 ∧ r.support i ≠ 0) ∧
      ∀ j : Fin n, i = j ∨ r.support j &&& r.support i ≠ r.support j := by
  have hi := List.all_eq_true.mp h.2.1 i (List.mem_finRange i)
  simpa only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true,
    List.mem_finRange, true_implies, distinct, Bool.or_eq_true] using hi

theorem Good.feasible (h : r.Good a m) (i : Fin n) :
    Feasible (sectionSpace a m) Finset.univ (point (r.slack i)) := by
  refine ⟨mem_section.mpr ⟨(r.seeds i).fits.extend a, ?_⟩, fun t _ => Nat.cast_nonneg _⟩
  intro t ht
  obtain ⟨k, hk, rfl⟩ := mem_retained.mp ht
  have hz := Seed.vanishes (s := r.seeds i) (h.row i).1.1 hk
  simp [point, slack, hz]

theorem Good.spans (h : r.Good a m) :
    Spans (sectionSpace a m) Finset.univ (Finset.univ.image fun i => point (r.slack i)) := by
  have hb := Thirteen.bound (d := 10) a m (by simpa [Finset.sum_boole] using h.1)
  intro x hx
  exact Thirteen.verify_sound r.slack _ (fun i => Finset.mem_image_of_mem (fun j => point (r.slack j)) (Finset.mem_univ i))
    10 r.tree [] (fun _ => true) h.2.2 _ hb
    (fun i _ => (h.feasible i).1) x hx.1 (fun t _ => hx.2 t (Finset.mem_univ _))

def Good.family (h : r.Good a m) : Family n a m where
  slack := r.slack
  codes i := (r.seeds i).code
  fits i := (r.seeds i).fits
  feasible := h.feasible
  sep i j := by
    by_cases he : i = j
    · have hn : (r.seeds j).support &&& 0 ≠ (r.seeds j).support := by
        rw [Nat.and_zero]
        exact (h.row j).1.2.symm
      obtain ⟨t, ht, _⟩ := Seed.witness hn
      exact ⟨t, ht, fun hne => (hne he).elim⟩
    · obtain ⟨t, ht, hb⟩ := Seed.witness (s := r.seeds j) (((h.row i).2 j).resolve_left he)
      have hz : digit (r.seeds i).slack t = 0 := by
        change (r.seeds i).support.testBit t.val = false at hb
        simpa [(r.seeds i).test] using hb
      exact ⟨t, ht, fun _ => by simp [point, slack, hz]⟩
  spans := h.spans

end Pivots

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh293 : Thirteen.Fits 416845147667701757575836525657432517738080793972277514496 82529335880301090954298693 ∧ Thirteen.Supports 416845147667701757575836525657432517738080793972277514496 225176545447116 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed293 : Seed := ⟨_, _, _, fresh293.1, fresh293.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh297 : Thirteen.Fits 6993501079344627253110722687464192425886239309516716742513066001 82529631100263864347153477 ∧ Thirteen.Supports 6993501079344627253110722687464192425886239309516716742513066001 14355442858917939 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed297 : Seed := ⟨_, _, _, fresh297.1, fresh297.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh298 : Thirteen.Fits 6993501079344627253110722710061413155172519175975543711859736576 82529631100262760539505733 ∧ Thirteen.Supports 6993501079344627253110722710061413155172519175975543711859736576 14355446278179840 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed298 : Seed := ⟨_, _, _, fresh298.1, fresh298.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh304 : Thirteen.Fits 1790336276312224576796345007990833261026877263236279486083344896256 82529040804453505639404613 ∧ Thirteen.Supports 1790336276312224576796345007990833261026877263236279486083344896256 57421771435671756 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed304 : Seed := ⟨_, _, _, fresh304.1, fresh304.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh308 : Thirteen.Fits 6928706295070929573599405754551358933890831838963584417213600446283776 83738261771955653262459973 ∧ Thirteen.Supports 6928706295070929573599405754551358933890831838963584417213600446283776 361700866801049760 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed308 : Seed := ⟨_, _, _, fresh308.1, fresh308.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh310 : Thirteen.Fits 6928706295071323424577894067770697418017813647635867528301387134795776 83738260614548209933763653 ∧ Thirteen.Supports 6928706295071323424577894067770697418017813647635867528301387134795776 361871954212659360 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed310 : Seed := ⟨_, _, _, fresh310.1, fresh310.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh347 : Thirteen.Fits 117331583984314892641214821192017924631034813838411999271358396276740609 82458206527668431965475912 ∧ Thirteen.Supports 117331583984314892641214821192017924631034813838411999271358396276740609 927026830744960861 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed347 : Seed := ⟨_, _, _, fresh347.1, fresh347.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh348 : Thirteen.Fits 117333169863530238143453590925396625306102073646344720321076693181731329 82448761794456402338858072 ∧ Thirteen.Supports 117333169863530238143453590925396625306102073646344720321076693181731329 931811899711913821 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed348 : Seed := ⟨_, _, _, fresh348.1, fresh348.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh423 : Thirteen.Fits 28276454888143769607152907358578753913472919881613693108757537230863466752 64324336459718531362341958 ∧ Thirteen.Supports 28276454888143769607152907358578753913472919881613693108757537230863466752 2615786874691957284 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed423 : Seed := ⟨_, _, _, fresh423.1, fresh423.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh431 : Thirteen.Fits 28276456487955137821003062355481705702815830511016801781153799416352670209 64315446286251686701053272 ∧ Thirteen.Supports 28276456487955137821003062355481705702815830511016801781153799416352670209 2644315809680523125 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed431 : Seed := ⟨_, _, _, fresh431.1, fresh431.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh449 : Thirteen.Fits 28276456593680418819420459709815647650576437361415246281721720600427299329 64320167499813055765959512 ∧ Thirteen.Supports 28276456593680418819420459709815647650576437361415246281721720600427299329 2663649622144011637 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed449 : Seed := ⟨_, _, _, fresh449.1, fresh449.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fresh451 : Thirteen.Fits 28276456685446122341246592202997342277923081513196669734929369246523785729 64324318017214178532807512 ∧ Thirteen.Supports 28276456685446122341246592202997342277923081513196669734929369246523785729 2665338566392887157 :=
  ⟨Thirteen.fit_of_fast (by decide +kernel), by decide +kernel⟩

def seed451 : Seed := ⟨_, _, _, fresh451.1, fresh451.2⟩

end QubitSettings.Seven.Census.Deletion.Ten.Rays
