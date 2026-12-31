import QubitMeasurements.Seven.TenCapBridge
import QubitMeasurements.Seven.TenNewRays

/-! Full and merged frame payments on the same two marked columns. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Capped

open Thirteen.SixContacts (Place Form ray)
open Thirteen.Twin (long short)
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def key63 : Place :=
  ⟨⟨![1,0,2,3,4,6,5], ![1,0,2,3,4,6,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,1]⟩

def orient63 : Place :=
  ⟨⟨![0,1,3,5,2,4,6], ![0,1,4,2,5,3,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,-1,-1,1]⟩

def rows63 : Finset (Fin 64) := {7,15,34,35,43,47,48,50,56,57,59,61}

def original63 : Fin 14 → Form 7 × Bool :=
  ![(⟨1,[(3,![1,1,0,0,0,0,1])]⟩,true),(⟨1,[(3,![1,1,0,0,0,1,0])]⟩,true),(⟨1,[(3,![1,1,-1,0,0,0,0])]⟩,true),(⟨1,[(3,![1,1,0,0,1,0,0])]⟩,true),(⟨1,[]⟩,true),(⟨1,[(3,![1,0,0,0,-1,0,1])]⟩,true),(⟨1,[(3,![0,1,0,0,1,0,-1])]⟩,true),(⟨1,[(3,![1,0,1,0,0,1,0])]⟩,true),(⟨1,[(3,![0,1,-1,0,0,-1,0])]⟩,true),(⟨1,[(3,![0,0,1,0,1,1,0])]⟩,true),(⟨1,[(3,![1,1,1,0,1,1,0])]⟩,true),(⟨1,[(3,![0,0,1,-1,0,0,1])]⟩,true),(⟨2404219463100,[(10101762450,![34,21,21,0,0,21,21]), (109011825,![0,278,91,-238,238,91,91]), (55244475,![0,0,369,-238,238,91,91]), (3285126,![0,0,0,850,749,1274,-1309]), (307746,![0,0,0,0,1313,1288,-833]), (854850,![0,0,0,0,0,153,-49]), (17958688800,![0,0,0,0,0,0,1])]⟩,false),(⟨1,[(3,![0,0,0,1,0,1,-1])]⟩,true)]

def reduced63 : Fin 14 → Form 6 × Bool :=
  ![(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![1,0,-1,0,1,0])]⟩,true),(⟨1,[(1,![1,0,-1,0,1,0])]⟩,true),(⟨1,[(1,![1,0,0,-1,0,1])]⟩,true),(⟨1,[(1,![1,0,0,-1,0,1])]⟩,true),(⟨1,[(1,![0,0,0,1,1,-1])]⟩,true),(⟨1,[(1,![0,0,0,1,1,-1])]⟩,true),(⟨1,[(1,![0,1,1,0,0,-1])]⟩,true),(⟨1,[(1,![0,1,1,0,0,-1]), (1,![0,0,0,1,1,-1])]⟩,true),(⟨1,[(1,![0,1,1,-1,0,0])]⟩,true)]

def column63 (i : Fin 14) := ray NewRays.rec63 orient63 i (Slack.word 39)

theorem binding63 :
    Transport.mask key63.σ key63.d (Interpolation.retained 0 606969) =
      unpack 13958963303 := by decide +kernel

theorem positions63 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient63 (Slack.word t) ∈ Interpolation.retained 0 606969 ↔
      t ∈ rows63 := by decide +kernel

theorem pattern63 : Paired.Pattern rows63 := by
  constructor <;> decide +kernel

theorem price63 : ∀ j, column63 j = 0 ∨ column63 j = 1 := by decide +kernel

theorem longFits63 : ∀ j, Paired.Fits (attach 3 0 (long 5) (column63 j) (original63 j))
    (ray NewRays.rec63 orient63 j) := by decide +kernel

theorem shortFits63 : ∀ j, Paired.Fits (attach 1 0 (short 5) (column63 j) (reduced63 j))
    (fun s => ray NewRays.rec63 orient63 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound63 : Nine.Canonical (· < R 7) 13958963303 :=
  capped_compare NewRays.rec63 key63 orient63 rows63 original63 reduced63
    binding63 positions63 pattern63 price63 longFits63 shortFits63

def key1536 : Place :=
  ⟨⟨![5,2,0,1,6,4,3], ![2,3,1,6,5,0,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

def orient1536 : Place :=
  ⟨⟨![6,0,2,5,1,3,4], ![1,4,2,5,6,3,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,-1,1,1,1]⟩

def rows1536 : Finset (Fin 64) := {7,15,35,40,43,44,46,47,48,49,51,56}

def original1536 : Fin 15 → Form 7 × Bool :=
  ![(⟨1,[]⟩,true),(⟨1,[(3,![1,1,0,0,1,0,0])]⟩,true),(⟨1,[(3,![0,1,1,0,1,0,0])]⟩,true),(⟨1,[(3,![1,1,-1,0,0,0,0])]⟩,true),(⟨1,[(3,![1,0,-1,0,-1,0,0])]⟩,true),(⟨1,[(3,![1,1,0,0,0,1,0])]⟩,true),(⟨1,[(3,![0,0,1,1,0,1,0])]⟩,true),(⟨1,[(3,![0,0,0,0,1,-1,1])]⟩,true),(⟨1,[(3,![0,0,1,0,0,1,-1])]⟩,true),(⟨1,[(3,![1,1,0,0,0,0,1])]⟩,true),(⟨1,[(3,![1,1,0,0,1,-1,1])]⟩,true),(⟨1,[(3,![1,1,-1,0,0,-1,1])]⟩,true),(⟨115169079282019308,[(483903694462266,![34,21,-21,0,0,-21,21]), (5221982314341,![0,278,-91,-238,238,-91,91]), (2892310929,![0,0,10231,7854,3822,3003,8673]), (30358017,![0,0,0,52972,-84903,102102,-52185]), (38396943,![0,0,0,0,8089,-7854,6531]), (73116312126,![0,0,0,0,0,459,-14]), (860273234599584,![0,0,0,0,0,0,1])]⟩,false),(⟨1,[(3,![0,0,1,1,0,0,1])]⟩,true),(⟨1,[(3,![0,0,0,1,0,-1,1])]⟩,true)]

def reduced1536 : Fin 15 → Form 6 × Bool :=
  ![(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![1,0,0,0,1,-1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![1,0,0,0,1,-1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![0,1,0,-1,0,1])]⟩,true),(⟨1,[(1,![0,0,1,-1,1,0])]⟩,true),(⟨1,[(1,![0,0,1,-1,0,1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![0,0,1,-1,1,0])]⟩,true),(⟨1,[(1,![0,0,1,-1,0,1])]⟩,true),(⟨1,[(1,![0,1,0,-1,0,1]), (1,![0,0,1,-1,1,0])]⟩,true),(⟨1,[(1,![0,1,-1,0,0,1])]⟩,true),(⟨1,[(1,![0,1,-1,1,0,0])]⟩,true)]

def column1536 (i : Fin 15) := ray NewRays.rec1536 orient1536 i (Slack.word 39)

theorem binding1536 :
    Transport.mask key1536.σ key1536.d (Interpolation.retained 0 191075) =
      unpack 571754637511751 := by decide +kernel

theorem positions1536 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient1536 (Slack.word t) ∈ Interpolation.retained 0 191075 ↔
      t ∈ rows1536 := by decide +kernel

theorem pattern1536 : Paired.Pattern rows1536 := by
  constructor <;> decide +kernel

theorem price1536 : ∀ j, column1536 j = 0 ∨ column1536 j = 1 := by decide +kernel

theorem longFits1536 : ∀ j, Paired.Fits (attach 3 0 (long 5) (column1536 j) (original1536 j))
    (ray NewRays.rec1536 orient1536 j) := by decide +kernel

theorem shortFits1536 : ∀ j, Paired.Fits (attach 1 0 (short 5) (column1536 j) (reduced1536 j))
    (fun s => ray NewRays.rec1536 orient1536 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound1536 : Nine.Canonical (· < R 7) 571754637511751 :=
  capped_compare NewRays.rec1536 key1536 orient1536 rows1536 original1536 reduced1536
    binding1536 positions1536 pattern1536 price1536 longFits1536 shortFits1536

end QubitSettings.Seven.Census.Deletion.Ten.Capped
