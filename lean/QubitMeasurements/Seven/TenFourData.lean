import QubitMeasurements.Seven.TenFourBridge
import QubitMeasurements.Seven.TenFourRays

/-! Four-column mixtures. In every chart the signed operation is
supported on the first four slots with coefficients +1,+1,+1,-1.
The all-plus contact and the second indicated contact have signed
sum two. It is zero at every other contact. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Four

open Thirteen.SixContacts

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/- Twelve-contact ID 116. -/
def canonical116 : Place :=
  ⟨⟨![2,0,1,5,6,4,3], ![1,2,0,6,5,3,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,-1]⟩

def anchor116 : Place :=
  ⟨⟨![4,2,0,1,5,3,6], ![2,3,1,5,0,4,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,-1,1,-1,-1,-1,1]⟩

def localSet116 : Finset (Fin 64) := {0,1,16,20,33,35,56,57,59,60,62,63}

def original116 : Fin 15 → Form 7 :=
  ![⟨1,[(1,![0,0,1,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,-1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,-1,1])]⟩,
    ⟨707730240,[(8425360,![12,7,7,-7,0,-7,0]), (88688,![0,95,-49,-35,84,-35,0]), (1928,![0,0,552,-420,343,-420,665]), (13737,![0,0,0,160,-77,-70,-77]), (4807,![0,0,0,0,241,-210,161]), (15200,![0,0,0,0,0,69,-77]), (64472320,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,0,-1,0,0])]⟩,
    ⟨8809920,[(104880,![12,7,7,-7,-7,0,0]), (1104,![0,95,-49,-35,-35,0,-84]), (24,![0,0,552,-420,-420,665,-343]), (171,![0,0,0,160,-70,-77,77]), (437,![0,0,0,0,90,-77,77]), (1672,![0,0,0,0,0,23,7]), (802560,![0,0,0,0,0,0,1])]⟩]

theorem binding116 :
    Transport.mask canonical116.σ canonical116.d (Interpolation.retained 1 606713) =
      unpack 21760091019 := by decide +kernel

theorem position116 :
    Transport.mask anchor116.σ anchor116.d localSet116 =
      Interpolation.retained 1 606713 := by decide +kernel

theorem marks116 : FourMarks localSet116 1 := by decide +kernel

theorem longFits116 :
    ∀ i, Fits (original116 i) (ray FourRays.rec116 anchor116 i) := by decide +kernel

theorem bound116 (core : Core) : Nine.Canonical (· < R 7) 21760091019 :=
  four_compare core FourRays.rec116 canonical116 anchor116 localSet116 1 original116
    binding116 position116 marks116 longFits116

/- Twelve-contact ID 189. -/
def canonical189 : Place :=
  ⟨⟨![5,2,4,1,0,6,3], ![4,3,1,6,2,0,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,1,1,1]⟩

def anchor189 : Place :=
  ⟨⟨![6,2,1,3,5,4,0], ![6,2,1,3,5,4,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,-1,1,1,1,1]⟩

def localSet189 : Finset (Fin 64) := {0,16,17,19,20,22,23,31,32,36,62,63}

def original189 : Fin 14 → Form 7 :=
  ![⟨1,[(1,![1,0,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,-1,1])]⟩,
    ⟨37248960,[(443440,![12,0,7,-7,0,7,-7]), (443440,![0,12,7,-7,-7,7,0]), (9640,![0,0,46,14,-35,-14,-35]), (723,![0,0,0,160,-147,70,-147]), (253,![0,0,0,0,241,-210,161]), (800,![0,0,0,0,0,69,-77]), (3393280,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨37248960,[(443440,![12,0,7,-7,7,-7,0]), (443440,![0,12,7,-7,0,-7,7]), (9640,![0,0,46,14,-49,14,-49]), (723,![0,0,0,160,-77,-70,-77]), (253,![0,0,0,0,241,-210,161]), (800,![0,0,0,0,0,69,-77]), (3393280,![0,0,0,0,0,0,1])]⟩]

theorem binding189 :
    Transport.mask canonical189.σ canonical189.d (Interpolation.retained 1 2967313) =
      unpack 31943824209 := by decide +kernel

theorem position189 :
    Transport.mask anchor189.σ anchor189.d localSet189 =
      Interpolation.retained 1 2967313 := by decide +kernel

theorem marks189 : FourMarks localSet189 31 := by decide +kernel

theorem longFits189 :
    ∀ i, Fits (original189 i) (ray FourRays.rec189 anchor189 i) := by decide +kernel

theorem bound189 (core : Core) : Nine.Canonical (· < R 7) 31943824209 :=
  four_compare core FourRays.rec189 canonical189 anchor189 localSet189 31 original189
    binding189 position189 marks189 longFits189

/- Twelve-contact ID 368. -/
def canonical368 : Place :=
  ⟨⟨![5,2,0,4,6,1,3], ![2,5,1,6,3,0,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,1]⟩

def anchor368 : Place :=
  ⟨⟨![6,3,2,1,5,4,0], ![6,3,2,1,5,4,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,-1,1,1,1]⟩

def localSet368 : Finset (Fin 64) := {0,16,17,25,32,33,35,36,38,39,57,59}

def original368 : Fin 15 → Form 7 :=
  ![⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,-1,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,-1,1])]⟩,
    ⟨707730240,[(8425360,![12,7,0,-7,0,-7,7]), (88688,![0,95,84,-35,0,-35,-49]), (1928,![0,0,552,-420,665,-420,343]), (13737,![0,0,0,160,-77,-70,-77]), (4807,![0,0,0,0,241,-210,161]), (15200,![0,0,0,0,0,69,-77]), (64472320,![0,0,0,0,0,0,1])]⟩,
    ⟨114528960,[(1363440,![12,7,7,-7,-7,0,0]), (14352,![0,95,35,49,-35,0,-84]), (6624,![0,0,130,-84,-35,133,-84]), (1311,![0,0,0,192,210,-161,49]), (5681,![0,0,0,0,90,-77,77]), (21736,![0,0,0,0,0,23,7]), (10433280,![0,0,0,0,0,0,1])]⟩]

theorem binding368 :
    Transport.mask canonical368.σ canonical368.d (Interpolation.retained 1 858001) =
      unpack 197652394247 := by decide +kernel

theorem position368 :
    Transport.mask anchor368.σ anchor368.d localSet368 =
      Interpolation.retained 1 858001 := by decide +kernel

theorem marks368 : FourMarks localSet368 25 := by decide +kernel

theorem longFits368 :
    ∀ i, Fits (original368 i) (ray FourRays.rec368 anchor368 i) := by decide +kernel

theorem bound368 (core : Core) : Nine.Canonical (· < R 7) 197652394247 :=
  four_compare core FourRays.rec368 canonical368 anchor368 localSet368 25 original368
    binding368 position368 marks368 longFits368

/- Twelve-contact ID 701. -/
def canonical701 : Place :=
  ⟨⟨![4,2,0,5,3,6,1], ![2,6,1,4,0,3,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,1,1]⟩

def anchor701 : Place :=
  ⟨⟨![5,3,1,0,6,2,4], ![3,2,5,1,6,0,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,-1,1,-1,1,1]⟩

def localSet701 : Finset (Fin 64) := {0,16,17,25,33,34,35,38,39,57,61,63}

def original701 : Fin 13 → Form 7 :=
  ![⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,0,1])]⟩]

theorem binding701 :
    Transport.mask canonical701.σ canonical701.d (Interpolation.retained 1 615027) =
      unpack 2225602564631 := by decide +kernel

theorem position701 :
    Transport.mask anchor701.σ anchor701.d localSet701 =
      Interpolation.retained 1 615027 := by decide +kernel

theorem marks701 : FourMarks localSet701 25 := by decide +kernel

theorem longFits701 :
    ∀ i, Fits (original701 i) (ray FourRays.rec701 anchor701 i) := by decide +kernel

theorem bound701 (core : Core) : Nine.Canonical (· < R 7) 2225602564631 :=
  four_compare core FourRays.rec701 canonical701 anchor701 localSet701 25 original701
    binding701 position701 marks701 longFits701

/- Twelve-contact ID 814. -/
def canonical814 : Place :=
  ⟨⟨![3,4,1,5,6,2,0], ![6,2,5,0,1,3,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,-1,-1,-1]⟩

def anchor814 : Place :=
  ⟨⟨![6,2,1,3,5,4,0], ![6,2,1,3,5,4,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,-1,1,1,1,1]⟩

def localSet814 : Finset (Fin 64) := {0,16,17,19,20,22,23,31,36,38,62,63}

def original814 : Fin 12 → Form 7 :=
  ![⟨1,[(1,![1,0,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,-1,0,0,1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,-1,1])]⟩,
    ⟨37248960,[(443440,![12,0,7,-7,0,7,-7]), (443440,![0,12,7,-7,-7,7,0]), (9640,![0,0,46,14,-35,-14,-35]), (723,![0,0,0,160,-147,70,-147]), (253,![0,0,0,0,241,-210,161]), (800,![0,0,0,0,0,69,-77]), (3393280,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨37248960,[(443440,![12,0,7,-7,7,-7,0]), (443440,![0,12,7,-7,0,-7,7]), (9640,![0,0,46,14,-49,14,-49]), (723,![0,0,0,160,-77,-70,-77]), (253,![0,0,0,0,241,-210,161]), (800,![0,0,0,0,0,69,-77]), (3393280,![0,0,0,0,0,0,1])]⟩]

theorem binding814 :
    Transport.mask canonical814.σ canonical814.d (Interpolation.retained 1 2955025) =
      unpack 4621437371651 := by decide +kernel

theorem position814 :
    Transport.mask anchor814.σ anchor814.d localSet814 =
      Interpolation.retained 1 2955025 := by decide +kernel

theorem marks814 : FourMarks localSet814 31 := by decide +kernel

theorem longFits814 :
    ∀ i, Fits (original814 i) (ray FourRays.rec814 anchor814 i) := by decide +kernel

theorem bound814 (core : Core) : Nine.Canonical (· < R 7) 4621437371651 :=
  four_compare core FourRays.rec814 canonical814 anchor814 localSet814 31 original814
    binding814 position814 marks814 longFits814

/- Twelve-contact ID 820. -/
def canonical820 : Place :=
  ⟨⟨![4,6,0,1,5,2,3], ![2,3,5,6,0,4,1],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,1]⟩

def anchor820 : Place :=
  ⟨⟨![6,1,2,3,0,5,4], ![4,1,2,3,6,5,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,-1,1,1,1,1,1]⟩

def localSet820 : Finset (Fin 64) := {0,18,19,27,32,34,35,36,37,39,59,63}

def original820 : Fin 16 → Form 7 :=
  ![⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,-1,1])]⟩,
    ⟨9200493120,[(109529680,![12,7,7,-7,-7,-7,7]), (1152944,![0,95,35,49,-35,-35,-49]), (532128,![0,0,130,-84,98,-35,-49]), (105317,![0,0,0,192,49,210,-161]), (62491,![0,0,0,0,241,210,-161]), (197600,![0,0,0,0,0,69,-77]), (838140160,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨47417926080,[(564499120,![12,7,0,-7,-7,0,7]), (5942096,![0,95,84,-35,-35,-84,35]), (129176,![0,0,552,-420,245,-77,420]), (920379,![0,0,0,160,-147,-147,70]), (322069,![0,0,0,0,241,161,-210]), (2307360,![0,0,0,0,0,67,-35]), (2022086400,![0,0,0,0,0,0,1])]⟩,
    ⟨8809920,[(104880,![12,7,0,-7,-7,0,7]), (1104,![0,95,84,-35,-35,0,-49]), (24,![0,0,552,-420,-420,-665,343]), (171,![0,0,0,160,-70,77,-77]), (437,![0,0,0,0,90,77,-77]), (1672,![0,0,0,0,0,23,7]), (802560,![0,0,0,0,0,0,1])]⟩]

theorem binding820 :
    Transport.mask canonical820.σ canonical820.d (Interpolation.retained 1 859921) =
      unpack 5497563652917 := by decide +kernel

theorem position820 :
    Transport.mask anchor820.σ anchor820.d localSet820 =
      Interpolation.retained 1 859921 := by decide +kernel

theorem marks820 : FourMarks localSet820 27 := by decide +kernel

theorem longFits820 :
    ∀ i, Fits (original820 i) (ray FourRays.rec820 anchor820 i) := by decide +kernel

theorem bound820 (core : Core) : Nine.Canonical (· < R 7) 5497563652917 :=
  four_compare core FourRays.rec820 canonical820 anchor820 localSet820 27 original820
    binding820 position820 marks820 longFits820

/- Twelve-contact ID 1059. -/
def canonical1059 : Place :=
  ⟨⟨![1,0,2,5,4,6,3], ![1,0,2,6,4,3,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,1,1,-1]⟩

def anchor1059 : Place :=
  ⟨⟨![6,2,3,4,1,0,5], ![5,4,1,2,3,6,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,-1,1,1,-1,1,1]⟩

def localSet1059 : Finset (Fin 64) := {0,16,17,25,32,33,37,38,39,57,61,63}

def original1059 : Fin 17 → Form 7 :=
  ![⟨1,[(1,![0,0,0,0,1,-1,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,-1,1,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,0,0])]⟩,
    ⟨9200493120,[(109529680,![12,7,7,-7,0,-7,0]), (1152944,![0,95,35,49,0,-35,-84]), (532128,![0,0,130,-84,133,-35,-84]), (105317,![0,0,0,192,-161,210,49]), (62491,![0,0,0,0,241,-210,-161]), (197600,![0,0,0,0,0,69,77]), (838140160,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨8809920,[(104880,![12,7,0,-7,-7,0,7]), (1104,![0,95,84,-35,-35,0,-49]), (24,![0,0,552,-420,-420,665,343]), (171,![0,0,0,160,-70,-77,-77]), (437,![0,0,0,0,90,-77,-77]), (1672,![0,0,0,0,0,23,-7]), (802560,![0,0,0,0,0,0,1])]⟩]

theorem binding1059 :
    Transport.mask canonical1059.σ canonical1059.d (Interpolation.retained 0 582251) =
      unpack 71468264440205 := by decide +kernel

theorem position1059 :
    Transport.mask anchor1059.σ anchor1059.d localSet1059 =
      Interpolation.retained 0 582251 := by decide +kernel

theorem marks1059 : FourMarks localSet1059 25 := by decide +kernel

theorem longFits1059 :
    ∀ i, Fits (original1059 i) (ray FourRays.rec1059 anchor1059 i) := by decide +kernel

theorem bound1059 (core : Core) : Nine.Canonical (· < R 7) 71468264440205 :=
  four_compare core FourRays.rec1059 canonical1059 anchor1059 localSet1059 25 original1059
    binding1059 position1059 marks1059 longFits1059

/- Twelve-contact ID 1099. -/
def canonical1099 : Place :=
  ⟨⟨![5,1,0,2,3,4,6], ![2,1,3,4,5,0,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,1,1]⟩

def anchor1099 : Place :=
  ⟨⟨![6,4,0,1,5,3,2], ![2,3,6,5,1,4,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,-1,1,-1,-1]⟩

def localSet1099 : Finset (Fin 64) := {0,16,18,19,27,32,36,56,59,60,61,63}

def original1099 : Fin 16 → Form 7 :=
  ![⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,1,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,-1,1])]⟩,
    ⟨9200493120,[(109529680,![12,7,7,0,-7,-7,0]), (1152944,![0,95,35,-84,-35,-35,84]), (532128,![0,0,130,-84,98,-35,-49]), (105317,![0,0,0,192,49,210,-161]), (62491,![0,0,0,0,241,210,-161]), (197600,![0,0,0,0,0,69,-77]), (838140160,![0,0,0,0,0,0,1])]⟩,
    ⟨47417926080,[(564499120,![12,7,7,-7,-7,-7,7]), (5942096,![0,95,-49,-35,-35,49,35]), (129176,![0,0,552,-420,245,-77,420]), (920379,![0,0,0,160,-147,-147,70]), (322069,![0,0,0,0,241,161,-210]), (2307360,![0,0,0,0,0,67,-35]), (2022086400,![0,0,0,0,0,0,1])]⟩]

theorem binding1099 :
    Transport.mask canonical1099.σ canonical1099.d (Interpolation.retained 0 552519) =
      unpack 109951163183399 := by decide +kernel

theorem position1099 :
    Transport.mask anchor1099.σ anchor1099.d localSet1099 =
      Interpolation.retained 0 552519 := by decide +kernel

theorem marks1099 : FourMarks localSet1099 27 := by decide +kernel

theorem longFits1099 :
    ∀ i, Fits (original1099 i) (ray FourRays.rec1099 anchor1099 i) := by decide +kernel

theorem bound1099 (core : Core) : Nine.Canonical (· < R 7) 109951163183399 :=
  four_compare core FourRays.rec1099 canonical1099 anchor1099 localSet1099 27 original1099
    binding1099 position1099 marks1099 longFits1099

/- Twelve-contact ID 1230. -/
def canonical1230 : Place :=
  ⟨⟨![6,2,0,1,5,3,4], ![2,3,1,5,6,4,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,-1,-1,-1]⟩

def anchor1230 : Place :=
  ⟨⟨![6,2,1,3,5,4,0], ![6,2,1,3,5,4,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,-1,1,-1,1,1]⟩

def localSet1230 : Finset (Fin 64) := {0,16,18,19,20,21,23,27,32,34,58,59}

def original1230 : Fin 15 → Form 7 :=
  ![⟨1,[(1,![1,0,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,-1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,1,-1])]⟩,
    ⟨114528960,[(1363440,![12,7,7,-7,-7,0,0]), (14352,![0,95,35,-35,-35,-84,84]), (6624,![0,0,130,98,-35,-84,-49]), (1311,![0,0,0,192,210,49,-161]), (5681,![0,0,0,0,90,77,-77]), (21736,![0,0,0,0,0,23,7]), (10433280,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,-1,1])]⟩,
    ⟨37248960,[(443440,![12,0,7,-7,-7,-7,0]), (443440,![0,12,7,-7,0,-7,7]), (9640,![0,0,46,14,49,14,-49]), (723,![0,0,0,160,77,-70,-77]), (253,![0,0,0,0,241,210,-161]), (800,![0,0,0,0,0,69,-77]), (3393280,![0,0,0,0,0,0,1])]⟩,
    ⟨2495680320,[(29710480,![12,0,7,-7,-7,0,7]), (29710480,![0,12,7,-7,0,-7,7]), (645880,![0,0,46,14,-35,-35,-14]), (48441,![0,0,0,160,-147,-147,70]), (16951,![0,0,0,0,241,161,-210]), (121440,![0,0,0,0,0,67,-35]), (106425600,![0,0,0,0,0,0,1])]⟩]

theorem binding1230 :
    Transport.mask canonical1230.σ canonical1230.d (Interpolation.retained 1 2954897) =
      unpack 175933671869959 := by decide +kernel

theorem position1230 :
    Transport.mask anchor1230.σ anchor1230.d localSet1230 =
      Interpolation.retained 1 2954897 := by decide +kernel

theorem marks1230 : FourMarks localSet1230 27 := by decide +kernel

theorem longFits1230 :
    ∀ i, Fits (original1230 i) (ray FourRays.rec1230 anchor1230 i) := by decide +kernel

theorem bound1230 (core : Core) : Nine.Canonical (· < R 7) 175933671869959 :=
  four_compare core FourRays.rec1230 canonical1230 anchor1230 localSet1230 27 original1230
    binding1230 position1230 marks1230 longFits1230

/- Twelve-contact ID 1748. -/
def canonical1748 : Place :=
  ⟨⟨![5,3,0,1,4,2,6], ![2,3,5,1,4,0,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,-1,-1]⟩

def anchor1748 : Place :=
  ⟨⟨![6,4,0,1,5,3,2], ![2,3,6,5,1,4,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,-1,1,-1,-1]⟩

def localSet1748 : Finset (Fin 64) := {0,16,18,19,27,32,36,56,57,59,60,61}

def original1748 : Fin 13 → Form 7 :=
  ![⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,1,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,-1,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,0,0])]⟩]

theorem binding1748 :
    Transport.mask canonical1748.σ canonical1748.d (Interpolation.retained 0 609863) =
      unpack 2533281235636273 := by decide +kernel

theorem position1748 :
    Transport.mask anchor1748.σ anchor1748.d localSet1748 =
      Interpolation.retained 0 609863 := by decide +kernel

theorem marks1748 : FourMarks localSet1748 27 := by decide +kernel

theorem longFits1748 :
    ∀ i, Fits (original1748 i) (ray FourRays.rec1748 anchor1748 i) := by decide +kernel

theorem bound1748 (core : Core) : Nine.Canonical (· < R 7) 2533281235636273 :=
  four_compare core FourRays.rec1748 canonical1748 anchor1748 localSet1748 27 original1748
    binding1748 position1748 marks1748 longFits1748

/- Twelve-contact ID 1837. -/
def canonical1837 : Place :=
  ⟨⟨![5,3,0,2,6,1,4], ![2,5,3,1,6,0,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,1,1]⟩

def anchor1837 : Place :=
  ⟨⟨![4,0,1,6,5,3,2], ![1,2,6,5,0,4,3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,-1,-1,1,1]⟩

def localSet1837 : Finset (Fin 64) := {0,16,17,19,21,23,31,32,36,60,61,63}

def original1837 : Fin 13 → Form 7 :=
  ![⟨1,[(1,![0,1,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩]

theorem binding1837 :
    Transport.mask canonical1837.σ canonical1837.d (Interpolation.retained 0 2641603) =
      unpack 4538861310183455 := by decide +kernel

theorem position1837 :
    Transport.mask anchor1837.σ anchor1837.d localSet1837 =
      Interpolation.retained 0 2641603 := by decide +kernel

theorem marks1837 : FourMarks localSet1837 31 := by decide +kernel

theorem longFits1837 :
    ∀ i, Fits (original1837 i) (ray FourRays.rec1837 anchor1837 i) := by decide +kernel

theorem bound1837 (core : Core) : Nine.Canonical (· < R 7) 4538861310183455 :=
  four_compare core FourRays.rec1837 canonical1837 anchor1837 localSet1837 31 original1837
    binding1837 position1837 marks1837 longFits1837

/- Twelve-contact ID 1888. -/
def canonical1888 : Place :=
  ⟨⟨![6,5,3,0,1,2,4], ![3,4,5,2,6,1,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

def anchor1888 : Place :=
  ⟨⟨![4,0,1,6,5,3,2], ![1,2,6,5,0,4,3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,-1,-1,1,1]⟩

def localSet1888 : Finset (Fin 64) := {0,16,17,19,20,21,31,32,36,60,61,63}

def original1888 : Fin 12 → Form 7 :=
  ![⟨1,[(1,![0,1,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩]

theorem binding1888 :
    Transport.mask canonical1888.σ canonical1888.d (Interpolation.retained 0 2707011) =
      unpack 9007214363018247 := by decide +kernel

theorem position1888 :
    Transport.mask anchor1888.σ anchor1888.d localSet1888 =
      Interpolation.retained 0 2707011 := by decide +kernel

theorem marks1888 : FourMarks localSet1888 31 := by decide +kernel

theorem longFits1888 :
    ∀ i, Fits (original1888 i) (ray FourRays.rec1888 anchor1888 i) := by decide +kernel

theorem bound1888 (core : Core) : Nine.Canonical (· < R 7) 9007214363018247 :=
  four_compare core FourRays.rec1888 canonical1888 anchor1888 localSet1888 31 original1888
    binding1888 position1888 marks1888 longFits1888

/- Twelve-contact ID 2082. -/
def canonical2082 : Place :=
  ⟨⟨![2,1,0,3,6,4,5], ![2,1,0,3,5,6,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,-1,-1]⟩

def anchor2082 : Place :=
  ⟨⟨![6,4,0,1,5,3,2], ![2,3,6,5,1,4,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,-1,1,-1,-1]⟩

def localSet2082 : Finset (Fin 64) := {0,16,18,19,27,32,36,56,57,59,61,63}

def original2082 : Fin 15 → Form 7 :=
  ![⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,1,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,-1,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,-1,0,1])]⟩,
    ⟨157477320,[(1874730,![12,7,7,-7,-7,-7,7]), (19734,![0,95,35,-35,-35,49,-49]), (9108,![0,0,130,-35,98,-84,-49]), (5244,![0,0,0,165,84,84,-133]), (5681,![0,0,0,0,72,-49,7]), (29887,![0,0,0,0,0,23,7]), (14345760,![0,0,0,0,0,0,1])]⟩]

theorem binding2082 :
    Transport.mask canonical2082.σ canonical2082.d (Interpolation.retained 0 544455) =
      unpack 36028806686839259 := by decide +kernel

theorem position2082 :
    Transport.mask anchor2082.σ anchor2082.d localSet2082 =
      Interpolation.retained 0 544455 := by decide +kernel

theorem marks2082 : FourMarks localSet2082 27 := by decide +kernel

theorem longFits2082 :
    ∀ i, Fits (original2082 i) (ray FourRays.rec2082 anchor2082 i) := by decide +kernel

theorem bound2082 (core : Core) : Nine.Canonical (· < R 7) 36028806686839259 :=
  four_compare core FourRays.rec2082 canonical2082 anchor2082 localSet2082 27 original2082
    binding2082 position2082 marks2082 longFits2082

/- Twelve-contact ID 3731. -/
def canonical3731 : Place :=
  ⟨⟨![0,1,2,6,5,4,3], ![0,1,2,6,5,4,3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,1,1]⟩

def anchor3731 : Place :=
  ⟨⟨![6,3,2,4,5,1,0], ![6,5,2,1,3,4,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,-1,1,1,-1,1]⟩

def localSet3731 : Finset (Fin 64) := {0,16,19,20,22,23,31,32,36,60,62,63}

def original3731 : Fin 14 → Form 7 :=
  ![⟨1,[(1,![0,0,0,0,1,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0,0])]⟩,
    ⟨37248960,[(443440,![12,0,7,-7,7,-7,0]), (443440,![0,12,7,-7,0,-7,7]), (9640,![0,0,46,14,-49,14,-49]), (723,![0,0,0,160,-77,-70,-77]), (253,![0,0,0,0,241,-210,161]), (800,![0,0,0,0,0,69,-77]), (3393280,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨37248960,[(443440,![12,0,7,-7,0,7,-7]), (443440,![0,12,7,-7,-7,7,0]), (9640,![0,0,46,14,-35,-14,-35]), (723,![0,0,0,160,-147,70,-147]), (253,![0,0,0,0,241,-210,161]), (800,![0,0,0,0,0,69,-77]), (3393280,![0,0,0,0,0,0,1])]⟩]

theorem binding3731 :
    Transport.mask canonical3731.σ canonical3731.d (Interpolation.retained 0 2646635) =
      unpack 6917529029285253959 := by decide +kernel

theorem position3731 :
    Transport.mask anchor3731.σ anchor3731.d localSet3731 =
      Interpolation.retained 0 2646635 := by decide +kernel

theorem marks3731 : FourMarks localSet3731 31 := by decide +kernel

theorem longFits3731 :
    ∀ i, Fits (original3731 i) (ray FourRays.rec3731 anchor3731 i) := by decide +kernel

theorem bound3731 (core : Core) : Nine.Canonical (· < R 7) 6917529029285253959 :=
  four_compare core FourRays.rec3731 canonical3731 anchor3731 localSet3731 31 original3731
    binding3731 position3731 marks3731 longFits3731

def keysFour : List ℕ :=
  [21760091019,
   31943824209,
   197652394247,
   2225602564631,
   4621437371651,
   5497563652917,
   71468264440205,
   109951163183399,
   175933671869959,
   2533281235636273,
   4538861310183455,
   9007214363018247,
   36028806686839259,
   6917529029285253959]

theorem excluded (core : Core) {k : ℕ} (hk : k ∈ keysFour) :
    Nine.Canonical (· < R 7) k := by
  simp only [keysFour,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound116 core
  · exact bound189 core
  · exact bound368 core
  · exact bound701 core
  · exact bound814 core
  · exact bound820 core
  · exact bound1059 core
  · exact bound1099 core
  · exact bound1230 core
  · exact bound1748 core
  · exact bound1837 core
  · exact bound1888 core
  · exact bound2082 core
  · exact bound3731 core

end QubitSettings.Seven.Census.Deletion.Ten.Four
