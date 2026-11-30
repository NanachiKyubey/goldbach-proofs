import GBLinnikPolygonCaseIndex
import GBLinnikPolygonCasesMap
import GBLinnikPureDir12WideCompactData00
import GBLinnikPureDir12WideCompactData01
import GBLinnikPureDir12WideCompactData02
import GBLinnikPureDir12WideCompactData03
import GBLinnikPureDir12WideCompactData04
import GBLinnikPureDir12WideCompactData05
import GBLinnikPureDir12WideCompactData06
import GBLinnikPureDir12WideCompactData07
open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
namespace GBLinnikPureDir7.Wide12
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def d12 : Fin 28 := ⟨12,by decide⟩

def wideIndex (i : Fin 64) : Fin 104 := ⟨40+i.val,by omega⟩
def wideL (i : Fin 64) : ℕ := (manuscriptTable[(wideIndex i).val]!).cell.L
def wideLayers (i : Fin 64) : Array Layer := (certifiedAt (wideIndex i)).layers
def wideEps (i : Fin 64) : Array ℚ := (certifiedAt (wideIndex i)).eps

theorem wideGeometry : ∀ i : Fin 64, 86 ≤ wideL i ∧ wideL i ≤ 139 := by decide +kernel

def wideK (i : Fin 64) : Fin 54 := ⟨wideL i-86,by have h := wideGeometry i; omega⟩
instance : Inhabited ExactScalars := ⟨⟨0,0,0,0⟩⟩

def wideScalars : Array ExactScalars := #[
  ⟨255483/625,2437449990,146476921825206552407108057181,45⟩,
  ⟨4091239/10000,2444145017,119656658114495920401782996203,45⟩,
  ⟨4133753/10000,2526688212,101501398465035366485234086218,45⟩,
  ⟨4137213/10000,2533527405,82937523488948167822355862321,45⟩,
  ⟨4179807/10000,2619252903,70349919429197963521363484526,45⟩,
  ⟨1045803/2500,2626229801,57497883028204620170092281762,45⟩,
  ⟨4225797/10000,2715072925,48768814455807820161935733972,45⟩,
  ⟨2114621/5000,2722390132,39869204248500864657417131395,45⟩,
  ⟨4271723/10000,2814257611,33814740642195163570947662361,45⟩,
  ⟨534401/1250,2821930307,27650724339732273965256444897,45⟩,
  ⟨4317683/10000,2917143111,23450579538316074464396438308,45⟩,
  ⟨4321207/10000,2925185436,19180377059743211794133112375,45⟩,
  ⟨4363681/10000,3023879737,16266087617499959700532600608,45⟩,
  ⟨2183573/5000,3032076564,13307235933843615227492031477,45⟩,
  ⟨4409719/10000,3134619752,11284780052829519405835066027,45⟩,
  ⟨2206561/5000,3142964521,9234155297706592530659255027,45⟩,
  ⟨44557/100,3249270572,7830365511639136605050777785,45⟩,
  ⟨4459141/10000,3258017277,6408901923103405144410620647,45⟩,
  ⟨562703/1250,3367964840,5434360229893268539756451256,45⟩,
  ⟨2252551/5000,3377128676,4448829572002229718615666647,45⟩,
  ⟨4548421/10000,3493376731,3597765948650111228740906893,45⟩,
  ⟨91889/200,3621285124,2493870666326665080011125218,45⟩,
  ⟨185617/400,3753718460,1729020421044038552874229122,45⟩,
  ⟨1171587/2500,3890836923,1198974183591478957250007905,45⟩,
  ⟨2366163/5000,4033137441,831575031163519013790373982,45⟩,
  ⟨2389181/5000,4180831789,576863926051539449354807133,45⟩,
  ⟨96487/200,4333772216,400243355362716333381340475,45⟩,
  ⟨4867789/10000,4483370302,277748811046360356754643067,45⟩,
  ⟨4913733/10000,4647218242,192777425456250317818541930,45⟩,
  ⟨309984/625,4817306271,133824193232920771873576061,45⟩,
  ⟨5005711/10000,4993447863,92915083507205488779829574,45⟩,
  ⟨2525817/5000,5175852032,64522266575273192614150474,45⟩,
  ⟨5097629/10000,5365220973,44812949208852376613925238,45⟩,
  ⟨5143583/10000,5561340218,31129109822452122105032192,45⟩,
  ⟨2594747/5000,5764434716,21627081659445779587801539,45⟩,
  ⟨1308871/2500,5975314796,15027820291948025445195362,45⟩,
  ⟨1056287/2000,6193720775,10443829245515203111427275,45⟩,
  ⟨1065469/2000,6419904153,7259188950744097564296053,45⟩,
  ⟨268667/500,6654789240,5046379514650339943297152,45⟩,
  ⟨338706/625,6898057891,3508602064548511217329378,45⟩,
  ⟨341576/625,7150018234,2439774423216935437509187,45⟩,
  ⟨2755549/5000,7410961733,1696780126861805575984591,45⟩,
  ⟨555707/1000,7681968615,1180214118522268176896196,45⟩,
  ⟨5603007/10000,7962668048,821021282947677630379620,45⟩,
  ⟨5648909/10000,8253398568,571222693034726337405707,45⟩,
  ⟨5694907/10000,8555385782,397477907031374822902679,45⟩,
  ⟨287037/500,8867279416,276615263442189609229800,45⟩,
  ⟨578667/1000,9191239888,192528049805515925575023,45⟩,
  ⟨729071/1250,9526797878,134018807534076909931269,45⟩,
  ⟨5878567/10000,9875385772,93301905844702818027471,45⟩,
  ⟨14811/25,10235401094,64963211972888701091804,45⟩,
  ⟨5970337/10000,10609403049,45237216329968677874505,45⟩,
  ⟨6016243/10000,10996804719,31504666213289347433258,45⟩,
  ⟨6062259/10000,11399331923,21943391674255371543909,45⟩,
  ⟨763513/1250,11815014721,15285573676669016973982,45⟩,
  ⟨6154061/10000,12246927177,10648982547229348650579,45⟩,
  ⟨619999/1000,12694351034,7419628461280407925077,45⟩,
  ⟨6245889/10000,13157812487,5170150362571095663447,45⟩,
  ⟨3144581/5000,13610243652,3603051567613646721115,45⟩,
  ⟨1267021/2000,14107628614,2511212140173935574925,45⟩,
  ⟨6381021/10000,14622882005,1750416073903601043213,45⟩,
  ⟨6426911/10000,15156646140,1220235088640678170062,45⟩,
  ⟨3236387/5000,15709562344,850725449892581358139,45⟩,
  ⟨3259381/5000,16284239176,593168974106612077840,45⟩
]

theorem archiveCheck : ∀ i : Fin 64,
    cellCheck (wideK i) (wideLayers i).size (wideLayers i) (wideEps i) wideScalars[i.val]! :=
  fun i => match i with
  | ⟨0,_⟩ => check86_0
  | ⟨1,_⟩ => check86_1
  | ⟨2,_⟩ => check87_0
  | ⟨3,_⟩ => check87_1
  | ⟨4,_⟩ => check88_0
  | ⟨5,_⟩ => check88_1
  | ⟨6,_⟩ => check89_0
  | ⟨7,_⟩ => check89_1
  | ⟨8,_⟩ => check90_0
  | ⟨9,_⟩ => check90_1
  | ⟨10,_⟩ => check91_0
  | ⟨11,_⟩ => check91_1
  | ⟨12,_⟩ => check92_0
  | ⟨13,_⟩ => check92_1
  | ⟨14,_⟩ => check93_0
  | ⟨15,_⟩ => check93_1
  | ⟨16,_⟩ => check94_0
  | ⟨17,_⟩ => check94_1
  | ⟨18,_⟩ => check95_0
  | ⟨19,_⟩ => check95_1
  | ⟨20,_⟩ => check96_0
  | ⟨21,_⟩ => check97_0
  | ⟨22,_⟩ => check98_0
  | ⟨23,_⟩ => check99_0
  | ⟨24,_⟩ => check100_0
  | ⟨25,_⟩ => check101_0
  | ⟨26,_⟩ => check102_0
  | ⟨27,_⟩ => check103_0
  | ⟨28,_⟩ => check104_0
  | ⟨29,_⟩ => check105_0
  | ⟨30,_⟩ => check106_0
  | ⟨31,_⟩ => check107_0
  | ⟨32,_⟩ => check108_0
  | ⟨33,_⟩ => check109_0
  | ⟨34,_⟩ => check110_0
  | ⟨35,_⟩ => check111_0
  | ⟨36,_⟩ => check112_0
  | ⟨37,_⟩ => check113_0
  | ⟨38,_⟩ => check114_0
  | ⟨39,_⟩ => check115_0
  | ⟨40,_⟩ => check116_0
  | ⟨41,_⟩ => check117_0
  | ⟨42,_⟩ => check118_0
  | ⟨43,_⟩ => check119_0
  | ⟨44,_⟩ => check120_0
  | ⟨45,_⟩ => check121_0
  | ⟨46,_⟩ => check122_0
  | ⟨47,_⟩ => check123_0
  | ⟨48,_⟩ => check124_0
  | ⟨49,_⟩ => check125_0
  | ⟨50,_⟩ => check126_0
  | ⟨51,_⟩ => check127_0
  | ⟨52,_⟩ => check128_0
  | ⟨53,_⟩ => check129_0
  | ⟨54,_⟩ => check130_0
  | ⟨55,_⟩ => check131_0
  | ⟨56,_⟩ => check132_0
  | ⟨57,_⟩ => check133_0
  | ⟨58,_⟩ => check134_0
  | ⟨59,_⟩ => check135_0
  | ⟨60,_⟩ => check136_0
  | ⟨61,_⟩ => check137_0
  | ⟨62,_⟩ => check138_0
  | ⟨63,_⟩ => check139_0
  | ⟨k+64,h⟩ => False.elim (by omega)

theorem wide_archive_class : ∀ a : Fin 104,
    86 ≤ (manuscriptTable[a.val]!).cell.L ↔ 40 ≤ a.val := by decide +kernel

theorem actual12_classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : 86 ≤ slab N)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) (A : ℝ) (M : Set ℝ)
    (hM : MeasurableSet M) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N
        (certifiedAt (archiveIndex c hc.1)).layers[j]! d12)).toReal ≤
      ((certifiedAt (archiveIndex c hc.1)).eps[j]!:ℝ)*probabilityWeight d12 := by
  let a := archiveIndex c hc.1
  have hL : (manuscriptTable[a.val]!).cell.L = slab N :=
    (congrArg Cell.L (archiveIndex_spec c hc.1).1).trans hc.2.1
  have ha : 40 ≤ a.val := (wide_archive_class a).mp (by rw [hL]; exact hK)
  let i : Fin 64 := ⟨a.val-40,by have hh := a.isLt; omega⟩
  have hi : wideIndex i = a := by ext; change 40+(a.val-40)=a.val; omega
  have hN : slab N = wideL i := by unfold wideL; rw [hi]; exact hL.symm
  have hj' : j < (wideLayers i).size := by unfold wideLayers; rw [hi]; exact hj
  have hk : 86+(wideK i).val = wideL i := by
    have h := wideGeometry i
    change 86+(wideL i-86)=wideL i
    omega
  have hh := actual_of_cell (archiveCheck i) N (hN.trans hk.symm) ⟨j,hj'⟩ A M hM
  dsimp only [Fin.val_mk] at hh
  unfold wideLayers wideEps at hh
  rw [hi] at hh
  exact hh

end GBLinnikPureDir7.Wide12
#print axioms GBLinnikPureDir7.Wide12.actual12_classifier

