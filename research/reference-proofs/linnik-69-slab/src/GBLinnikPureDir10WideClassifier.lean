import GBLinnikPolygonCaseIndex
import GBLinnikPolygonCasesMap
import GBLinnikPureDir10WideCompactData00
import GBLinnikPureDir10WideCompactData01
import GBLinnikPureDir10WideCompactData02
import GBLinnikPureDir10WideCompactData03
import GBLinnikPureDir10WideCompactData04
import GBLinnikPureDir10WideCompactData05
import GBLinnikPureDir10WideCompactData06
import GBLinnikPureDir10WideCompactData07
open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
namespace GBLinnikPureDir7.Wide10
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def d10 : Fin 28 := ⟨10,by decide⟩

def wideIndex (i : Fin 64) : Fin 104 := ⟨40+i.val,by omega⟩
def wideL (i : Fin 64) : ℕ := (manuscriptTable[(wideIndex i).val]!).cell.L
def wideLayers (i : Fin 64) : Array Layer := (certifiedAt (wideIndex i)).layers
def wideEps (i : Fin 64) : Array ℚ := (certifiedAt (wideIndex i)).eps

theorem wideGeometry : ∀ i : Fin 64, 86 ≤ wideL i ∧ wideL i ≤ 139 := by decide +kernel

def wideK (i : Fin 64) : Fin 54 := ⟨wideL i-86,by have h := wideGeometry i; omega⟩
instance : Inhabited ExactScalars := ⟨⟨0,0,0,0⟩⟩

def wideScalars : Array ExactScalars := #[
  ⟨380723/1250,1079970425,73238460912603276203554028590,45⟩,
  ⟨190513/625,1082017557,59828329057247960200891498101,45⟩,
  ⟨1540011/5000,1109247762,50750699232517683242617043109,45⟩,
  ⟨3082541/10000,1111432877,41468761744474083911177931160,45⟩,
  ⟨1557171/5000,1139391780,35174959714598981760681742263,45⟩,
  ⟨389603/1250,1141603276,28748941514102310085046140881,45⟩,
  ⟨629723/2000,1170311995,24384407227903910080967866986,45⟩,
  ⟨1575529/5000,1172547778,19934602124250432328708565697,45⟩,
  ⟨795727/2500,1202090088,16907370321097581785473831180,45⟩,
  ⟨3185379/10000,1204412927,13825362169866136982628222448,45⟩,
  ⟨3217223/10000,1234752290,11725289769158037232198219154,45⟩,
  ⟨3219653/10000,1237098617,9590188529871605897066556187,45⟩,
  ⟨3251493/10000,1268257375,8133043808749979850266300304,45⟩,
  ⟨65079/200,1270694173,6653617966921807613746015738,45⟩,
  ⟨3285789/10000,1302698084,5642390026414759702917533013,45⟩,
  ⟨1644101/5000,1305156190,4617077648853296265329627513,45⟩,
  ⟨3320041/10000,1338028066,3915182755819568302525388892,45⟩,
  ⟨3322481/10000,1340581115,3204450961551702572205310323,45⟩,
  ⟨1677161/5000,1374347357,2717180114946634269878225628,45⟩,
  ⟨839197/2500,1376997675,2224414786001114859307833323,45⟩,
  ⟨3389147/10000,1412252575,1798882974325055614370453446,45⟩,
  ⟨213964/625,1450582075,1246935333163332540005562609,45⟩,
  ⟨432217/1250,1489992605,864510210522019276437114561,45⟩,
  ⟨436501/1250,1530426044,599487091795739478625003952,45⟩,
  ⟨1763159/5000,1572003380,415787515581759506895186991,45⟩,
  ⟨3560591/10000,1614663580,288431963025769724677403566,45⟩,
  ⟨449363/1250,1658533299,200121677681358166690670237,45⟩,
  ⟨907087/2500,1702438750,138874405523180178377321533,45⟩,
  ⟨1831313/5000,1748645467,96388712728125158909270965,45⟩,
  ⟨3696949/10000,1796169448,66912096616460385936788030,45⟩,
  ⟨3731241/10000,1844940335,46457541753602744389914787,45⟩,
  ⟨3765499/10000,1894985147,32261133287636596307075237,45⟩,
  ⟨151989/400,1946338788,22406474604426188306962619,45⟩,
  ⟨3834001/10000,1999162190,15564554911226061052516096,45⟩,
  ⟨1934123/5000,2053369483,10813540829722889793900769,45⟩,
  ⟨780509/2000,2109135585,7513910145974012722597681,45⟩,
  ⟨1968407/5000,2166365426,5221914622757601555713637,45⟩,
  ⟨1985527/5000,2225097743,3629594475372048782148026,45⟩,
  ⟨250329/625,2285368789,2523189757325169971648576,45⟩,
  ⟨4039533/10000,2347380588,1754301032274255608664689,45⟩,
  ⟨4073773/10000,2411020406,1219887211608467718754593,45⟩,
  ⟨164323/400,2476505516,848390063430902787992295,45⟩,
  ⟨207113/500,2543536745,590107059261134088448098,45⟩,
  ⟨1044127/2500,2612510880,410510641473838815189810,45⟩,
  ⟨2105411/5000,2683493779,285611346517363168702853,45⟩,
  ⟨2122509/5000,2756151215,198738953515687411451339,45⟩,
  ⟨4279281/10000,2830924079,138307631721094804614900,45⟩,
  ⟨4313519/10000,2907668699,96264024902757962787511,45⟩,
  ⟨1086933/2500,2986435488,67009403767038454965634,45⟩,
  ⟨273876/625,3067506163,46650952922351409013735,45⟩,
  ⟨220809/500,3150482236,32481605986444350545902,45⟩,
  ⟨4450417/10000,3235887353,22618608164984338937252,45⟩,
  ⟨560591/1250,3323799834,15752333106644673716629,45⟩,
  ⟨4518919/10000,3413780662,10971695837127685771954,45⟩,
  ⟨2276593/5000,3506405608,7642786838334508486991,45⟩,
  ⟨4587431/10000,3601481813,5324491273614674325289,45⟩,
  ⟨2310827/5000,3699072433,3709814230640203962538,45⟩,
  ⟨290991/625,3799245168,2585075181285547831723,45⟩,
  ⟨2344657/5000,3899863176,1801525783806823360557,45⟩,
  ⟨590443/1250,4005561045,1255606070086967787462,45⟩,
  ⟨4757753/10000,4114056144,875208036951800521606,45⟩,
  ⟨2395971/5000,4225423931,610117544320339085031,45⟩,
  ⟨603277/1250,4340094651,425362724946290679069,45⟩,
  ⟨2430183/5000,4457445501,296584487053306038920,45⟩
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

theorem actual10_classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : 86 ≤ slab N)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) (A : ℝ) (M : Set ℝ)
    (hM : MeasurableSet M) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N
        (certifiedAt (archiveIndex c hc.1)).layers[j]! d10)).toReal ≤
      ((certifiedAt (archiveIndex c hc.1)).eps[j]!:ℝ)*probabilityWeight d10 := by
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

end GBLinnikPureDir7.Wide10
#print axioms GBLinnikPureDir7.Wide10.actual10_classifier

