import GBLinnikPolygonCaseIndex
import GBLinnikPolygonCasesMap
import GBLinnikPureDir9WideCompactData00
import GBLinnikPureDir9WideCompactData01
import GBLinnikPureDir9WideCompactData02
import GBLinnikPureDir9WideCompactData03
import GBLinnikPureDir9WideCompactData04
import GBLinnikPureDir9WideCompactData05
import GBLinnikPureDir9WideCompactData06
import GBLinnikPureDir9WideCompactData07
open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
namespace GBLinnikPureDir7.Wide9
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def d9 : Fin 28 := ⟨9,by decide⟩

def wideIndex (i : Fin 64) : Fin 104 := ⟨40+i.val,by omega⟩
def wideL (i : Fin 64) : ℕ := (manuscriptTable[(wideIndex i).val]!).cell.L
def wideLayers (i : Fin 64) : Array Layer := (certifiedAt (wideIndex i)).layers
def wideEps (i : Fin 64) : Array ℚ := (certifiedAt (wideIndex i)).eps

theorem wideGeometry : ∀ i : Fin 64, 86 ≤ wideL i ∧ wideL i ≤ 139 := by decide +kernel

def wideK (i : Fin 64) : Fin 54 := ⟨wideL i-86,by have h := wideGeometry i; omega⟩
instance : Inhabited ExactScalars := ⟨⟨0,0,0,0⟩⟩

def wideScalars : Array ExactScalars := #[
  ⟨509999/1250,2422763078,73238460912603276203554028590,45⟩,
  ⟨255199/625,2428812383,59828329057247960200891498101,45⟩,
  ⟨165037/400,2511283088,50750699232517683242617043109,45⟩,
  ⟨412907/1000,2517460976,41468761744474083911177931160,45⟩,
  ⟨2085939/5000,2603078009,35174959714598981760681742263,45⟩,
  ⟨208753/500,2609557148,28748941514102310085046140881,45⟩,
  ⟨4217767/10000,2698093400,24384407227903910080967866986,45⟩,
  ⟨4220899/10000,2704703381,19934602124250432328708565697,45⟩,
  ⟨53296/125,2796629401,16907370321097581785473831180,45⟩,
  ⟨266678/625,2803559632,13825362169866136982628222448,45⟩,
  ⟨215481/500,2898825143,11725289769158037232198219154,45⟩,
  ⟨862547/2000,2905888297,9590188529871605897066556187,45⟩,
  ⟨8711/20,3004614525,8133043808749979850266300304,45⟩,
  ⟨87173/200,3012017799,6653617966921807613746015738,45⟩,
  ⟨4401411/10000,3114339996,5642390026414759702917533013,45⟩,
  ⟨1101149/2500,3122098999,4617077648853296265329627513,45⟩,
  ⟨1111839/2500,3228158277,3915182755819568302525388892,45⟩,
  ⟨1112621/2500,3236056736,3204450961551702572205310323,45⟩,
  ⟨898649/2000,3345989830,2717180114946634269878225628,45⟩,
  ⟨4496407/10000,3354265688,2224414786001114859307833323,45⟩,
  ⟨1134981/2500,3470263515,1798882974325055614370453446,45⟩,
  ⟨917161/2000,3596909711,1246935333163332540005562609,45⟩,
  ⟨289483/625,3728300154,864510210522019276437114561,45⟩,
  ⟨292356/625,3864625982,599487091795739478625003952,45⟩,
  ⟨2361807/5000,4005780105,415787515581759506895186991,45⟩,
  ⟨2384741/5000,4151927646,288431963025769724677403566,45⟩,
  ⟨24077/50,4303575363,200121677681358166690670237,45⟩,
  ⟨1214829/2500,4453790502,138874405523180178377321533,45⟩,
  ⟨2452593/5000,4616290541,96388712728125158909270965,45⟩,
  ⟨4951113/10000,4784932595,66912096616460385936788030,45⟩,
  ⟨1249249/2500,4959564983,46457541753602744389914787,45⟩,
  ⟨252147/500,5140815795,32261133287636596307075237,45⟩,
  ⟨2544421/5000,5328515702,22406474604426188306962619,45⟩,
  ⟨2567351/5000,5522887627,15564554911226061052516096,45⟩,
  ⟨1295157/2500,5724644961,10813540829722889793900769,45⟩,
  ⟨2613257/5000,5933587290,7513910145974012722597681,45⟩,
  ⟨131809/250,6149963562,5221914622757601555713637,45⟩,
  ⟨5318277/10000,6374583867,3629594475372048782148026,45⟩,
  ⟨1341039/2500,6607212014,2523189757325169971648576,45⟩,
  ⟨5409997/10000,6848126171,1754301032274255608664689,45⟩,
  ⟨2727957/5000,7098246058,1219887211608467718754593,45⟩,
  ⟨68771/125,7356633380,848390063430902787992295,45⟩,
  ⟨138691/250,7625582072,590107059261134088448098,45⟩,
  ⟨5593449/10000,7903430756,410510641473838815189810,45⟩,
  ⟨281967/500,8191928022,285611346517363168702853,45⟩,
  ⟨5685197/10000,8490730705,198738953515687411451339,45⟩,
  ⟨286551/500,8800198534,138307631721094804614900,45⟩,
  ⟨577693/1000,9121565722,96264024902757962787511,45⟩,
  ⟨727851/1250,9454432289,67009403767038454965634,45⟩,
  ⟨2934327/5000,9799200927,46650952922351409013735,45⟩,
  ⟨1478617/2500,10156288109,32481605986444350545902,45⟩,
  ⟨47683/80,10527152540,22618608164984338937252,45⟩,
  ⟨3003063/5000,10910229597,15752333106644673716629,45⟩,
  ⟨1512993/2500,11308085849,10971695837127685771954,45⟩,
  ⟨1524479/2500,11721347848,7642786838334508486991,45⟩,
  ⟨6143703/10000,12148222653,5324491273614674325289,45⟩,
  ⟨618959/1000,12591627312,3709814230640203962538,45⟩,
  ⟨6235449/10000,13050930550,2585075181285547831723,45⟩,
  ⟨1569809/2500,13505108637,1801525783806823360557,45⟩,
  ⟨632513/1000,13998115576,1255606070086967787462,45⟩,
  ⟨3185499/5000,14508825127,875208036951800521606,45⟩,
  ⟨160421/250,15037862030,610117544320339085031,45⟩,
  ⟨403916/625,15585872672,425362724946290679069,45⟩,
  ⟨3254223/5000,16153525828,296584487053306038920,45⟩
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

theorem actual9_classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : 86 ≤ slab N)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) (A : ℝ) (M : Set ℝ)
    (hM : MeasurableSet M) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N
        (certifiedAt (archiveIndex c hc.1)).layers[j]! d9)).toReal ≤
      ((certifiedAt (archiveIndex c hc.1)).eps[j]!:ℝ)*probabilityWeight d9 := by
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

end GBLinnikPureDir7.Wide9
#print axioms GBLinnikPureDir7.Wide9.actual9_classifier

