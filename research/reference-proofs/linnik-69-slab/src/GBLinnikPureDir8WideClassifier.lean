import GBLinnikPolygonCaseIndex
import GBLinnikPolygonCasesMap
import GBLinnikPureDir8WideCompactData00
import GBLinnikPureDir8WideCompactData01
import GBLinnikPureDir8WideCompactData02
import GBLinnikPureDir8WideCompactData03
import GBLinnikPureDir8WideCompactData04
import GBLinnikPureDir8WideCompactData05
import GBLinnikPureDir8WideCompactData06
import GBLinnikPureDir8WideCompactData07
open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
namespace GBLinnikPureDir7.Wide8
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def d8 : Fin 28 := ⟨8,by decide⟩

def wideIndex (i : Fin 64) : Fin 104 := ⟨40+i.val,by omega⟩
def wideL (i : Fin 64) : ℕ := (manuscriptTable[(wideIndex i).val]!).cell.L
def wideLayers (i : Fin 64) : Array Layer := (certifiedAt (wideIndex i)).layers
def wideEps (i : Fin 64) : Array ℚ := (certifiedAt (wideIndex i)).eps

theorem wideGeometry : ∀ i : Fin 64, 86 ≤ wideL i ∧ wideL i ≤ 139 := by decide +kernel

def wideK (i : Fin 64) : Fin 54 := ⟨wideL i-86,by have h := wideGeometry i; omega⟩
instance : Inhabited ExactScalars := ⟨⟨0,0,0,0⟩⟩

def wideScalars : Array ExactScalars := #[
  ⟨273448/625,3051138827,73238460912603276203554028590,45⟩,
  ⟨109459/250,3058757100,59828329057247960200891498101,45⟩,
  ⟨442453/1000,3171101391,50750699232517683242617043109,45⟩,
  ⟨177107/400,3178902466,41468761744474083911177931160,45⟩,
  ⟨279614/625,3295605475,35174959714598981760681742263,45⟩,
  ⟨111923/250,3303586369,28748941514102310085046140881,45⟩,
  ⟨4523137/10000,3425048691,24384407227903910080967866986,45⟩,
  ⟨4526269/10000,3433439619,19934602124250432328708565697,45⟩,
  ⟨285774/625,3559392581,16907370321097581785473831180,45⟩,
  ⟨285972/625,3568212988,13825362169866136982628222448,45⟩,
  ⟨2310827/5000,3699072433,11725289769158037232198219154,45⟩,
  ⟨2312429/5000,3708343272,9590188529871605897066556187,45⟩,
  ⟨93419/200,3844311774,8133043808749979850266300304,45⟩,
  ⟨46741/100,3853784035,6653617966921807613746015738,45⟩,
  ⟨188811/400,3995344270,5642390026414759702917533013,45⟩,
  ⟨4723369/10000,4005013447,4617077648853296265329627513,45⟩,
  ⟨238477/500,4152115784,3915182755819568302525388892,45⟩,
  ⟨1193167/2500,4162274925,3204450961551702572205310323,45⟩,
  ⟨2409419/5000,4315150035,2717180114946634269878225628,45⟩,
  ⟨2411/5,4325822981,2224414786001114859307833323,45⟩,
  ⟨486883/1000,4487018026,1798882974325055614370453446,45⟩,
  ⟨491821/1000,4663501074,1246935333163332540005562609,45⟩,
  ⟨62093/125,4846357573,864510210522019276437114561,45⟩,
  ⟨627101/1250,5036926914,599487091795739478625003952,45⟩,
  ⟨2533013/5000,5234376418,415787515581759506895186991,45⟩,
  ⟨1278847/2500,5440178005,288431963025769724677403566,45⟩,
  ⟨25823/50,5653408609,200121677681358166690670237,45⟩,
  ⟨651501/1250,5866722656,138874405523180178377321533,45⟩,
  ⟨1315317/2500,6096900528,96388712728125158909270965,45⟩,
  ⟨66381/125,6335871712,66912096616460385936788030,45⟩,
  ⟨1339937/2500,6584497562,46457541753602744389914787,45⟩,
  ⟨216363/400,6843195156,32261133287636596307075237,45⟩,
  ⟨2729179/5000,7111812219,22406474604426188306962619,45⟩,
  ⟨5507597/10000,7390719290,15564554911226061052516096,45⟩,
  ⟨55569/100,7680948421,10813540829722889793900769,45⟩,
  ⟨5606161/10000,7982312753,7513910145974012722597681,45⟩,
  ⟨282769/500,8295229013,5221914622757601555713637,45⟩,
  ⟨1426167/2500,8620876674,3629594475372048782148026,45⟩,
  ⟨1438479/2500,8959028384,2523189757325169971648576,45⟩,
  ⟨5803237/10000,9310975011,1754301032274255608664689,45⟩,
  ⟨2926203/5000,9675598469,1219887211608467718754593,45⟩,
  ⟨118033/200,10055089953,848390063430902787992295,45⟩,
  ⟨1487743/2500,10450102446,590107059261134088448098,45⟩,
  ⟨6000141/10000,10859334829,410510641473838815189810,45⟩,
  ⟨604939/1000,11285298311,285611346517363168702853,45⟩,
  ⟨3049361/5000,11728730959,198738953515687411451339,45⟩,
  ⟨61479/100,12188120911,138307631721094804614900,45⟩,
  ⟨6197163/10000,12666345308,96264024902757962787511,45⟩,
  ⟨780799/1250,13162984113,67009403767038454965634,45⟩,
  ⟨6295587/10000,13678732442,46650952922351409013735,45⟩,
  ⟨793109/1250,14215688182,32481605986444350545902,45⟩,
  ⟨51153/80,14773352667,22618608164984338937252,45⟩,
  ⟨3221673/5000,15352509846,15752333106644673716629,45⟩,
  ⟨1298507/2000,15953972769,10971695837127685771954,45⟩,
  ⟨327091/500,16580242584,7642786838334508486991,45⟩,
  ⟨3295473/5000,17228956195,5324491273614674325289,45⟩,
  ⟨664017/1000,17904421936,3709814230640203962538,45⟩,
  ⟨1337899/2000,18607837703,2585075181285547831723,45⟩,
  ⟨1684187/2500,19307609249,1801525783806823360557,45⟩,
  ⟨3392921/5000,20062531420,1255606070086967787462,45⟩,
  ⟨3417587/5000,20850847432,875208036951800521606,45⟩,
  ⟨1376869/2000,21667413178,610117544320339085031,45⟩,
  ⟨433343/625,22515464929,425362724946290679069,45⟩,
  ⟨349137/500,23398701462,296584487053306038920,45⟩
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

theorem actual8_classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : 86 ≤ slab N)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) (A : ℝ) (M : Set ℝ)
    (hM : MeasurableSet M) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N
        (certifiedAt (archiveIndex c hc.1)).layers[j]! d8)).toReal ≤
      ((certifiedAt (archiveIndex c hc.1)).eps[j]!:ℝ)*probabilityWeight d8 := by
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

end GBLinnikPureDir7.Wide8
#print axioms GBLinnikPureDir7.Wide8.actual8_classifier

