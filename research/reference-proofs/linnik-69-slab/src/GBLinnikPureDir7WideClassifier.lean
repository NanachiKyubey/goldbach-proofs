import GBLinnikPolygonCaseIndex
import GBLinnikPolygonCasesMap
import GBLinnikPureDir7WideCompactData00
import GBLinnikPureDir7WideCompactData01
import GBLinnikPureDir7WideCompactData02
import GBLinnikPureDir7WideCompactData03
import GBLinnikPureDir7WideCompactData04
import GBLinnikPureDir7WideCompactData05
import GBLinnikPureDir7WideCompactData06
import GBLinnikPureDir7WideCompactData07
open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
namespace GBLinnikPureDir7.Wide
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def d7 : Fin 28 := ⟨7,by decide⟩

def wideIndex (i : Fin 64) : Fin 104 := ⟨40+i.val,by omega⟩
def wideL (i : Fin 64) : ℕ := (manuscriptTable[(wideIndex i).val]!).cell.L
def wideLayers (i : Fin 64) : Array Layer := (certifiedAt (wideIndex i)).layers
def wideEps (i : Fin 64) : Array ℚ := (certifiedAt (wideIndex i)).eps

theorem wideGeometry : ∀ i : Fin 64, 86 ≤ wideL i ∧ wideL i ≤ 139 := by decide +kernel

def wideK (i : Fin 64) : Fin 54 := ⟨wideL i-86,by have h := wideGeometry i; omega⟩
instance : Inhabited ExactScalars := ⟨⟨0,0,0,0⟩⟩

def wideScalars : Array ExactScalars := #[
  ⟨3995219/10000,2267504189,73238460912603276203554028590,45⟩,
  ⟨249876/625,2272464458,59828329057247960200891498101,45⟩,
  ⟨404027/1000,2348732555,50750699232517683242617043109,45⟩,
  ⟨4043101/10000,2353933040,41468761744474083911177931160,45⟩,
  ⟨510667/1250,2432899259,35174959714598981760681742263,45⟩,
  ⟨2044061/5000,2438200383,28748941514102310085046140881,45⟩,
  ⟨206517/500,2519960009,24384407227903910080967866986,45⟩,
  ⟨4133159/10000,2525515943,19934602124250432328708565697,45⟩,
  ⟨4175363/10000,2610174952,16907370321097581785473831180,45⟩,
  ⟨2089107/5000,2615995188,13825362169866136982628222448,45⟩,
  ⟨2110203/5000,2703661848,11725289769158037232198219154,45⟩,
  ⟨422329/1000,2709760404,9590188529871605897066556187,45⟩,
  ⟨4265473/10000,2800549612,8133043808749979850266300304,45⟩,
  ⟨1067077/2500,2806759266,6653617966921807613746015738,45⟩,
  ⟨4310483/10000,2900780244,5642390026414759702917533013,45⟩,
  ⟨86267/200,2907284821,4617077648853296265329627513,45⟩,
  ⟨4355521/10000,3004663820,3915182755819568302525388892,45⟩,
  ⟨272396/625,3011279004,3204450961551702572205310323,45⟩,
  ⟨4400589/10000,3112340648,2717180114946634269878225628,45⟩,
  ⟨2201717/5000,3119266005,2224414786001114859307833323,45⟩,
  ⟨4446281/10000,3225448267,1798882974325055614370453446,45⟩,
  ⟨4491337/10000,3341005929,1246935333163332540005562609,45⟩,
  ⟨2268171/5000,3460565775,864510210522019276437114561,45⟩,
  ⟨572673/1250,3584507752,599487091795739478625003952,45⟩,
  ⟨2313233/5000,3713004805,415787515581759506895186991,45⟩,
  ⟨4671501/10000,3845966986,288431963025769724677403566,45⟩,
  ⟨471649/1000,3983547362,200121677681358166690670237,45⟩,
  ⟨4760113/10000,4121648432,138874405523180178377321533,45⟩,
  ⟨600643/1250,4269230742,96388712728125158909270965,45⟩,
  ⟨303139/625,4422266763,66912096616460385936788030,45⟩,
  ⟨4895263/10000,4580641829,46457541753602744389914787,45⟩,
  ⟨247013/500,4744533114,32261133287636596307075237,45⟩,
  ⟨311576/625,4914130875,22406474604426188306962619,45⟩,
  ⟨5030323/10000,5090391538,15564554911226061052516096,45⟩,
  ⟨1015059/2000,5272418236,10813540829722889793900769,45⟩,
  ⟨2560163/5000,5461205726,7513910145974012722597681,45⟩,
  ⟨5165319/10000,5656585127,5221914622757601555713637,45⟩,
  ⟨5210373/10000,5859233618,3629594475372048782148026,45⟩,
  ⟨1313823/2500,6068501968,2523189757325169971648576,45⟩,
  ⟨42403/80,6286049894,1754301032274255608664689,45⟩,
  ⟨2672661/5000,6510704831,1219887211608467718754593,45⟩,
  ⟨5390337/10000,6743746885,848390063430902787992295,45⟩,
  ⟨5435317/10000,6984939374,590107059261134088448098,45⟩,
  ⟨342523/625,7235159510,410510641473838815189810,45⟩,
  ⟨5525387/10000,7494155879,285611346517363168702853,45⟩,
  ⟨5570373/10000,7762223395,198738953515687411451339,45⟩,
  ⟨350958/625,8039685029,138307631721094804614900,45⟩,
  ⟨2830179/5000,8327552491,96264024902757962787511,45⟩,
  ⟨2852679/5000,8625525118,67009403767038454965634,45⟩,
  ⟨718791/1250,8933950273,46650952922351409013735,45⟩,
  ⟨2897633/5000,9253172534,32481605986444350545902,45⟩,
  ⟨5840287/10000,9584422512,22618608164984338937252,45⟩,
  ⟨5885279/10000,9927305835,15752333106644673716629,45⟩,
  ⟨2965121/5000,10282222871,10971695837127685771954,45⟩,
  ⟨746897/1250,10649587476,7642786838334508486991,45⟩,
  ⟨3010099/5000,11030835675,5324491273614674325289,45⟩,
  ⟨6065193/10000,11425491299,3709814230640203962538,45⟩,
  ⟨76377/125,11834007839,2585075181285547831723,45⟩,
  ⟨615373/1000,12243760608,1801525783806823360557,45⟩,
  ⟨6198607/10000,12680642591,1255606070086967787462,45⟩,
  ⟨6243577/10000,13134067640,875208036951800521606,45⟩,
  ⟨1572161/2500,13604736870,610117544320339085031,45⟩,
  ⟨1583391/2500,14090654572,425362724946290679069,45⟩,
  ⟨6378583/10000,14595056492,296584487053306038920,45⟩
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

theorem actual7_classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : 86 ≤ slab N)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) (A : ℝ) (M : Set ℝ)
    (hM : MeasurableSet M) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N
        (certifiedAt (archiveIndex c hc.1)).layers[j]! d7)).toReal ≤
      ((certifiedAt (archiveIndex c hc.1)).eps[j]!:ℝ)*probabilityWeight d7 := by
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

end GBLinnikPureDir7.Wide
#print axioms GBLinnikPureDir7.Wide.actual7_classifier

