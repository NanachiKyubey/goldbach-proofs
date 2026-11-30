import GBLinnikPolygonCaseIndex
import GBLinnikPolygonCasesMap
import GBLinnikPureDir11OctCompactData00
import GBLinnikPureDir11OctCompactData01
import GBLinnikPureDir11OctCompactData02
import GBLinnikPureDir11OctCompactData03
import GBLinnikPureDir11OctCompactData04
import GBLinnikPureDir11OctCompactData05
import GBLinnikPureDir11OctCompactData06
import GBLinnikPureDir11OctCompactData07
open Set MeasureTheory GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikTableArithmetic GBLinnikTableInterface GBLinnikTable
namespace GBLinnikPureDir7.Wide11Oct
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def d11 : Fin 28 := ⟨11,by decide⟩

def wideIndex (i : Fin 64) : Fin 104 := ⟨40+i.val,by omega⟩
def wideL (i : Fin 64) : ℕ := (manuscriptTable[(wideIndex i).val]!).cell.L
def wideLayers (i : Fin 64) : Array Layer := (certifiedAt (wideIndex i)).layers
def wideEps (i : Fin 64) : Array ℚ := (certifiedAt (wideIndex i)).eps

theorem wideGeometry : ∀ i : Fin 64, 86 ≤ wideL i ∧ wideL i ≤ 139 := by decide +kernel

def wideK (i : Fin 64) : Fin 54 := ⟨wideL i-86,by have h := wideGeometry i; omega⟩
instance : Inhabited ExactScalars := ⟨⟨0,0,0,0⟩⟩

def wideScalars : Array ExactScalars := #[
  ⟨2776627/10000,875162890,73238460912603276203554028590,45⟩,
  ⟨55577/200,876684123,59828329057247960200891498101,45⟩,
  ⟨175494/625,896811043,50750699232517683242617043109,45⟩,
  ⟨2810153/10000,898388153,41468761744474083911177931160,45⟩,
  ⟨177446/625,918962380,35174959714598981760681742263,45⟩,
  ⟨2841411/10000,920597144,28748941514102310085046140881,45⟩,
  ⟨574089/2000,941717506,24384407227903910080967866986,45⟩,
  ⟨574537/2000,943366954,19934602124250432328708565697,45⟩,
  ⟨181357/625,965004424,16907370321097581785473831180,45⟩,
  ⟨580783/2000,966666717,13825362169866136982628222448,45⟩,
  ⟨366617/1250,988833965,11725289769158037232198219154,45⟩,
  ⟨2935227/10000,990605408,9590188529871605897066556187,45⟩,
  ⟨1482123/5000,1013320026,8133043808749979850266300304,45⟩,
  ⟨1483217/5000,1015053651,6653617966921807613746015738,45⟩,
  ⟨2995451/10000,1038327245,5642390026414759702917533013,45⟩,
  ⟨187358/625,1040175976,4617077648853296265329627513,45⟩,
  ⟨1513373/5000,1064026417,3915182755819568302525388892,45⟩,
  ⟨1514491/5000,1065886763,3204450961551702572205310323,45⟩,
  ⟨1529001/5000,1090328437,2717180114946634269878225628,45⟩,
  ⟨3060263/10000,1092256102,2224414786001114859307833323,45⟩,
  ⟨3089757/10000,1117716274,1798882974325055614370453446,45⟩,
  ⟨1560539/5000,1145403634,1246935333163332540005562609,45⟩,
  ⟨1576147/5000,1173680566,864510210522019276437114561,45⟩,
  ⟨795903/2500,1202751419,599487091795739478625003952,45⟩,
  ⟨128593/400,1232441225,415787515581759506895186991,45⟩,
  ⟨202884/625,1262968505,288431963025769724677403566,45⟩,
  ⟨3277359/10000,1294146786,200121677681358166690670237,45⟩,
  ⟨827053/2500,1325719766,138874405523180178377321533,45⟩,
  ⟨1669733/5000,1358488547,96388712728125158909270965,45⟩,
  ⟨1685381/5000,1392112975,66912096616460385936788030,45⟩,
  ⟨1700977/5000,1426453750,46457541753602744389914787,45⟩,
  ⟨686653/2000,1461777539,32261133287636596307075237,45⟩,
  ⟨3464471/10000,1497853189,22406474604426188306962619,45⟩,
  ⟨873931/2500,1534875518,15564554911226061052516096,45⟩,
  ⟨881737/2500,1572777291,10813540829722889793900769,45⟩,
  ⟨3558221/10000,1611676696,7513910145974012722597681,45⟩,
  ⟨3589467/10000,1651503360,5221914622757601555713637,45⟩,
  ⟨1810343/5000,1692278497,3629594475372048782148026,45⟩,
  ⟨1825979/5000,1734132163,2523189757325169971648576,45⟩,
  ⟨736641/2000,1776986253,1754301032274255608664689,45⟩,
  ⟨148577/400,1820860949,1219887211608467718754593,45⟩,
  ⟨187281/500,1865782492,848390063430902787992295,45⟩,
  ⟨472109/1250,1911897409,590107059261134088448098,45⟩,
  ⟨3808099/10000,1959113844,410510641473838815189810,45⟩,
  ⟨3839303/10000,2007460269,285611346517363168702853,45⟩,
  ⟨3870567/10000,2057096198,198738953515687411451339,45⟩,
  ⟨243863/625,2107921533,138307631721094804614900,45⟩,
  ⟨1966513/5000,2159963815,96264024902757962787511,45⟩,
  ⟨1982111/5000,2213252923,67009403767038454965634,45⟩,
  ⟨1997741/5000,2267970138,46650952922351409013735,45⟩,
  ⟨4026721/10000,2324001973,32481605986444350545902,45⟩,
  ⟨4057939/10000,2381379045,22618608164984338937252,45⟩,
  ⟨817827/2000,2440130754,15752333106644673716629,45⟩,
  ⟨412031/1000,2500290923,10971695837127685771954,45⟩,
  ⟨830311/2000,2562074420,7642786838334508486991,45⟩,
  ⟨4182779/10000,2625341547,5324491273614674325289,45⟩,
  ⟨263374/625,2690131042,3709814230640203962538,45⟩,
  ⟨4245169/10000,2756476374,2585075181285547831723,45⟩,
  ⟨1068991/2500,2823597502,1801525783806823360557,45⟩,
  ⟨2153587/5000,2893290959,1255606070086967787462,45⟩,
  ⟨2169183/5000,2964662934,875208036951800521606,45⟩,
  ⟨1092409/2500,3037980641,610117544320339085031,45⟩,
  ⟨4400791/10000,3112831853,425362724946290679069,45⟩,
  ⟨2216013/5000,3189726637,296584487053306038920,45⟩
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

theorem actual11_classifier (N : ℕ) (c : Cell) (hc : admissibleCell N c) (hK : 86 ≤ slab N)
    (j : ℕ) (hj : j<(certifiedAt (archiveIndex c hc.1)).layers.size) (A : ℝ) (M : Set ℝ)
    (hM : MeasurableSet M) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N
        (certifiedAt (archiveIndex c hc.1)).layers[j]! d11)).toReal ≤
      ((certifiedAt (archiveIndex c hc.1)).eps[j]!:ℝ)*probabilityWeight d11 := by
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

end GBLinnikPureDir7.Wide11Oct
#print axioms GBLinnikPureDir7.Wide11Oct.actual11_classifier

