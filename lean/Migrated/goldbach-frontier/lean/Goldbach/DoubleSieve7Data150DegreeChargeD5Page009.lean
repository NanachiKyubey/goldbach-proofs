import Goldbach.DoubleSieve7Data150DegreeD5Page009
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0026
import Goldbach.DoubleSieve7Data150SamplesD5Part0027
import Goldbach.DoubleSieve7Data150SamplesD5Part0028
import Goldbach.DoubleSieve7Data150SamplesD5Part0029

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0129 : Component → Lanes × Lanes
  | .rough => (⟨6252466631796163260000000, 0⟩, ⟨6252467305087076600000000, 0⟩)
  | .score .first => (⟨0, 384774962214867167841020⟩, ⟨0, 384774920780746348171422⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1215615354121792659632454, 0⟩, ⟨1215615484764642158147498, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨2201089471442721347394334, 8316706535929722563760⟩, ⟨2201089636954208844378940, 8316699139512686490936⟩)
  | .residual .fourth => (⟨8316699139512686490936, 0⟩, ⟨8316706535929722563760, 0⟩)
  | .score .fifth => (⟨6144349349642346664874046, 0⟩, ⟨6144350011844998368307620, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0129_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0129 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0129_first hr
  · exact w150D5Samples0129_second hr
  · exact w150D5Samples0129_third hr
  · exact w150D5Samples0129_fourth hr
  · exact w150D5Samples0129_fifth hr

theorem w150D5Charge0129_checked :
    blockCheck w150D5Packet0129 w150D5Samples0129 MeshSide.shared 20000000 w150D5Charge0129 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0129_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0129 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0129 b :=
  blockPrices_sound w150D5Charge0129_checked w150D5Charge0129_columns hb

theorem w150D5Charge0129_peak :
    packetPeaks w150D5Packet0129 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0129_checked w150D5Charge0129_columns (by decide)

def w150D5Charge0130 : Component → Lanes × Lanes
  | .rough => (⟨359931360611391680000000, 0⟩, ⟨359931469587356960000000, 0⟩)
  | .score .first => (⟨195122578765142713531992, 0⟩, ⟨195122657072912126908208, 0⟩)
  | .residual .first => (⟨195122578765142713531992, 0⟩, ⟨195122657072912126908208, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨14173870692800404373722, 143118379661361060571738⟩, ⟨14173871689664716646518, 143118299649675591423128⟩)
  | .residual .third => (⟨324067007722017900581398, 0⟩, ⟨324067165044608470833428, 0⟩)
  | .score .fourth => (⟨22565470444103993068436, 0⟩, ⟨22565471772674178754090, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨551015357197654874315774, 0⟩, ⟨551015579629246244303700, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0130_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0130 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0130_first hr
  · exact w150D5Samples0130_second hr
  · exact w150D5Samples0130_third hr
  · exact w150D5Samples0130_fourth hr
  · exact w150D5Samples0130_fifth hr

theorem w150D5Charge0130_checked :
    blockCheck w150D5Packet0130 w150D5Samples0130 MeshSide.shared 20000000 w150D5Charge0130 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0130_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0130 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0130 b :=
  blockPrices_sound w150D5Charge0130_checked w150D5Charge0130_columns hb

theorem w150D5Charge0130_peak :
    packetPeaks w150D5Packet0130 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0130_checked w150D5Charge0130_columns (by decide)

def w150D5Charge0131 : Component → Lanes × Lanes
  | .rough => (⟨4680795387728244380000000, 0⟩, ⟨4680798768074064280000000, 0⟩)
  | .score .first => (⟨2001325601307304339772398, 0⟩, ⟨2001327057361126850929740, 0⟩)
  | .residual .first => (⟨2001325601307304339772398, 0⟩, ⟨2001327057361126850929740, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨296052763557639964863834, 805124724605593201247088⟩, ⟨296052971625920024552212, 805124126683370247496424⟩)
  | .residual .third => (⟨2510396964433034622404988, 0⟩, ⟨2510398810340800027624616, 0⟩)
  | .score .fourth => (⟨1716294606670768500554774, 0⟩, ⟨1716295846133043349574044, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5513781170210473290899512, 0⟩, ⟨5513785182950325102092608, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0131_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0131 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0131_first hr
  · exact w150D5Samples0131_second hr
  · exact w150D5Samples0131_third hr
  · exact w150D5Samples0131_fourth hr
  · exact w150D5Samples0131_fifth hr

theorem w150D5Charge0131_checked :
    blockCheck w150D5Packet0131 w150D5Samples0131 MeshSide.shared 20000000 w150D5Charge0131 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0131_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0131 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0131 b :=
  blockPrices_sound w150D5Charge0131_checked w150D5Charge0131_columns hb

theorem w150D5Charge0131_peak :
    packetPeaks w150D5Packet0131 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0131_checked w150D5Charge0131_columns (by decide)

def w150D5Charge0132 : Component → Lanes × Lanes
  | .rough => (⟨1065498167871865240000000, 0⟩, ⟨1065498388355582080000000, 0⟩)
  | .score .first => (⟨552597375049542667216036, 0⟩, ⟨552597487577163931110768, 0⟩)
  | .residual .first => (⟨552597375049542667216036, 0⟩, ⟨552597487577163931110768, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨15583567133573744804642, 333887338041817366740648⟩, ⟨15583571341474495826368, 333887271458861079682328⟩)
  | .residual .third => (⟨870901079374830002093722, 0⟩, ⟨870901254277506802025048, 0⟩)
  | .score .fourth => (⟨345633359082332868599022, 0⟩, ⟨345633424103961977873754, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1563653912017886629521702, 0⟩, ⟨1563654232534297106829712, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0132_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0132 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0132_first hr
  · exact w150D5Samples0132_second hr
  · exact w150D5Samples0132_third hr
  · exact w150D5Samples0132_fourth hr
  · exact w150D5Samples0132_fifth hr

theorem w150D5Charge0132_checked :
    blockCheck w150D5Packet0132 w150D5Samples0132 MeshSide.shared 20000000 w150D5Charge0132 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0132_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0132 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0132 b :=
  blockPrices_sound w150D5Charge0132_checked w150D5Charge0132_columns hb

theorem w150D5Charge0132_peak :
    packetPeaks w150D5Packet0132 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0132_checked w150D5Charge0132_columns (by decide)

def w150D5Charge0133 : Component → Lanes × Lanes
  | .rough => (⟨966037032893361680000000, 0⟩, ⟨966037689927280380000000, 0⟩)
  | .score .first => (⟨303547048851642575572444, 0⟩, ⟨303547256066056423094274, 0⟩)
  | .residual .first => (⟨303547048851642575572444, 0⟩, ⟨303547256066056423094274, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨120894815232882750495312, 0⟩, ⟨120894896104162825167002, 0⟩)
  | .residual .third => (⟨184927622239068653169760, 0⟩, ⟨184927748589299370907760, 0⟩)
  | .score .fourth => (⟨354214190551020115129064, 0⟩, ⟨354214431463873093277574, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨854963709389769631139014, 0⟩, ⟨854964278794568432542566, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0133_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0133 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0133_first hr
  · exact w150D5Samples0133_second hr
  · exact w150D5Samples0133_third hr
  · exact w150D5Samples0133_fourth hr
  · exact w150D5Samples0133_fifth hr

theorem w150D5Charge0133_checked :
    blockCheck w150D5Packet0133 w150D5Samples0133 MeshSide.shared 20000000 w150D5Charge0133 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0133_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0133 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0133 b :=
  blockPrices_sound w150D5Charge0133_checked w150D5Charge0133_columns hb

theorem w150D5Charge0133_peak :
    packetPeaks w150D5Packet0133 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0133_checked w150D5Charge0133_columns (by decide)

def w150D5Charge0134 : Component → Lanes × Lanes
  | .rough => (⟨17973851318673523020000000, 0⟩, ⟨17973867851892671880000000, 0⟩)
  | .score .first => (⟨5651611351487387003378334, 12474531005824925703450⟩, ⟨5651616563981411979241026, 12474529678640772384600⟩)
  | .residual .first => (⟨5651611351487387003378334, 0⟩, ⟨5651616563981411979241026, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2218797361180944029636534, 0⟩, ⟨2218799396726289826322256, 0⟩)
  | .residual .third => (⟨3446119998534599029200560, 0⟩, ⟨3446123176898924627061840, 0⟩)
  | .score .fourth => (⟨6610244105848103215720126, 0⟩, ⟨6610250170147669610654184, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨15374007459521147751603204, 0⟩, ⟨15374021613590242530559866, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0134_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0134 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0134_first hr
  · exact w150D5Samples0134_second hr
  · exact w150D5Samples0134_third hr
  · exact w150D5Samples0134_fourth hr
  · exact w150D5Samples0134_fifth hr

theorem w150D5Charge0134_checked :
    blockCheck w150D5Packet0134 w150D5Samples0134 MeshSide.shared 20000000 w150D5Charge0134 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0134_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0134 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0134 b :=
  blockPrices_sound w150D5Charge0134_checked w150D5Charge0134_columns hb

theorem w150D5Charge0134_peak :
    packetPeaks w150D5Packet0134 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0134_checked w150D5Charge0134_columns (by decide)

def w150D5Charge0135 : Component → Lanes × Lanes
  | .rough => (⟨263243522227389240000000, 0⟩, ⟨263243696895149260000000, 0⟩)
  | .score .first => (⟨0, 53500119867419383834984⟩, ⟨0, 53500087755442908706290⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨72046753088233230280812, 0⟩, ⟨72046804279297485302850, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨193045609399565820098628, 0⟩, ⟨193045737489495214037322, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨151679633896417617793584, 0⟩, ⟨151679734539132172662038, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0135_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0135 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0135_first hr
  · exact w150D5Samples0135_second hr
  · exact w150D5Samples0135_third hr
  · exact w150D5Samples0135_fourth hr
  · exact w150D5Samples0135_fifth hr

theorem w150D5Charge0135_checked :
    blockCheck w150D5Packet0135 w150D5Samples0135 MeshSide.shared 20000000 w150D5Charge0135 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0135_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0135 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0135 b :=
  blockPrices_sound w150D5Charge0135_checked w150D5Charge0135_columns hb

theorem w150D5Charge0135_peak :
    packetPeaks w150D5Packet0135 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0135_checked w150D5Charge0135_columns (by decide)

def w150D5Charge0136 : Component → Lanes × Lanes
  | .rough => (⟨214193494774735660000000, 0⟩, ⟨214193574049517320000000, 0⟩)
  | .score .first => (⟨0, 12606847200305470688802⟩, ⟨0, 12606843305945702885906⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨56735187105110063010166, 0⟩, ⟨56735209018274722814448, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨307303906173560710064838, 0⟩, ⟨307304010715099637713696, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨265914025325867549551350, 0⟩, ⟨265914122480917909795820, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0136_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0136 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0136_first hr
  · exact w150D5Samples0136_second hr
  · exact w150D5Samples0136_third hr
  · exact w150D5Samples0136_fourth hr
  · exact w150D5Samples0136_fifth hr

theorem w150D5Charge0136_checked :
    blockCheck w150D5Packet0136 w150D5Samples0136 MeshSide.shared 20000000 w150D5Charge0136 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0136_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0136 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0136 b :=
  blockPrices_sound w150D5Charge0136_checked w150D5Charge0136_columns hb

theorem w150D5Charge0136_peak :
    packetPeaks w150D5Packet0136 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0136_checked w150D5Charge0136_columns (by decide)

def w150D5Charge0137 : Component → Lanes × Lanes
  | .rough => (⟨839455449629455880000000, 0⟩, ⟨839455754291598220000000, 0⟩)
  | .score .first => (⟨282588414936057671158464, 13980487191828320815888⟩, ⟨282588495013753852425906, 13980479120293264134212⟩)
  | .residual .first => (⟨282588414936057671158464, 0⟩, ⟨282588495013753852425906, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨58527433245728317243948, 654666843906333049221432⟩, ⟨58527467483250781616288, 654666658392012575102208⟩)
  | .residual .third => (⟨937255073328070246260672, 0⟩, ⟨937255338920086901647338, 0⟩)
  | .score .fourth => (⟨1212347791347194681315488, 0⟩, ⟨1212348208144472903528854, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1608199579327615771717468, 0⟩, ⟨1608200117879881770229246, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0137_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0137 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0137_first hr
  · exact w150D5Samples0137_second hr
  · exact w150D5Samples0137_third hr
  · exact w150D5Samples0137_fourth hr
  · exact w150D5Samples0137_fifth hr

theorem w150D5Charge0137_checked :
    blockCheck w150D5Packet0137 w150D5Samples0137 MeshSide.shared 20000000 w150D5Charge0137 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0137_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0137 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0137 b :=
  blockPrices_sound w150D5Charge0137_checked w150D5Charge0137_columns hb

theorem w150D5Charge0137_peak :
    packetPeaks w150D5Packet0137 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0137_checked w150D5Charge0137_columns (by decide)

def w150D5Charge0138 : Component → Lanes × Lanes
  | .rough => (⟨1430115224169097100000000, 0⟩, ⟨1430115411980082040000000, 0⟩)
  | .score .first => (⟨330024667401275892093562, 0⟩, ⟨330024710742020066285476, 0⟩)
  | .residual .first => (⟨330024667401275892093562, 0⟩, ⟨330024710742020066285476, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 847070244283204143965140⟩, ⟨0, 847070133041065652131046⟩)
  | .residual .third => (⟨1177094800442341544224608, 0⟩, ⟨1177094955025224210250616, 0⟩)
  | .score .fourth => (⟨440281306316523037101640, 0⟩, ⟨440281363651808429475536, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2152475004588253059792600, 0⟩, ⟨2152475287263693358896240, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0138_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0138 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0138_first hr
  · exact w150D5Samples0138_second hr
  · exact w150D5Samples0138_third hr
  · exact w150D5Samples0138_fourth hr
  · exact w150D5Samples0138_fifth hr

theorem w150D5Charge0138_checked :
    blockCheck w150D5Packet0138 w150D5Samples0138 MeshSide.shared 20000000 w150D5Charge0138 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0138_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0138 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0138 b :=
  blockPrices_sound w150D5Charge0138_checked w150D5Charge0138_columns hb

theorem w150D5Charge0138_peak :
    packetPeaks w150D5Packet0138 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0138_checked w150D5Charge0138_columns (by decide)

def w150D5Charge0139 : Component → Lanes × Lanes
  | .rough => (⟨4928106664801283820000000, 0⟩, ⟨4928109526846227840000000, 0⟩)
  | .score .first => (⟨0, 6406542384900096192⟩, ⟨0, 6406538664241668966⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 568634353053726160923456⟩, ⟨0, 568634022814094454726138⟩)
  | .residual .third => (⟨568634022814094454726138, 0⟩, ⟨568634353053726160923456, 0⟩)
  | .score .fourth => (⟨657089594961945658268082, 0⟩, ⟨657089976572994473669184, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4844282527297012862992092, 0⟩, ⟨4844285340660289612178304, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0139_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0139 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0139_first hr
  · exact w150D5Samples0139_second hr
  · exact w150D5Samples0139_third hr
  · exact w150D5Samples0139_fourth hr
  · exact w150D5Samples0139_fifth hr

theorem w150D5Charge0139_checked :
    blockCheck w150D5Packet0139 w150D5Samples0139 MeshSide.shared 20000000 w150D5Charge0139 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0139_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0139 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0139 b :=
  blockPrices_sound w150D5Charge0139_checked w150D5Charge0139_columns hb

theorem w150D5Charge0139_peak :
    packetPeaks w150D5Packet0139 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0139_checked w150D5Charge0139_columns (by decide)

def w150D5Charge0140 : Component → Lanes × Lanes
  | .rough => (⟨4375773725258123080000000, 0⟩, ⟨4375774237099513620000000, 0⟩)
  | .score .first => (⟨462981951689371220480946, 475583196865133725655040⟩, ⟨462982001001656120545638, 475583135646713169270750⟩)
  | .residual .first => (⟨462981951689371220480946, 0⟩, ⟨462982001001656120545638, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨745073548087527948421800, 249302381089836351026190⟩, ⟨745073643995524665409536, 249302354536600985570730⟩)
  | .residual .third => (⟨712284306225972206051676, 0⟩, ⟨712284382091492471571828, 0⟩)
  | .score .fourth => (⟨1157470279121751254621544, 0⟩, ⟨1157470402404186149124516, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4103827582696111539876566, 0⟩, ⟨4103828040892956468301074, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0140_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0140 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0140_first hr
  · exact w150D5Samples0140_second hr
  · exact w150D5Samples0140_third hr
  · exact w150D5Samples0140_fourth hr
  · exact w150D5Samples0140_fifth hr

theorem w150D5Charge0140_checked :
    blockCheck w150D5Packet0140 w150D5Samples0140 MeshSide.shared 20000000 w150D5Charge0140 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0140_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0140 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0140 b :=
  blockPrices_sound w150D5Charge0140_checked w150D5Charge0140_columns hb

theorem w150D5Charge0140_peak :
    packetPeaks w150D5Packet0140 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0140_checked w150D5Charge0140_columns (by decide)

def w150D5Charge0141 : Component → Lanes × Lanes
  | .rough => (⟨6451040951170952860000000, 0⟩, ⟨6451046378225095860000000, 0⟩)
  | .score .first => (⟨0, 130163815089440999301042⟩, ⟨0, 130163654926371611551054⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1561859838837254129868768, 256271012481003934133076⟩, ⟨1561861760705260677704112, 256270986867817716398702⟩)
  | .residual .third => (⟨256270986867817716398702, 0⟩, ⟨256271012481003934133076, 0⟩)
  | .score .fourth => (⟨1847162246023219480506658, 0⟩, ⟨1847164184158029013870434, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5737987709380735106636152, 0⟩, ⟨5737992301732849591147890, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0141_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0141 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0141_first hr
  · exact w150D5Samples0141_second hr
  · exact w150D5Samples0141_third hr
  · exact w150D5Samples0141_fourth hr
  · exact w150D5Samples0141_fifth hr

theorem w150D5Charge0141_checked :
    blockCheck w150D5Packet0141 w150D5Samples0141 MeshSide.shared 20000000 w150D5Charge0141 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0141_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0141 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0141 b :=
  blockPrices_sound w150D5Charge0141_checked w150D5Charge0141_columns hb

theorem w150D5Charge0141_peak :
    packetPeaks w150D5Packet0141 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0141_checked w150D5Charge0141_columns (by decide)

def w150D5Charge0142 : Component → Lanes × Lanes
  | .rough => (⟨736810355430028880000000, 0⟩, ⟨736810488921407480000000, 0⟩)
  | .score .first => (⟨147361113232543716962456, 0⟩, ⟨147361139930645898170276, 0⟩)
  | .residual .first => (⟨147361113232543716962456, 0⟩, ⟨147361139930645898170276, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 5668651496516848447380⟩, ⟨0, 5668650469500927188280⟩)
  | .residual .third => (⟨153029763702044644150736, 0⟩, ⟨153029791427162746617656, 0⟩)
  | .score .fourth => (⟨98242682422298443717688, 0⟩, ⟨98242700221384758486548, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨996346424414661913769176, 0⟩, ⟨996346604927404138555396, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0142_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0142 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0142_first hr
  · exact w150D5Samples0142_second hr
  · exact w150D5Samples0142_third hr
  · exact w150D5Samples0142_fourth hr
  · exact w150D5Samples0142_fifth hr

theorem w150D5Charge0142_checked :
    blockCheck w150D5Packet0142 w150D5Samples0142 MeshSide.shared 20000000 w150D5Charge0142 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0142_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0142 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0142 b :=
  blockPrices_sound w150D5Charge0142_checked w150D5Charge0142_columns hb

theorem w150D5Charge0142_peak :
    packetPeaks w150D5Packet0142 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0142_checked w150D5Charge0142_columns (by decide)

def w150D5Charge0143 : Component → Lanes × Lanes
  | .rough => (⟨5847755891637825620000000, 0⟩, ⟨5847761626540434840000000, 0⟩)
  | .score .first => (⟨0, 1349490874437549418244220⟩, ⟨0, 1349489550991206837240210⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2114181291346242888743064, 0⟩, ⟨2114183364726874498836048, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨10525960604948086116, 0⟩, ⟨10525970927772782712, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2695085666109761210182624, 0⟩, ⟨2695088309184148214971968, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0143_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0143 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0143_first hr
  · exact w150D5Samples0143_second hr
  · exact w150D5Samples0143_third hr
  · exact w150D5Samples0143_fourth hr
  · exact w150D5Samples0143_fifth hr

theorem w150D5Charge0143_checked :
    blockCheck w150D5Packet0143 w150D5Samples0143 MeshSide.shared 20000000 w150D5Charge0143 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0143_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0143 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0143 b :=
  blockPrices_sound w150D5Charge0143_checked w150D5Charge0143_columns hb

theorem w150D5Charge0143_peak :
    packetPeaks w150D5Packet0143 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0143_checked w150D5Charge0143_columns (by decide)

def w150D5Charge0144 : Component → Lanes × Lanes
  | .rough => (⟨947894759340527080000000, 0⟩, ⟨947894962542008760000000, 0⟩)
  | .score .first => (⟨0, 29167201944898880549580⟩, ⟨0, 29167195692287688515140⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨444780278767451785537568, 0⟩, ⟨444780374115601753651296, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨1706210566812948744, 0⟩, ⟨1706210932575615768, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨786873317255501525497284, 0⟩, ⟨786873485938598868515148, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0144_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0144 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0144_first hr
  · exact w150D5Samples0144_second hr
  · exact w150D5Samples0144_third hr
  · exact w150D5Samples0144_fourth hr
  · exact w150D5Samples0144_fifth hr

theorem w150D5Charge0144_checked :
    blockCheck w150D5Packet0144 w150D5Samples0144 MeshSide.shared 20000000 w150D5Charge0144 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0144_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0144 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0144 b :=
  blockPrices_sound w150D5Charge0144_checked w150D5Charge0144_columns hb

theorem w150D5Charge0144_peak :
    packetPeaks w150D5Packet0144 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0144_checked w150D5Charge0144_columns (by decide)

def w150D5ChargePage009 : Component → Lanes × Lanes
  | .rough => (⟨57332969938013968480000000, 0⟩, ⟨57333007130315067420000000, 0⟩)
  | .score .first => (⟨9927160102720267800166632, 2461748442359653192730218⟩, ⟨9927167368746747248711312, 2461746804436312544528550⟩)
  | .residual .first => (⟨9927160102720267800166632, 0⟩, ⟨9927167368746747248711312, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨8934322062397181916912624, 3863743928619392116276148⟩, ⟨8934328816576238631996432, 3863742503912999229718984⟩)
  | .residual .third => (⟨11140981625683891019262960, 0⟩, ⟨11140987988149835723596662, 0⟩)
  | .score .fourth => (⟨17162996851976280887195182, 8316706535929722563760⟩, ⟨17163007796114761982817156, 8316699139512686490936⟩)
  | .residual .fourth => (⟨8316699139512686490936, 0⟩, ⟨8316706535929722563760, 0⟩)
  | .score .fifth => (⟨53344442428271217000162148, 0⟩, ⟨53344474244843549889889196, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D5ChargePage009_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page009.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage009 b := by
  have h1 := w150D5Charge0129_price hb
  have h2 := w150D5Charge0130_price hb
  have h3 := w150D5Charge0131_price hb
  have h4 := w150D5Charge0132_price hb
  have h5 := w150D5Charge0133_price hb
  have h6 := w150D5Charge0134_price hb
  have h7 := w150D5Charge0135_price hb
  have h8 := w150D5Charge0136_price hb
  have h9 := w150D5Charge0137_price hb
  have h10 := w150D5Charge0138_price hb
  have h11 := w150D5Charge0139_price hb
  have h12 := w150D5Charge0140_price hb
  have h13 := w150D5Charge0141_price hb
  have h14 := w150D5Charge0142_price hb
  have h15 := w150D5Charge0143_price hb
  have h16 := w150D5Charge0144_price hb
  simp only [w150D5Page009, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage009_peak :
    packetPeaks (w150D5Page009.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page009, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0129_peak, w150D5Charge0130_peak, w150D5Charge0131_peak, w150D5Charge0132_peak, w150D5Charge0133_peak, w150D5Charge0134_peak, w150D5Charge0135_peak, w150D5Charge0136_peak, w150D5Charge0137_peak, w150D5Charge0138_peak, w150D5Charge0139_peak, w150D5Charge0140_peak, w150D5Charge0141_peak, w150D5Charge0142_peak, w150D5Charge0143_peak, w150D5Charge0144_peak]


end Goldbach.DS7.Finite
