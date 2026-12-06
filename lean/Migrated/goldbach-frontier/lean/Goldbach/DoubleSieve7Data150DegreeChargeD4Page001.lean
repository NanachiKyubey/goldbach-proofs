import Goldbach.DoubleSieve7Data150DegreeD4Page001
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD4Part0001
import Goldbach.DoubleSieve7Data150SamplesD4Part0002
import Goldbach.DoubleSieve7Data150SamplesD4Part0003
import Goldbach.DoubleSieve7Data150SamplesD4Part0004
import Goldbach.DoubleSieve7Data150SamplesD4Part0005

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Charge0001 : Component → Lanes × Lanes
  | .rough => (⟨806447975071547216340000000, 0⟩, ⟨806448602138063582780000000, 0⟩)
  | .score .first => (⟨45562110987193005585560364, 410235641811749450452⟩, ⟨45562169569350545042444378, 410235363647833736530⟩)
  | .residual .first => (⟨45562110987193005585560364, 0⟩, ⟨45562169569350545042444378, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨255796638134596580789876924, 1492538670711713325259216⟩, ⟨255796852146974050504627522, 1492537001369297488367554⟩)
  | .residual .third => (⟨1492537001369297488367554, 0⟩, ⟨1492538670711713325259216, 0⟩)
  | .score .fourth => (⟨150501151483839100185266626, 0⟩, ⟨150501308116898616134768714, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨236810701571707030132858872, 0⟩, ⟨236810867285869316216946396, 0⟩)
  | .residual .fifth => (⟨11640669212254081896, 0⟩, ⟨11640682232205127974, 0⟩)

private theorem w150D4Charge0001_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0001 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0001_first hr
  · exact w150D4Samples0001_second hr
  · exact w150D4Samples0001_third hr
  · exact w150D4Samples0001_fourth hr
  · exact w150D4Samples0001_fifth hr

theorem w150D4Charge0001_checked :
    blockCheck w150D4Packet0001 w150D4Samples0001 MeshSide.shared 20000000 w150D4Charge0001 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0001 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0001 b :=
  blockPrices_sound w150D4Charge0001_checked w150D4Charge0001_columns hb

theorem w150D4Charge0001_peak :
    packetPeaks w150D4Packet0001 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0001_checked w150D4Charge0001_columns (by decide)

def w150D4Charge0002 : Component → Lanes × Lanes
  | .rough => (⟨1687851964785214417780000000, 0⟩, ⟨1687852734014277235360000000, 0⟩)
  | .score .first => (⟨52997833411224884125304882, 78218431894621136092265570⟩, ⟨52997863323262950499493516, 78218416479605957241046574⟩)
  | .residual .first => (⟨52997833411224884125304882, 0⟩, ⟨52997863323262950499493516, 0⟩)
  | .score .second => (⟨0, 698853423152420594448000000⟩, ⟨0, 698853150618103339752000000⟩)
  | .residual .second => (⟨698853150618103339752000000, 0⟩, ⟨698853423152420594448000000, 0⟩)
  | .score .third => (⟨774130921450194444601659966, 0⟩, ⟨774131291607635144026872996, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨1589667198128067402441771446, 0⟩, ⟨1589667880050597540931780888, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨524412384913723997574039036, 0⟩, ⟨524412622742526500994615888, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0002_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0002 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0002_first hr
  · exact w150D4Samples0002_second hr
  · exact w150D4Samples0002_third hr
  · exact w150D4Samples0002_fourth hr
  · exact w150D4Samples0002_fifth hr

theorem w150D4Charge0002_checked :
    blockCheck w150D4Packet0002 w150D4Samples0002 MeshSide.shared 20000000 w150D4Charge0002 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0002_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0002 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0002 b :=
  blockPrices_sound w150D4Charge0002_checked w150D4Charge0002_columns hb

theorem w150D4Charge0002_peak :
    packetPeaks w150D4Packet0002 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0002_checked w150D4Charge0002_columns (by decide)

def w150D4Charge0003 : Component → Lanes × Lanes
  | .rough => (⟨829199499622970728800000000, 0⟩, ⟨829200237405683472120000000, 0⟩)
  | .score .first => (⟨287450990494456903568828698, 97915931788286614930⟩, ⟨287451259630984686631562378, 97915859403832246070⟩)
  | .residual .first => (⟨287450990494456903568828698, 0⟩, ⟨287451259630984686631562378, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨293029125377269989844389906, 2894920716984802382933082⟩, ⟨293029404338356027173536996, 2894916846446443675496292⟩)
  | .residual .third => (⟨2894916846446443675496292, 0⟩, ⟨2894920716984802382933082, 0⟩)
  | .score .fourth => (⟨828491593899470357766570744, 0⟩, ⟨828492373823435089161040306, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨162397670066593130175704476, 0⟩, ⟨162397819628919659218827636, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0003_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0003 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0003_first hr
  · exact w150D4Samples0003_second hr
  · exact w150D4Samples0003_third hr
  · exact w150D4Samples0003_fourth hr
  · exact w150D4Samples0003_fifth hr

theorem w150D4Charge0003_checked :
    blockCheck w150D4Packet0003 w150D4Samples0003 MeshSide.shared 20000000 w150D4Charge0003 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0003_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0003 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0003 b :=
  blockPrices_sound w150D4Charge0003_checked w150D4Charge0003_columns hb

theorem w150D4Charge0003_peak :
    packetPeaks w150D4Packet0003 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0003_checked w150D4Charge0003_columns (by decide)

def w150D4Charge0004 : Component → Lanes × Lanes
  | .rough => (⟨299912508538868680480000000, 0⟩, ⟨299912666550608452740000000, 0⟩)
  | .score .first => (⟨0, 23548941148956187902967374⟩, ⟨0, 23548930331244656901001646⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 22883854253146409664000000⟩, ⟨0, 22883837750843699736000000⟩)
  | .residual .second => (⟨22883837750843699736000000, 0⟩, ⟨22883854253146409664000000, 0⟩)
  | .score .third => (⟨100973340275676070686506538, 1186823420139153355703382⟩, ⟨100973389256359103048560788, 1186821495802657182518454⟩)
  | .residual .third => (⟨1186821495802657182518454, 0⟩, ⟨1186823420139153355703382, 0⟩)
  | .score .fourth => (⟨114364966689540917841870362, 0⟩, ⟨114365017987596050246972740, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨126528312110648429351543304, 0⟩, ⟨126528375989268996021987072, 0⟩)
  | .residual .fifth => (⟨9257168787151819986, 0⟩, ⟨9257183796913449138, 0⟩)

private theorem w150D4Charge0004_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0004 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0004_first hr
  · exact w150D4Samples0004_second hr
  · exact w150D4Samples0004_third hr
  · exact w150D4Samples0004_fourth hr
  · exact w150D4Samples0004_fifth hr

theorem w150D4Charge0004_checked :
    blockCheck w150D4Packet0004 w150D4Samples0004 MeshSide.shared 20000000 w150D4Charge0004 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0004_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0004 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0004 b :=
  blockPrices_sound w150D4Charge0004_checked w150D4Charge0004_columns hb

theorem w150D4Charge0004_peak :
    packetPeaks w150D4Packet0004 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0004_checked w150D4Charge0004_columns (by decide)

def w150D4Charge0005 : Component → Lanes × Lanes
  | .rough => (⟨96580038870207758160000000, 0⟩, ⟨96580110527675982160000000, 0⟩)
  | .score .first => (⟨0, 48290055263837991080⟩, ⟨0, 48290019435103879080⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨16275288106224751875451008, 27800203403994021010⟩, ⟨16275302672836625044547458, 27800185878817770360⟩)
  | .residual .third => (⟨27800185878817770360, 0⟩, ⟨27800203403994021010, 0⟩)
  | .score .fourth => (⟨12247952966301853087573584, 0⟩, ⟨12247964572462007680467774, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨25136496779511527926698384, 0⟩, ⟨25136517485453766382971034, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0005_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0005 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0005_first hr
  · exact w150D4Samples0005_second hr
  · exact w150D4Samples0005_third hr
  · exact w150D4Samples0005_fourth hr
  · exact w150D4Samples0005_fifth hr

theorem w150D4Charge0005_checked :
    blockCheck w150D4Packet0005 w150D4Samples0005 MeshSide.shared 20000000 w150D4Charge0005 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0005_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0005 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0005 b :=
  blockPrices_sound w150D4Charge0005_checked w150D4Charge0005_columns hb

theorem w150D4Charge0005_peak :
    packetPeaks w150D4Packet0005 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0005_checked w150D4Charge0005_columns (by decide)

def w150D4Charge0006 : Component → Lanes × Lanes
  | .rough => (⟨1095571884585414401820000000, 0⟩, ⟨1095572225932533533140000000, 0⟩)
  | .score .first => (⟨0, 6600057713695206491264618⟩, ⟨0, 6600056283797158858062368⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5404082337680044608000000⟩, ⟨0, 5404080061311731088000000⟩)
  | .residual .second => (⟨5404080061311731088000000, 0⟩, ⟨5404082337680044608000000, 0⟩)
  | .score .third => (⟨17546139938274453042444642, 312551202698146933914⟩, ⟨17546155109517222920508076, 312551112353762659260⟩)
  | .residual .third => (⟨312551112353762659260, 0⟩, ⟨312551202698146933914, 0⟩)
  | .score .fourth => (⟨32891117097157284506773970, 0⟩, ⟨32891135011929977339589254, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨66987157217107528322764056, 162232169043654892732⟩, ⟨66987183457554256702433530, 162232128535157936544⟩)
  | .residual .fifth => (⟨405580321337894841360, 0⟩, ⟨405580422609137231830, 0⟩)

private theorem w150D4Charge0006_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0006 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0006_first hr
  · exact w150D4Samples0006_second hr
  · exact w150D4Samples0006_third hr
  · exact w150D4Samples0006_fourth hr
  · exact w150D4Samples0006_fifth hr

theorem w150D4Charge0006_checked :
    blockCheck w150D4Packet0006 w150D4Samples0006 MeshSide.shared 20000000 w150D4Charge0006 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0006_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0006 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0006 b :=
  blockPrices_sound w150D4Charge0006_checked w150D4Charge0006_columns hb

theorem w150D4Charge0006_peak :
    packetPeaks w150D4Packet0006 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0006_checked w150D4Charge0006_columns (by decide)

def w150D4Charge0007 : Component → Lanes × Lanes
  | .rough => (⟨2073327620697748549460000000, 0⟩, ⟨2073328371249433723820000000, 0⟩)
  | .score .first => (⟨0, 1036664185624716861910⟩, ⟨0, 1036663810348874274730⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨247456762673990678714272972, 195761729810532159318⟩, ⟨247456864824419395208806274, 195761713634094180858⟩)
  | .residual .third => (⟨195761713634094180858, 0⟩, ⟨195761729810532159318, 0⟩)
  | .score .fourth => (⟨118596573800158176012231180, 0⟩, ⟨118596604713520961145525264, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨223395134507748484049462404, 210546935751412257300⟩, ⟨223395187587036775567868814, 210546815612693502856⟩)
  | .residual .fifth => (⟨210546815612693502856, 0⟩, ⟨210546935751412257300, 0⟩)

private theorem w150D4Charge0007_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0007 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0007_first hr
  · exact w150D4Samples0007_second hr
  · exact w150D4Samples0007_third hr
  · exact w150D4Samples0007_fourth hr
  · exact w150D4Samples0007_fifth hr

theorem w150D4Charge0007_checked :
    blockCheck w150D4Packet0007 w150D4Samples0007 MeshSide.shared 20000000 w150D4Charge0007 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0007_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0007 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0007 b :=
  blockPrices_sound w150D4Charge0007_checked w150D4Charge0007_columns hb

theorem w150D4Charge0007_peak :
    packetPeaks w150D4Packet0007 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0007_checked w150D4Charge0007_columns (by decide)

def w150D4Charge0008 : Component → Lanes × Lanes
  | .rough => (⟨2749855619021156938400000000, 0⟩, ⟨2749858026452461294860000000, 0⟩)
  | .score .first => (⟨0, 49050276659880984515834162⟩, ⟨0, 49050211324810858789567404⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 16796334726215417472000000⟩, ⟨0, 16796322614195699064000000⟩)
  | .residual .second => (⟨16796322614195699064000000, 0⟩, ⟨16796334726215417472000000, 0⟩)
  | .score .third => (⟨347331181555741254677824468, 827406679172558480930⟩, ⟨347331630482804808749335748, 827406184715932002960⟩)
  | .residual .third => (⟨827406184715932002960, 0⟩, ⟨827406679172558480930, 0⟩)
  | .score .fourth => (⟨697611737251624332431919504, 0⟩, ⟨697612345403665088069873330, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨969862010896364801911471258, 166979259574947739124⟩, ⟨969862926110251692195466132, 166979131272631251828⟩)
  | .residual .fifth => (⟨584426959454209381398, 0⟩, ⟨584427408512317086934, 0⟩)

private theorem w150D4Charge0008_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0008 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0008_first hr
  · exact w150D4Samples0008_second hr
  · exact w150D4Samples0008_third hr
  · exact w150D4Samples0008_fourth hr
  · exact w150D4Samples0008_fifth hr

theorem w150D4Charge0008_checked :
    blockCheck w150D4Packet0008 w150D4Samples0008 MeshSide.shared 20000000 w150D4Charge0008 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0008_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0008 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0008 b :=
  blockPrices_sound w150D4Charge0008_checked w150D4Charge0008_columns hb

theorem w150D4Charge0008_peak :
    packetPeaks w150D4Packet0008 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0008_checked w150D4Charge0008_columns (by decide)

def w150D4Charge0009 : Component → Lanes × Lanes
  | .rough => (⟨2300256411023515562140000000, 0⟩, ⟨2300257390731710944700000000, 0⟩)
  | .score .first => (⟨0, 1150128695365855472350⟩, ⟨0, 1150128205511757781070⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨172431814869597059901981460, 476920983398475154320⟩, ⟨172431927062965962903679966, 476920881919388495330⟩)
  | .residual .third => (⟨476920881919388495330, 0⟩, ⟨476920983398475154320, 0⟩)
  | .score .fourth => (⟨1150128205511757781070, 0⟩, ⟨1150128695365855472350, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨66306918145862569860241612, 439869578461255138360⟩, ⟨66307005776463266982022020, 439869409191790018480⟩)
  | .residual .fifth => (⟨916790291111178513810, 0⟩, ⟨916790561859730292680, 0⟩)

private theorem w150D4Charge0009_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0009 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0009_first hr
  · exact w150D4Samples0009_second hr
  · exact w150D4Samples0009_third hr
  · exact w150D4Samples0009_fourth hr
  · exact w150D4Samples0009_fifth hr

theorem w150D4Charge0009_checked :
    blockCheck w150D4Packet0009 w150D4Samples0009 MeshSide.shared 20000000 w150D4Charge0009 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0009_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0009 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0009 b :=
  blockPrices_sound w150D4Charge0009_checked w150D4Charge0009_columns hb

theorem w150D4Charge0009_peak :
    packetPeaks w150D4Packet0009 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0009_checked w150D4Charge0009_columns (by decide)

def w150D4Charge0010 : Component → Lanes × Lanes
  | .rough => (⟨495605944320064710580000000, 0⟩, ⟨495606289365376583140000000, 0⟩)
  | .score .first => (⟨0, 165667695160561886486⟩, ⟨0, 165667585732366259866⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨30357883047272175929412830, 142826638030459458800⟩, ⟨30357892980291783853310992, 142826517097371897336⟩)
  | .residual .third => (⟨142826517097371897336, 0⟩, ⟨142826638030459458800, 0⟩)
  | .score .fourth => (⟨247802972160032355290, 0⟩, ⟨247803144682688291570, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨140524305983784630291132760, 46656204127848573812⟩, ⟨140524380774725563390545540, 46656164217175481608⟩)
  | .residual .fifth => (⟨118524236893566151312, 0⟩, ⟨118524351369752370068, 0⟩)

private theorem w150D4Charge0010_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0010 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0010_first hr
  · exact w150D4Samples0010_second hr
  · exact w150D4Samples0010_third hr
  · exact w150D4Samples0010_fourth hr
  · exact w150D4Samples0010_fifth hr

theorem w150D4Charge0010_checked :
    blockCheck w150D4Packet0010 w150D4Samples0010 MeshSide.shared 20000000 w150D4Charge0010 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0010_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0010 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0010 b :=
  blockPrices_sound w150D4Charge0010_checked w150D4Charge0010_columns hb

theorem w150D4Charge0010_peak :
    packetPeaks w150D4Packet0010 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0010_checked w150D4Charge0010_columns (by decide)

def w150D4Charge0011 : Component → Lanes × Lanes
  | .rough => (⟨3405976488476399914600000000, 0⟩, ⟨3405978715424574140540000000, 0⟩)
  | .score .first => (⟨31504935509283236908627184, 1001975979625944936666⟩, ⟨31504939914195715112025696, 1001975314312326320496⟩)
  | .residual .first => (⟨31504935509283236908627184, 0⟩, ⟨31504939914195715112025696, 0⟩)
  | .score .second => (⟨52847019281583077024000000, 0⟩, ⟨52847026670472814656000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨44655476609545531685209684, 1146594930210573083744⟩, ⟨44655489594081913786819620, 1146594146013817591316⟩)
  | .residual .third => (⟨1153200023424015475944, 0⟩, ⟨1153200808544382185576, 0⟩)
  | .score .fourth => (⟨1702988244238199957300, 0⟩, ⟨1702989357712287070270, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨723110292433452119578398600, 294637465864134859870⟩, ⟨723110871668065778192485840, 294637328011543578316⟩)
  | .residual .fifth => (⟨734022765758905744560, 0⟩, ⟨734023135271090233426, 0⟩)

private theorem w150D4Charge0011_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0011 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0011_first hr
  · exact w150D4Samples0011_second hr
  · exact w150D4Samples0011_third hr
  · exact w150D4Samples0011_fourth hr
  · exact w150D4Samples0011_fifth hr

theorem w150D4Charge0011_checked :
    blockCheck w150D4Packet0011 w150D4Samples0011 MeshSide.shared 20000000 w150D4Charge0011 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0011_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0011 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0011 b :=
  blockPrices_sound w150D4Charge0011_checked w150D4Charge0011_columns hb

theorem w150D4Charge0011_peak :
    packetPeaks w150D4Packet0011 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0011_checked w150D4Charge0011_columns (by decide)

def w150D4Charge0012 : Component → Lanes × Lanes
  | .rough => (⟨3312281931505781817200000000, 0⟩, ⟨3312284454519114700620000000, 0⟩)
  | .score .first => (⟨321232587876769411518793256, 791619515436249282336⟩, ⟨321232656990731405775266600, 791618802007186237854⟩)
  | .residual .first => (⟨321232587876769411518793256, 0⟩, ⟨321232656990731405775266600, 0⟩)
  | .score .second => (⟨538842073185462152816000000, 0⟩, ⟨538842189118627007600000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨321948991460428055315946094, 705702622593465128782⟩, ⟨321949060680505709751505954, 705702018071785566464⟩)
  | .residual .third => (⟨773057277219968335566, 0⟩, ⟨773057896233293504732, 0⟩)
  | .score .fourth => (⟨1656140965752890908600, 0⟩, ⟨1656142227259557350310, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨348726898992498933785199552, 584719745599259882744⟩, ⟨348727113412311594930409782, 584719268817961769774⟩)
  | .residual .fifth => (⟨950554112550284727388, 0⟩, ⟨950554944956672771834, 0⟩)

private theorem w150D4Charge0012_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0012 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0012_first hr
  · exact w150D4Samples0012_second hr
  · exact w150D4Samples0012_third hr
  · exact w150D4Samples0012_fourth hr
  · exact w150D4Samples0012_fifth hr

theorem w150D4Charge0012_checked :
    blockCheck w150D4Packet0012 w150D4Samples0012 MeshSide.shared 20000000 w150D4Charge0012 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0012_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0012 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0012 b :=
  blockPrices_sound w150D4Charge0012_checked w150D4Charge0012_columns hb

theorem w150D4Charge0012_peak :
    packetPeaks w150D4Packet0012 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0012_checked w150D4Charge0012_columns (by decide)

def w150D4Charge0013 : Component → Lanes × Lanes
  | .rough => (⟨775552547896274974680000000, 0⟩, ⟨775552954464026367060000000, 0⟩)
  | .score .first => (⟨261243530873156520423027956, 91113457362487940120⟩, ⟨261243657924502677125179464, 91113401294648028880⟩)
  | .residual .first => (⟨261243530873156520423027956, 0⟩, ⟨261243657924502677125179464, 0⟩)
  | .score .second => (⟨438215235727723921984000000, 0⟩, ⟨438215448846245213408000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨261243491755503197158998296, 45556728681243970060⟩, ⟨261243618806828940050774452, 45556700647324014440⟩)
  | .residual .third => (⟨84674353970588044100, 0⟩, ⟨84674402418318375072, 0⟩)
  | .score .fourth => (⟨387776273948137487340, 0⟩, ⟨387776477232013183530, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 232665886339207910118⟩, ⟨0, 232665764368882492404⟩)
  | .residual .fifth => (⟨317340118339470536504, 0⟩, ⟨317340288757526285190, 0⟩)

private theorem w150D4Charge0013_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0013 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0013_first hr
  · exact w150D4Samples0013_second hr
  · exact w150D4Samples0013_third hr
  · exact w150D4Samples0013_fourth hr
  · exact w150D4Samples0013_fifth hr

theorem w150D4Charge0013_checked :
    blockCheck w150D4Packet0013 w150D4Samples0013 MeshSide.shared 20000000 w150D4Charge0013 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0013_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0013 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0013 b :=
  blockPrices_sound w150D4Charge0013_checked w150D4Charge0013_columns hb

theorem w150D4Charge0013_peak :
    packetPeaks w150D4Packet0013 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0013_checked w150D4Charge0013_columns (by decide)

def w150D4Charge0014 : Component → Lanes × Lanes
  | .rough => (⟨2732479660833791311300000000, 0⟩, ⟨2732481021888664599220000000, 0⟩)
  | .score .first => (⟨862451685342421523871096752, 277233756116828440656⟩, ⟨862452169166820052129902360, 277233652141697081538⟩)
  | .residual .first => (⟨862451685342421523871096752, 0⟩, ⟨862452169166820052129902360, 0⟩)
  | .score .second => (⟨1446693989622507498272000000, 0⟩, ⟨1446694801199389170960000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨862451504505672821057659468, 184822504077885627104⟩, ⟨862451988329969902206255990, 184822434761131387692⟩)
  | .residual .third => (⟨365659183463944824976, 0⟩, ⟨365659354227809273474, 0⟩)
  | .score .fourth => (⟨1366239830416895655650, 0⟩, ⟨1366240510944332299610, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 819744306566599379766⟩, ⟨0, 819743898250137393390⟩)
  | .residual .fifth => (⟨1185403081714082218366, 0⟩, ⟨1185403660794408653240, 0⟩)

private theorem w150D4Charge0014_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0014 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0014_first hr
  · exact w150D4Samples0014_second hr
  · exact w150D4Samples0014_third hr
  · exact w150D4Samples0014_fourth hr
  · exact w150D4Samples0014_fifth hr

theorem w150D4Charge0014_checked :
    blockCheck w150D4Packet0014 w150D4Samples0014 MeshSide.shared 20000000 w150D4Charge0014 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0014_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0014 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0014 b :=
  blockPrices_sound w150D4Charge0014_checked w150D4Charge0014_columns hb

theorem w150D4Charge0014_peak :
    packetPeaks w150D4Packet0014 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0014_checked w150D4Charge0014_columns (by decide)

def w150D4Charge0015 : Component → Lanes × Lanes
  | .rough => (⟨639305914983731185380000000, 0⟩, ⟨639306069308963836720000000, 0⟩)
  | .score .first => (⟨109252924452975119159168184, 125589107370899287184⟩, ⟨109252960450987287286526920, 125589082697163827050⟩)
  | .residual .first => (⟨109252924452975119159168184, 0⟩, ⟨109252960450987287286526920, 0⟩)
  | .score .second => (⟨183263076460970403024000000, 0⟩, ⟨183263136844767811120000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨111391002213975355940366676, 81464207187382403458⟩, ⟨111391039125417285086551366, 81464192304278997610⟩)
  | .residual .third => (⟨104372076861900297988, 0⟩, ⟨104372099292978379848, 0⟩)
  | .score .fourth => (⟨307048148117323729840, 5041925789996130676⟩, ⟨307048220179491591670, 5041923749816745140⟩)
  | .residual .fourth => (⟨5041923749816745140, 0⟩, ⟨5041925789996130676, 0⟩)
  | .score .fifth => (⟨3041471928416889690635460, 184228932107694955002⟩, ⟨3041472783454626199263708, 184228888870394237904⟩)
  | .residual .fifth => (⟨284140263559702429462, 0⟩, ⟨284140328073895615280, 0⟩)

private theorem w150D4Charge0015_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0015 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0015_first hr
  · exact w150D4Samples0015_second hr
  · exact w150D4Samples0015_third hr
  · exact w150D4Samples0015_fourth hr
  · exact w150D4Samples0015_fifth hr

theorem w150D4Charge0015_checked :
    blockCheck w150D4Packet0015 w150D4Samples0015 MeshSide.shared 20000000 w150D4Charge0015 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0015_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0015 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0015 b :=
  blockPrices_sound w150D4Charge0015_checked w150D4Charge0015_columns hb

theorem w150D4Charge0015_peak :
    packetPeaks w150D4Packet0015 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0015_checked w150D4Charge0015_columns (by decide)

def w150D4Charge0016 : Component → Lanes × Lanes
  | .rough => (⟨78729630521642820260000000, 0⟩, ⟨78729652216294974660000000, 0⟩)
  | .score .first => (⟨0, 31491860886517989864⟩, ⟨0, 31491852208657128104⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1231208219678620850480330, 21883244909429337324⟩, ⟨1231208988294422014555082, 21883239684828510574⟩)
  | .residual .third => (⟨21883239684828510574, 0⟩, ⟨21883244909429337324, 0⟩)
  | .score .fourth => (⟨10952154634942230563680458, 0⟩, ⟨10952158635195278440856698, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨39902425680743452839250730, 0⟩, ⟨39902436239050139620748744, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0016_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0016 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0016_first hr
  · exact w150D4Samples0016_second hr
  · exact w150D4Samples0016_third hr
  · exact w150D4Samples0016_fourth hr
  · exact w150D4Samples0016_fifth hr

theorem w150D4Charge0016_checked :
    blockCheck w150D4Packet0016 w150D4Samples0016 MeshSide.shared 20000000 w150D4Charge0016 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0016_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0016 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0016 b :=
  blockPrices_sound w150D4Charge0016_checked w150D4Charge0016_columns hb

theorem w150D4Charge0016_peak :
    packetPeaks w150D4Packet0016 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0016_checked w150D4Charge0016_columns (by decide)

def w150D4ChargePage001 : Component → Lanes × Lanes
  | .rough => (⟨23378935640754330987380000000, 0⟩, ⟨23378949522189463423640000000, 0⟩)
  | .score .first => (⟨1971696598947480605160407276, 157422935343035328938485758⟩, ⟨1971697676970835319602401312, 157422842342407373236479260⟩)
  | .residual .first => (⟨1971696598947480605160407276, 0⟩, ⟨1971697676970835319602401312, 0⟩)
  | .score .second => (⟨2659861394278247053120000000, 743937694469462466192000000⟩, ⟨2659862602679502017744000000, 743937391044454469640000000⟩)
  | .residual .second => (⟨743937391044454469640000000, 0⟩, ⟨743937694469462466192000000, 0⟩)
  | .score .third => (⟨3858250770193641042072481262, 5578452099509843209654444⟩, ⟨3858253116007258296330249280, 5578444632945480879456500⟩)
  | .residual .third => (⟨5578761456368622958877552, 0⟩, ⟨5578768923077809441159998, 0⟩)
  | .score .fourth => (⟨3555331264075741800075532964, 5041925789996130676⟩, ⟨3555333606443933985376134278, 5041923749816745140⟩)
  | .residual .fourth => (⟨5041923749816745140, 0⟩, ⟨5041925789996130676, 0⟩)
  | .score .fifth => (⟨3657142181228163525489400504, 3142280483436015588828⟩, ⟨3657144780940951932616592136, 3142278797148367663104⟩)
  | .residual .fifth => (⟨5728226804331393948898, 0⟩, ⟨5728229903985061374894, 0⟩)

theorem w150D4ChargePage001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D4Page001.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4ChargePage001 b := by
  have h1 := w150D4Charge0001_price hb
  have h2 := w150D4Charge0002_price hb
  have h3 := w150D4Charge0003_price hb
  have h4 := w150D4Charge0004_price hb
  have h5 := w150D4Charge0005_price hb
  have h6 := w150D4Charge0006_price hb
  have h7 := w150D4Charge0007_price hb
  have h8 := w150D4Charge0008_price hb
  have h9 := w150D4Charge0009_price hb
  have h10 := w150D4Charge0010_price hb
  have h11 := w150D4Charge0011_price hb
  have h12 := w150D4Charge0012_price hb
  have h13 := w150D4Charge0013_price hb
  have h14 := w150D4Charge0014_price hb
  have h15 := w150D4Charge0015_price hb
  have h16 := w150D4Charge0016_price hb
  simp only [w150D4Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D4ChargePage001_peak :
    packetPeaks (w150D4Page001.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D4Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D4Charge0001_peak, w150D4Charge0002_peak, w150D4Charge0003_peak, w150D4Charge0004_peak, w150D4Charge0005_peak, w150D4Charge0006_peak, w150D4Charge0007_peak, w150D4Charge0008_peak, w150D4Charge0009_peak, w150D4Charge0010_peak, w150D4Charge0011_peak, w150D4Charge0012_peak, w150D4Charge0013_peak, w150D4Charge0014_peak, w150D4Charge0015_peak, w150D4Charge0016_peak]


end Goldbach.DS7.Finite
