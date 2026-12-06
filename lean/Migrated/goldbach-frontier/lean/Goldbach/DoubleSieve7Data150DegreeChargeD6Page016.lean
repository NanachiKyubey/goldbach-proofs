import Goldbach.DoubleSieve7Data150DegreeD6Page016
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0061
import Goldbach.DoubleSieve7Data150SamplesD6Part0062
import Goldbach.DoubleSieve7Data150SamplesD6Part0063

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0241 : Component → Lanes × Lanes
  | .rough => (⟨11524927499456940000000, 0⟩, ⟨11524932157408260000000, 0⟩)
  | .score .first => (⟨0, 100798883350439591169210⟩, ⟨0, 100798842611259061164990⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 138299185888899120000000⟩, ⟨0, 138299129993483280000000⟩)
  | .residual .second => (⟨138299129993483280000000, 0⟩, ⟨138299185888899120000000, 0⟩)
  | .score .third => (⟨0, 53369352728810430570762⟩, ⟨0, 53369331158891962034478⟩)
  | .residual .third => (⟨53369331158891962034478, 0⟩, ⟨53369352728810430570762, 0⟩)
  | .score .fourth => (⟨51478064048897829429516, 0⟩, ⟨51478084854435773065764, 0⟩)
  | .residual .fourth => (⟨86821065944585450570484, 0⟩, ⟨86821101034463346934236, 0⟩)
  | .score .fifth => (⟨53909421531313512722310, 0⟩, ⟨53909443319516622377490, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0241_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0241 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0241_first hr
  · exact w150D6Samples0241_second hr
  · exact w150D6Samples0241_third hr
  · exact w150D6Samples0241_fourth hr
  · exact w150D6Samples0241_fifth hr

theorem w150D6Charge0241_checked :
    blockCheck w150D6Packet0241 w150D6Samples0241 MeshSide.shared 20000000 w150D6Charge0241 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0241_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0241 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0241 b :=
  blockPrices_sound w150D6Charge0241_checked w150D6Charge0241_columns hb

theorem w150D6Charge0241_peak :
    packetPeaks w150D6Packet0241 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0241_checked w150D6Charge0241_columns (by decide)

def w150D6Charge0242 : Component → Lanes × Lanes
  | .rough => (⟨273960092280750720000000, 0⟩, ⟨273960225871960620000000, 0⟩)
  | .score .first => (⟨0, 2389777378039521053050530⟩, ⟨0, 2389776212712509411743680⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3287522710463527440000000⟩, ⟨0, 3287521107369008640000000⟩)
  | .residual .second => (⟨3287521107369008640000000, 0⟩, ⟨3287522710463527440000000, 0⟩)
  | .score .third => (⟨0, 1152741565728725910500016⟩, ⟨0, 1152741003617419506141696⟩)
  | .residual .third => (⟨1152741003617419506141696, 0⟩, ⟨1152741565728725910500016, 0⟩)
  | .score .fourth => (⟨1235865700857152608853376, 0⟩, ⟨1235866303502570329859796, 0⟩)
  | .residual .fourth => (⟨2051655406511856031146624, 0⟩, ⟨2051656406960957110140204, 0⟩)
  | .score .fifth => (⟨1232901726618767166813696, 0⟩, ⟨1232902327818861587912016, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0242_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0242 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0242_first hr
  · exact w150D6Samples0242_second hr
  · exact w150D6Samples0242_third hr
  · exact w150D6Samples0242_fourth hr
  · exact w150D6Samples0242_fifth hr

theorem w150D6Charge0242_checked :
    blockCheck w150D6Packet0242 w150D6Samples0242 MeshSide.shared 20000000 w150D6Charge0242 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0242_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0242 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0242 b :=
  blockPrices_sound w150D6Charge0242_checked w150D6Charge0242_columns hb

theorem w150D6Charge0242_peak :
    packetPeaks w150D6Packet0242 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0242_checked w150D6Charge0242_columns (by decide)

def w150D6Charge0243 : Component → Lanes × Lanes
  | .rough => (⟨268933129316977120000000, 0⟩, ⟨268933182748159420000000, 0⟩)
  | .score .first => (⟨0, 2345926071166588595652730⟩, ⟨0, 2345925605082030751395280⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3227198192977913040000000⟩, ⟨0, 3227197551803725440000000⟩)
  | .residual .second => (⟨3227197551803725440000000, 0⟩, ⟨3227198192977913040000000, 0⟩)
  | .score .third => (⟨0, 1120211348047491293130322⟩, ⟨0, 1120211125485826940597392⟩)
  | .residual .third => (⟨1120211125485826940597392, 0⟩, ⟨1120211348047491293130322, 0⟩)
  | .score .fourth => (⟨1126532264223857829314432, 0⟩, ⟨1126532488041395406217712, 0⟩)
  | .residual .fourth => (⟨2100665287579867610685568, 0⟩, ⟨2100665704936517633782288, 0⟩)
  | .score .fifth => (⟨1163465576992407453042256, 0⟩, ⟨1163465808147793559396746, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0243_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0243 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0243_first hr
  · exact w150D6Samples0243_second hr
  · exact w150D6Samples0243_third hr
  · exact w150D6Samples0243_fourth hr
  · exact w150D6Samples0243_fifth hr

theorem w150D6Charge0243_checked :
    blockCheck w150D6Packet0243 w150D6Samples0243 MeshSide.shared 20000000 w150D6Charge0243 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0243_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0243 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0243 b :=
  blockPrices_sound w150D6Charge0243_checked w150D6Charge0243_columns hb

theorem w150D6Charge0243_peak :
    packetPeaks w150D6Packet0243 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0243_checked w150D6Charge0243_columns (by decide)

def w150D6Charge0244 : Component → Lanes × Lanes
  | .rough => (⟨45060083211473360000000, 0⟩, ⟨45060088849917060000000, 0⟩)
  | .score .first => (⟨0, 393062827435067782620390⟩, ⟨0, 393062778250463854358840⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 540721066199004720000000⟩, ⟨0, 540720998537680320000000⟩)
  | .residual .second => (⟨540720998537680320000000, 0⟩, ⟨540721066199004720000000, 0⟩)
  | .score .third => (⟨0, 185786414219440421628684⟩, ⟨0, 185786390971678077211504⟩)
  | .residual .third => (⟨185786390971678077211504, 0⟩, ⟨185786414219440421628684, 0⟩)
  | .score .fourth => (⟨174232535035424192973904, 0⟩, ⟨174232556837433188274084, 0⟩)
  | .residual .fourth => (⟨366488463502256127026096, 0⟩, ⟨366488509361571531725916, 0⟩)
  | .score .fifth => (⟨187096485855001738269488, 0⟩, ⟨187096509266698450197948, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0244_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0244 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0244_first hr
  · exact w150D6Samples0244_second hr
  · exact w150D6Samples0244_third hr
  · exact w150D6Samples0244_fourth hr
  · exact w150D6Samples0244_fifth hr

theorem w150D6Charge0244_checked :
    blockCheck w150D6Packet0244 w150D6Samples0244 MeshSide.shared 20000000 w150D6Charge0244 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0244_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0244 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0244 b :=
  blockPrices_sound w150D6Charge0244_checked w150D6Charge0244_columns hb

theorem w150D6Charge0244_peak :
    packetPeaks w150D6Packet0244 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0244_checked w150D6Charge0244_columns (by decide)

def w150D6Charge0245 : Component → Lanes × Lanes
  | .rough => (⟨3426575646869140000000, 0⟩, ⟨3426576517358740000000, 0⟩)
  | .score .first => (⟨0, 30786487566734030842926⟩, ⟨0, 30786479745715847939886⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 41118918208304880000000⟩, ⟨0, 41118907762429680000000⟩)
  | .residual .second => (⟨41118907762429680000000, 0⟩, ⟨41118918208304880000000, 0⟩)
  | .score .third => (⟨0, 39682407213265689657138⟩, ⟨0, 39682397132322623853618⟩)
  | .residual .third => (⟨39682397132322623853618, 0⟩, ⟨39682407213265689657138, 0⟩)
  | .score .fourth => (⟨37007033091092252284958, 0⟩, ⟨37007042492384023586078, 0⟩)
  | .residual .fourth => (⟨4111874671337427715042, 0⟩, ⟨4111875715920856413922, 0⟩)
  | .score .fifth => (⟨43673565536635615808450, 0⟩, ⟨43673576631497808416450, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0245_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0245 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0245_first hr
  · exact w150D6Samples0245_second hr
  · exact w150D6Samples0245_third hr
  · exact w150D6Samples0245_fourth hr
  · exact w150D6Samples0245_fifth hr

theorem w150D6Charge0245_checked :
    blockCheck w150D6Packet0245 w150D6Samples0245 MeshSide.shared 20000000 w150D6Charge0245 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0245_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0245 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0245 b :=
  blockPrices_sound w150D6Charge0245_checked w150D6Charge0245_columns hb

theorem w150D6Charge0245_peak :
    packetPeaks w150D6Packet0245 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0245_checked w150D6Charge0245_columns (by decide)

def w150D6Charge0246 : Component → Lanes × Lanes
  | .rough => (⟨531529817444558020000000, 0⟩, ⟨531529941907188240000000, 0⟩)
  | .score .first => (⟨0, 4775594493505167414149976⟩, ⟨0, 4775593375255743133196598⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6378359302886258880000000⟩, ⟨0, 6378357809334696240000000⟩)
  | .residual .second => (⟨6378357809334696240000000, 0⟩, ⟨6378359302886258880000000, 0⟩)
  | .score .third => (⟨0, 2328512390269538082741288⟩, ⟨0, 2328511845026920982140074⟩)
  | .residual .third => (⟨2328511845026920982140074, 0⟩, ⟨2328512390269538082741288, 0⟩)
  | .score .fourth => (⟨2126121767968374069422694, 0⟩, ⟨2126122265819479923784728, 0⟩)
  | .residual .fourth => (⟨4252236041366322170577306, 0⟩, ⟨4252237037066778956215272, 0⟩)
  | .score .fifth => (⟨2561802089104716808615342, 0⟩, ⟨2561802688974405485717304, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0246_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0246 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0246_first hr
  · exact w150D6Samples0246_second hr
  · exact w150D6Samples0246_third hr
  · exact w150D6Samples0246_fourth hr
  · exact w150D6Samples0246_fifth hr

theorem w150D6Charge0246_checked :
    blockCheck w150D6Packet0246 w150D6Samples0246 MeshSide.shared 20000000 w150D6Charge0246 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0246_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0246 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0246 b :=
  blockPrices_sound w150D6Charge0246_checked w150D6Charge0246_columns hb

theorem w150D6Charge0246_peak :
    packetPeaks w150D6Packet0246 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0246_checked w150D6Charge0246_columns (by decide)

def w150D6Charge0247 : Component → Lanes × Lanes
  | .rough => (⟨401823328811691000000000, 0⟩, ⟨401823520052587520000000, 0⟩)
  | .score .first => (⟨0, 3610231594552526878683648⟩, ⟨0, 3610229876325762311250900⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4821882240631050240000000⟩, ⟨0, 4821879945740292000000000⟩)
  | .residual .second => (⟨4821879945740292000000000, 0⟩, ⟨4821882240631050240000000, 0⟩)
  | .score .third => (⟨0, 1743297679748469167544320⟩, ⟨0, 1743296850056341806006000⟩)
  | .residual .third => (⟨1743296850056341806006000, 0⟩, ⟨1743297679748469167544320, 0⟩)
  | .score .fourth => (⟨1477818806795382955207500, 0⟩, ⟨1477819510137805460774400, 0⟩)
  | .residual .fourth => (⟨3344061138944909044792500, 0⟩, ⟨3344062730493244779225600, 0⟩)
  | .score .fifth => (⟨1866713108361561866760600, 0⟩, ⟨1866713996791532929989632, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0247_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0247 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0247_first hr
  · exact w150D6Samples0247_second hr
  · exact w150D6Samples0247_third hr
  · exact w150D6Samples0247_fourth hr
  · exact w150D6Samples0247_fifth hr

theorem w150D6Charge0247_checked :
    blockCheck w150D6Packet0247 w150D6Samples0247 MeshSide.shared 20000000 w150D6Charge0247 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0247_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0247 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0247 b :=
  blockPrices_sound w150D6Charge0247_checked w150D6Charge0247_columns hb

theorem w150D6Charge0247_peak :
    packetPeaks w150D6Packet0247 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0247_checked w150D6Charge0247_columns (by decide)

def w150D6Charge0248 : Component → Lanes × Lanes
  | .rough => (⟨130913867935060760000000, 0⟩, ⟨130913888034204800000000, 0⟩)
  | .score .first => (⟨0, 1176211523618488326755520⟩, ⟨0, 1176211343035318812005124⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1570966656410457600000000⟩, ⟨0, 1570966415220729120000000⟩)
  | .residual .second => (⟨1570966415220729120000000, 0⟩, ⟨1570966656410457600000000, 0⟩)
  | .score .third => (⟨0, 562426786663419635419840⟩, ⟨0, 562426700314315145078308⟩)
  | .residual .third => (⟨562426700314315145078308, 0⟩, ⟨562426786663419635419840, 0⟩)
  | .score .fourth => (⟨439289377962332864343828, 0⟩, ⟨439289445406222668949440, 0⟩)
  | .residual .fourth => (⟨1131677037258396255656172, 0⟩, ⟨1131677211004234931050560, 0⟩)
  | .score .fifth => (⟨585386086462256644033436, 0⟩, ⟨585386176336304797993280, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0248_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0248 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0248_first hr
  · exact w150D6Samples0248_second hr
  · exact w150D6Samples0248_third hr
  · exact w150D6Samples0248_fourth hr
  · exact w150D6Samples0248_fifth hr

theorem w150D6Charge0248_checked :
    blockCheck w150D6Packet0248 w150D6Samples0248 MeshSide.shared 20000000 w150D6Charge0248 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0248_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0248 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0248 b :=
  blockPrices_sound w150D6Charge0248_checked w150D6Charge0248_columns hb

theorem w150D6Charge0248_peak :
    packetPeaks w150D6Packet0248 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0248_checked w150D6Charge0248_columns (by decide)

def w150D6Charge0249 : Component → Lanes × Lanes
  | .rough => (⟨9131984025054180000000, 0⟩, ⟨9131986940995420000000, 0⟩)
  | .score .first => (⟨0, 82047431596607576340858⟩, ⟨0, 82047405397983884206182⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 109583843291945040000000⟩, ⟨0, 109583808300650160000000⟩)
  | .residual .second => (⟨109583808300650160000000, 0⟩, ⟨109583843291945040000000, 0⟩)
  | .score .third => (⟨0, 38846108128145531964252⟩, ⟨0, 38846095724167138625508⟩)
  | .residual .third => (⟨38846095724167138625508, 0⟩, ⟨38846108128145531964252, 0⟩)
  | .score .fourth => (⟨27700395071788198758258, 0⟩, ⟨27700403916823859411502, 0⟩)
  | .residual .fourth => (⟨81883413228861961241742, 0⟩, ⟨81883439375121180588498, 0⟩)
  | .score .fifth => (⟨39244387207419876686208, 0⟩, ⟨39244399738577047207552, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0249_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0249 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0249_first hr
  · exact w150D6Samples0249_second hr
  · exact w150D6Samples0249_third hr
  · exact w150D6Samples0249_fourth hr
  · exact w150D6Samples0249_fifth hr

theorem w150D6Charge0249_checked :
    blockCheck w150D6Packet0249 w150D6Samples0249 MeshSide.shared 20000000 w150D6Charge0249 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0249_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0249 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0249 b :=
  blockPrices_sound w150D6Charge0249_checked w150D6Charge0249_columns hb

theorem w150D6Charge0249_peak :
    packetPeaks w150D6Packet0249 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0249_checked w150D6Charge0249_columns (by decide)

def w150D6Charge0250 : Component → Lanes × Lanes
  | .rough => (⟨331116792536741600000000, 0⟩, ⟨331117051114562560000000, 0⟩)
  | .score .first => (⟨0, 2982602034861786716568064⟩, ⟨0, 2982599705671150446421040⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3973404613374750720000000⟩, ⟨0, 3973401510440899200000000⟩)
  | .residual .second => (⟨3973401510440899200000000, 0⟩, ⟨3973404613374750720000000, 0⟩)
  | .score .third => (⟨0, 1604645645530361601013248⟩, ⟨0, 1604644392421308359795280⟩)
  | .residual .third => (⟨1604644392421308359795280, 0⟩, ⟨1604645645530361601013248, 0⟩)
  | .score .fourth => (⟨1416445620569803823502000, 0⟩, ⟨1416446726709481214323200, 0⟩)
  | .residual .fourth => (⟨2556955889871095376498000, 0⟩, ⟨2556957886665269505676800, 0⟩)
  | .score .fifth => (⟨1712233840703479271141680, 0⟩, ⟨1712235177831965299071488, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0250_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0250 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0250_first hr
  · exact w150D6Samples0250_second hr
  · exact w150D6Samples0250_third hr
  · exact w150D6Samples0250_fourth hr
  · exact w150D6Samples0250_fifth hr

theorem w150D6Charge0250_checked :
    blockCheck w150D6Packet0250 w150D6Samples0250 MeshSide.shared 20000000 w150D6Charge0250 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0250_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0250 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0250 b :=
  blockPrices_sound w150D6Charge0250_checked w150D6Charge0250_columns hb

theorem w150D6Charge0250_peak :
    packetPeaks w150D6Packet0250 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0250_checked w150D6Charge0250_columns (by decide)

def w150D6Charge0251 : Component → Lanes × Lanes
  | .rough => (⟨225308480336253140000000, 0⟩, ⟨225308696330881420000000, 0⟩)
  | .score .first => (⟨0, 2029512445482721941201598⟩, ⟨0, 2029510499868578366793266⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2703704355970577040000000⟩, ⟨0, 2703701764035037680000000⟩)
  | .residual .second => (⟨2703701764035037680000000, 0⟩, ⟨2703704355970577040000000, 0⟩)
  | .score .third => (⟨0, 1101413901517838571701720⟩, ⟨0, 1101412845635442042283240⟩)
  | .residual .third => (⟨1101412845635442042283240, 0⟩, ⟨1101413901517838571701720, 0⟩)
  | .score .fourth => (⟨1036420068496622024389758, 0⟩, ⟨1036421062072927287142674, 0⟩)
  | .residual .fourth => (⟨1667281695538415655610242, 0⟩, ⟨1667283293897649752857326, 0⟩)
  | .score .fifth => (⟨1204309381075470094045492, 0⟩, ⟨1204310535600842202988076, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0251_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0251 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0251_first hr
  · exact w150D6Samples0251_second hr
  · exact w150D6Samples0251_third hr
  · exact w150D6Samples0251_fourth hr
  · exact w150D6Samples0251_fifth hr

theorem w150D6Charge0251_checked :
    blockCheck w150D6Packet0251 w150D6Samples0251 MeshSide.shared 20000000 w150D6Charge0251 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0251_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0251 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0251 b :=
  blockPrices_sound w150D6Charge0251_checked w150D6Charge0251_columns hb

theorem w150D6Charge0251_peak :
    packetPeaks w150D6Packet0251 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0251_checked w150D6Charge0251_columns (by decide)

def w150D6Charge0252 : Component → Lanes × Lanes
  | .rough => (⟨96150313432346840000000, 0⟩, ⟨96150407952203680000000, 0⟩)
  | .score .first => (⟨0, 866093731644800436504592⟩, ⟨0, 866092880238578990392796⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1153804895426444160000000⟩, ⟨0, 1153803761188162080000000⟩)
  | .residual .second => (⟨1153803761188162080000000, 0⟩, ⟨1153804895426444160000000, 0⟩)
  | .score .third => (⟨0, 461892194931438419490208⟩, ⟨0, 461891740872167426742104⟩)
  | .residual .third => (⟨461891740872167426742104, 0⟩, ⟨461892194931438419490208, 0⟩)
  | .score .fourth => (⟨380328362645547896134452, 0⟩, ⟨380328736524541174121904, 0⟩)
  | .residual .fourth => (⟨773475398542614183865548, 0⟩, ⟨773476158901902985878096, 0⟩)
  | .score .fifth => (⟨480464731546702822906912, 0⟩, ⟨480465203864015385981824, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0252_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0252 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0252_first hr
  · exact w150D6Samples0252_second hr
  · exact w150D6Samples0252_third hr
  · exact w150D6Samples0252_fourth hr
  · exact w150D6Samples0252_fifth hr

theorem w150D6Charge0252_checked :
    blockCheck w150D6Packet0252 w150D6Samples0252 MeshSide.shared 20000000 w150D6Charge0252 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0252_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0252 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0252 b :=
  blockPrices_sound w150D6Charge0252_checked w150D6Charge0252_columns hb

theorem w150D6Charge0252_peak :
    packetPeaks w150D6Packet0252 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0252_checked w150D6Charge0252_columns (by decide)

def w150D6Charge0253 : Component → Lanes × Lanes
  | .rough => (⟨2587804264017000000000, 0⟩, ⟨2587806960454340000000, 0⟩)
  | .score .first => (⟨0, 23310180735482981009546⟩, ⟨0, 23310156446792712447300⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 31053683525452080000000⟩, ⟨0, 31053651168204000000000⟩)
  | .residual .second => (⟨31053651168204000000000, 0⟩, ⟨31053683525452080000000, 0⟩)
  | .score .third => (⟨0, 12321953859121943401186⟩, ⟨0, 12321941019919871829300⟩)
  | .residual .third => (⟨12321941019919871829300, 0⟩, ⟨12321953859121943401186, 0⟩)
  | .score .fourth => (⟨9402367827795425147700, 0⟩, ⟨9402377624863946832354, 0⟩)
  | .residual .fourth => (⟨21651283340408574852300, 0⟩, ⟨21651305900588133167646, 0⟩)
  | .score .fifth => (⟨12480841000265013287100, 0⟩, ⟨12480854005037505421942, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0253_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0253 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0253_first hr
  · exact w150D6Samples0253_second hr
  · exact w150D6Samples0253_third hr
  · exact w150D6Samples0253_fourth hr
  · exact w150D6Samples0253_fifth hr

theorem w150D6Charge0253_checked :
    blockCheck w150D6Packet0253 w150D6Samples0253 MeshSide.shared 20000000 w150D6Charge0253 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0253_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0253 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0253 b :=
  blockPrices_sound w150D6Charge0253_checked w150D6Charge0253_columns hb

theorem w150D6Charge0253_peak :
    packetPeaks w150D6Packet0253 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0253_checked w150D6Charge0253_columns (by decide)

def w150D6Charge0254 : Component → Lanes × Lanes
  | .rough => (⟨295407388132222160000000, 0⟩, ⟨295407676799789480000000, 0⟩)
  | .score .first => (⟨0, 2654125691588156877818652⟩, ⟨0, 2654123098019787049956984⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3544892121597473760000000⟩, ⟨0, 3544888657586665920000000⟩)
  | .residual .second => (⟨3544888657586665920000000, 0⟩, ⟨3544892121597473760000000, 0⟩)
  | .score .third => (⟨0, 1281616161934875466137680⟩, ⟨0, 1281614909560449345606560⟩)
  | .residual .third => (⟨1281614909560449345606560, 0⟩, ⟨1281616161934875466137680, 0⟩)
  | .score .fourth => (⟨1086444122443394346160200, 0⟩, ⟨1086445184099921753228100, 0⟩)
  | .residual .fourth => (⟨2458444535143271573839800, 0⟩, ⟨2458446937497552006771900, 0⟩)
  | .score .fifth => (⟨1372346511995812939162256, 0⟩, ⟨1372347853031768886898568, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0254_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0254 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0254_first hr
  · exact w150D6Samples0254_second hr
  · exact w150D6Samples0254_third hr
  · exact w150D6Samples0254_fourth hr
  · exact w150D6Samples0254_fifth hr

theorem w150D6Charge0254_checked :
    blockCheck w150D6Packet0254 w150D6Samples0254 MeshSide.shared 20000000 w150D6Charge0254 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0254_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0254 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0254 b :=
  blockPrices_sound w150D6Charge0254_checked w150D6Charge0254_columns hb

theorem w150D6Charge0254_peak :
    packetPeaks w150D6Packet0254 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0254_checked w150D6Charge0254_columns (by decide)

def w150D6Charge0255 : Component → Lanes × Lanes
  | .rough => (⟨396077199865192580000000, 0⟩, ⟨396077605282322040000000, 0⟩)
  | .score .first => (⟨0, 3558606734363895718792596⟩, ⟨0, 3558603091845086571600342⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4752931263387864480000000⟩, ⟨0, 4752926398382310960000000⟩)
  | .residual .second => (⟨4752926398382310960000000, 0⟩, ⟨4752931263387864480000000, 0⟩)
  | .score .third => (⟨0, 1735126356379777467762348⟩, ⟨0, 1735124580339079199899146⟩)
  | .residual .third => (⟨1735124580339079199899146, 0⟩, ⟨1735126356379777467762348, 0⟩)
  | .score .fourth => (⟨1584310661023609686405126, 0⟩, ⟨1584312282694032986913588, 0⟩)
  | .residual .fourth => (⟨3168615737358701273594874, 0⟩, ⟨3168618980693831493086412, 0⟩)
  | .score .fifth => (⟨1908964210022391764915918, 0⟩, ⟨1908966164002046571013284, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0255_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0255 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0255_first hr
  · exact w150D6Samples0255_second hr
  · exact w150D6Samples0255_third hr
  · exact w150D6Samples0255_fourth hr
  · exact w150D6Samples0255_fifth hr

theorem w150D6Charge0255_checked :
    blockCheck w150D6Packet0255 w150D6Samples0255 MeshSide.shared 20000000 w150D6Charge0255 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0255_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0255 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0255 b :=
  blockPrices_sound w150D6Charge0255_checked w150D6Charge0255_columns hb

theorem w150D6Charge0255_peak :
    packetPeaks w150D6Packet0255 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0255_checked w150D6Charge0255_columns (by decide)

def w150D6Charge0256 : Component → Lanes × Lanes
  | .rough => (⟨92225071403417200000000, 0⟩, ⟨92225092010145340000000, 0⟩)
  | .score .first => (⟨0, 828607396953682823656266⟩, ⟨0, 828607211810063103122280⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1106701104121744080000000⟩, ⟨0, 1106700856841006400000000⟩)
  | .residual .second => (⟨1106700856841006400000000, 0⟩, ⟨1106701104121744080000000, 0⟩)
  | .score .third => (⟨0, 396213594507649586647322⟩, ⟨0, 396213505977883452142760⟩)
  | .residual .third => (⟨396213505977883452142760, 0⟩, ⟨396213594507649586647322, 0⟩)
  | .score .fourth => (⟨309466788265972040657160, 0⟩, ⟨309466857413090900134002, 0⟩)
  | .residual .fourth => (⟨797234068575034359342840, 0⟩, ⟨797234246708653179865998, 0⟩)
  | .score .fifth => (⟨412387736105457673160920, 0⟩, ⟨412387828249186454056774, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0256_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0256 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0256_first hr
  · exact w150D6Samples0256_second hr
  · exact w150D6Samples0256_third hr
  · exact w150D6Samples0256_fourth hr
  · exact w150D6Samples0256_fifth hr

theorem w150D6Charge0256_checked :
    blockCheck w150D6Packet0256 w150D6Samples0256 MeshSide.shared 20000000 w150D6Charge0256 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0256_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0256 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0256 b :=
  blockPrices_sound w150D6Charge0256_checked w150D6Charge0256_columns hb

theorem w150D6Charge0256_peak :
    packetPeaks w150D6Packet0256 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0256_checked w150D6Charge0256_columns (by decide)

def w150D6ChargePage016 : Component → Lanes × Lanes
  | .rough => (⟨3115176856142081760000000, 0⟩, ⟨3115178679530138940000000, 0⟩)
  | .score .first => (⟨0, 27847294906461668744817102⟩, ⟨0, 27847278562316824307995488⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 37382144154361667280000000⟩, ⟨0, 37382122273704981120000000⟩)
  | .residual .second => (⟨37382122273704981120000000, 0⟩, ⟨37382144154361667280000000, 0⟩)
  | .score .third => (⟨0, 13818103861408369219310334⟩, ⟨0, 13818095655314133879986968⟩)
  | .residual .third => (⟨13818095655314133879986968, 0⟩, ⟨13818103861408369219310334, 0⟩)
  | .score .fourth => (⟨12518863936327048042984862, 0⟩, ⟨12518871328147409896619326, 0⟩)
  | .residual .fourth => (⟨24863258337377933077015138, 0⟩, ⟨24863272826214257383380674, 0⟩)
  | .score .fifth => (⟨14837379700119660261372064, 0⟩, ⟨14837388543610050594640374, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage016_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page016.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage016 b := by
  have h1 := w150D6Charge0241_price hb
  have h2 := w150D6Charge0242_price hb
  have h3 := w150D6Charge0243_price hb
  have h4 := w150D6Charge0244_price hb
  have h5 := w150D6Charge0245_price hb
  have h6 := w150D6Charge0246_price hb
  have h7 := w150D6Charge0247_price hb
  have h8 := w150D6Charge0248_price hb
  have h9 := w150D6Charge0249_price hb
  have h10 := w150D6Charge0250_price hb
  have h11 := w150D6Charge0251_price hb
  have h12 := w150D6Charge0252_price hb
  have h13 := w150D6Charge0253_price hb
  have h14 := w150D6Charge0254_price hb
  have h15 := w150D6Charge0255_price hb
  have h16 := w150D6Charge0256_price hb
  simp only [w150D6Page016, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage016_peak :
    packetPeaks (w150D6Page016.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page016, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0241_peak, w150D6Charge0242_peak, w150D6Charge0243_peak, w150D6Charge0244_peak, w150D6Charge0245_peak, w150D6Charge0246_peak, w150D6Charge0247_peak, w150D6Charge0248_peak, w150D6Charge0249_peak, w150D6Charge0250_peak, w150D6Charge0251_peak, w150D6Charge0252_peak, w150D6Charge0253_peak, w150D6Charge0254_peak, w150D6Charge0255_peak, w150D6Charge0256_peak]


end Goldbach.DS7.Finite
