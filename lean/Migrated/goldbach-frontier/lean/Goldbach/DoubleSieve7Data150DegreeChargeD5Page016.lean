import Goldbach.DoubleSieve7Data150DegreeD5Page016
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0048
import Goldbach.DoubleSieve7Data150SamplesD5Part0049
import Goldbach.DoubleSieve7Data150SamplesD5Part0050
import Goldbach.DoubleSieve7Data150SamplesD5Part0051
import Goldbach.DoubleSieve7Data150SamplesD5Part0052

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0241 : Component → Lanes × Lanes
  | .rough => (⟨194752738843685340000000, 0⟩, ⟨194752771525039640000000, 0⟩)
  | .score .first => (⟨91062314106851824865720, 216362220882764784⟩, ⟨91062440747245716837172, 216362205803885736⟩)
  | .residual .first => (⟨91062314106851824865720, 0⟩, ⟨91062440747245716837172, 0⟩)
  | .score .second => (⟨89595584177439472000000, 0⟩, ⟨89595708894294384000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨94508297592063297937880, 234392405956328516⟩, ⟨94508429029258545411230, 234392389620876214⟩)
  | .residual .third => (⟨234392389620876214, 0⟩, ⟨234392405956328516, 0⟩)
  | .score .fourth => (⟨156261833483035035873040, 85742110749226046130240⟩, ⟨156261844373353324849760, 85741991396563757625920⟩)
  | .residual .fourth => (⟨85741991396563757625920, 0⟩, ⟨85742110749226046130240, 0⟩)
  | .score .fifth => (⟨275645783124202399592212, 0⟩, ⟨275645821555476680911156, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0241_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0241 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0241_first hr
  · exact w150D5Samples0241_second hr
  · exact w150D5Samples0241_third hr
  · exact w150D5Samples0241_fourth hr
  · exact w150D5Samples0241_fifth hr

theorem w150D5Charge0241_checked :
    blockCheck w150D5Packet0241 w150D5Samples0241 MeshSide.shared 20000000 w150D5Charge0241 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0241_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0241 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0241 b :=
  blockPrices_sound w150D5Charge0241_checked w150D5Charge0241_columns hb

theorem w150D5Charge0241_peak :
    packetPeaks w150D5Packet0241 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0241_checked w150D5Charge0241_columns (by decide)

def w150D5Charge0242 : Component → Lanes × Lanes
  | .rough => (⟨202724267661875440000000, 0⟩, ⟨202724384243532140000000, 0⟩)
  | .score .first => (⟨90207685206599510156040, 7749654380290848⟩, ⟨90207738801963403892144, 7749653882137440⟩)
  | .residual .first => (⟨90207685206599510156040, 0⟩, ⟨90207738801963403892144, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 186430400237873492771526⟩, ⟨0, 186430289473495345298858⟩)
  | .residual .third => (⟨276637974680094855454898, 0⟩, ⟨276638139039836896663670, 0⟩)
  | .score .fourth => (⟨629384003961730282104504, 0⟩, ⟨629384368884650886707974, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨339655773014590237957670, 0⟩, ⟨339655972236561758548740, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0242_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0242 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0242_first hr
  · exact w150D5Samples0242_second hr
  · exact w150D5Samples0242_third hr
  · exact w150D5Samples0242_fourth hr
  · exact w150D5Samples0242_fifth hr

theorem w150D5Charge0242_checked :
    blockCheck w150D5Packet0242 w150D5Samples0242 MeshSide.shared 20000000 w150D5Charge0242 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0242_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0242 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0242 b :=
  blockPrices_sound w150D5Charge0242_checked w150D5Charge0242_columns hb

theorem w150D5Charge0242_peak :
    packetPeaks w150D5Packet0242 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0242_checked w150D5Charge0242_columns (by decide)

def w150D5Charge0243 : Component → Lanes × Lanes
  | .rough => (⟨529825450482531060000000, 0⟩, ⟨529825787617525500000000, 0⟩)
  | .score .first => (⟨226527614218128032446040, 243141924592153368⟩, ⟨226527727350092500814160, 243141716126044464⟩)
  | .residual .first => (⟨226527614218128032446040, 0⟩, ⟨226527727350092500814160, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 468159121627085491114332⟩, ⟨0, 468158887820001381225954⟩)
  | .residual .third => (⟨694686502038129413671994, 0⟩, ⟨694686848977177991928492, 0⟩)
  | .score .fourth => (⟨622283444495436599544798, 0⟩, ⟨622283837476423104709158, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1248037204732681217343034, 0⟩, ⟨1248037876435914420797196, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0243_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0243 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0243_first hr
  · exact w150D5Samples0243_second hr
  · exact w150D5Samples0243_third hr
  · exact w150D5Samples0243_fourth hr
  · exact w150D5Samples0243_fifth hr

theorem w150D5Charge0243_checked :
    blockCheck w150D5Packet0243 w150D5Samples0243 MeshSide.shared 20000000 w150D5Charge0243 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0243_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0243 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0243 b :=
  blockPrices_sound w150D5Charge0243_checked w150D5Charge0243_columns hb

theorem w150D5Charge0243_peak :
    packetPeaks w150D5Packet0243 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0243_checked w150D5Charge0243_columns (by decide)

def w150D5Charge0244 : Component → Lanes × Lanes
  | .rough => (⟨4139928770880110300000000, 0⟩, ⟨4139929852127843900000000, 0⟩)
  | .score .first => (⟨2137906145014656677208840, 0⟩, ⟨2137906841863516259718440, 0⟩)
  | .residual .first => (⟨2137906145014656677208840, 0⟩, ⟨2137906841863516259718440, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 4418360582256850562437550⟩, ⟨0, 4418359142097383823628750⟩)
  | .residual .third => (⟨6556265287112040500837590, 0⟩, ⟨6556267424120366822155990, 0⟩)
  | .score .fourth => (⟨7859131415874087240354940, 0⟩, ⟨7859133548497037238625700, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨10078729792053675074115860, 0⟩, ⟨10078732801152185766675940, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0244_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0244 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0244_first hr
  · exact w150D5Samples0244_second hr
  · exact w150D5Samples0244_third hr
  · exact w150D5Samples0244_fourth hr
  · exact w150D5Samples0244_fifth hr

theorem w150D5Charge0244_checked :
    blockCheck w150D5Packet0244 w150D5Samples0244 MeshSide.shared 20000000 w150D5Charge0244 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0244_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0244 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0244 b :=
  blockPrices_sound w150D5Charge0244_checked w150D5Charge0244_columns hb

theorem w150D5Charge0244_peak :
    packetPeaks w150D5Packet0244 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0244_checked w150D5Charge0244_columns (by decide)

def w150D5Charge0245 : Component → Lanes × Lanes
  | .rough => (⟨3848080024005798980000000, 0⟩, ⟨3848084949986393940000000, 0⟩)
  | .score .first => (⟨844211599072215520013280, 303686502350442944⟩, ⟨844212700192101363985960, 303686255266649888⟩)
  | .residual .first => (⟨844211599072215520013280, 0⟩, ⟨844212700192101363985960, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 1744724048149079352121526⟩, ⟨0, 1744721772478227431137252⟩)
  | .residual .third => (⟨2588933371550442951150532, 0⟩, ⟨2588936748341180716107486, 0⟩)
  | .score .fourth => (⟨6619397406205519608943094, 0⟩, ⟨6619405903399456850355672, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨6271498384572803777988726, 0⟩, ⟨6271506462269873964258008, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0245_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0245 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0245_first hr
  · exact w150D5Samples0245_second hr
  · exact w150D5Samples0245_third hr
  · exact w150D5Samples0245_fourth hr
  · exact w150D5Samples0245_fifth hr

theorem w150D5Charge0245_checked :
    blockCheck w150D5Packet0245 w150D5Samples0245 MeshSide.shared 20000000 w150D5Charge0245 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0245_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0245 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0245 b :=
  blockPrices_sound w150D5Charge0245_checked w150D5Charge0245_columns hb

theorem w150D5Charge0245_peak :
    packetPeaks w150D5Packet0245 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0245_checked w150D5Charge0245_columns (by decide)

def w150D5Charge0246 : Component → Lanes × Lanes
  | .rough => (⟨1147027382906147820000000, 0⟩, ⟨1147028406194404400000000, 0⟩)
  | .score .first => (⟨0, 1376434087433285280⟩, ⟨0, 1376432859487377384⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 1261731246813844840⟩, ⟨0, 1261730121196762602⟩)
  | .residual .third => (⟨1261730121196762602, 0⟩, ⟨1261731246813844840, 0⟩)
  | .score .fourth => (⟨305875842253031498708106, 0⟩, ⟨305876115131571290860520, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1260209965806197084294154, 0⟩, ⟨1260211090067115395848680, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0246_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0246 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0246_first hr
  · exact w150D5Samples0246_second hr
  · exact w150D5Samples0246_third hr
  · exact w150D5Samples0246_fourth hr
  · exact w150D5Samples0246_fifth hr

theorem w150D5Charge0246_checked :
    blockCheck w150D5Packet0246 w150D5Samples0246 MeshSide.shared 20000000 w150D5Charge0246 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0246_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0246 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0246 b :=
  blockPrices_sound w150D5Charge0246_checked w150D5Charge0246_columns hb

theorem w150D5Charge0246_peak :
    packetPeaks w150D5Packet0246 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0246_checked w150D5Charge0246_columns (by decide)

def w150D5Charge0247 : Component → Lanes × Lanes
  | .rough => (⟨8012225112961474760000000, 0⟩, ⟨8012232025173341940000000, 0⟩)
  | .score .first => (⟨13496161602424960792020, 9612104588869680744⟩, ⟨13496165485949950454580, 9612096294956063616⟩)
  | .residual .first => (⟨13496161602424960792020, 0⟩, ⟨13496165485949950454580, 0⟩)
  | .score .second => (⟨13298176421481496000000, 0⟩, ⟨13298180248036184000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨14007630272806637252456, 8811095873130540682⟩, ⟨14007634303506906922024, 8811088270376391648⟩)
  | .residual .third => (⟨8811088270376391648, 0⟩, ⟨8811095873130540682, 0⟩)
  | .score .fourth => (⟨2136034482010193382642144, 14013132672065913495844⟩, ⟨2136036325113397237954346, 14013128639783486900036⟩)
  | .residual .fourth => (⟨14013128639783486900036, 0⟩, ⟨14013132672065913495844, 0⟩)
  | .score .fifth => (⟨8801917453770393484500572, 0⟩, ⟨8801925047780388842926918, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0247_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0247 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0247_first hr
  · exact w150D5Samples0247_second hr
  · exact w150D5Samples0247_third hr
  · exact w150D5Samples0247_fourth hr
  · exact w150D5Samples0247_fifth hr

theorem w150D5Charge0247_checked :
    blockCheck w150D5Packet0247 w150D5Samples0247 MeshSide.shared 20000000 w150D5Charge0247 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0247_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0247 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0247 b :=
  blockPrices_sound w150D5Charge0247_checked w150D5Charge0247_columns hb

theorem w150D5Charge0247_peak :
    packetPeaks w150D5Packet0247 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0247_checked w150D5Charge0247_columns (by decide)

def w150D5Charge0248 : Component → Lanes × Lanes
  | .rough => (⟨1625299032286050340000000, 0⟩, ⟨1625299173555408720000000, 0⟩)
  | .score .first => (⟨14969132661651600808698, 1947506064841683192⟩, ⟨14969149991582778356758, 1947505898623286832⟩)
  | .residual .first => (⟨14969132661651600808698, 0⟩, ⟨14969149991582778356758, 0⟩)
  | .score .second => (⟨14740190619863476000000, 0⟩, ⟨14740207694837572000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨15536063456599961816966, 1785213892771542926⟩, ⟨15536081443261357360672, 1785213740404679596⟩)
  | .residual .third => (⟨1785213740404679596, 0⟩, ⟨1785213892771542926, 0⟩)
  | .score .fourth => (⟨432781739354870199918188, 15532688096333263790102⟩, ⟨432781776292517854957678, 15532670103354306035966⟩)
  | .residual .fourth => (⟨15532670103354306035966, 0⟩, ⟨15532688096333263790102, 0⟩)
  | .score .fifth => (⟨1784664510417118471919300, 0⟩, ⟨1784664664455726475449396, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0248_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0248 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0248_first hr
  · exact w150D5Samples0248_second hr
  · exact w150D5Samples0248_third hr
  · exact w150D5Samples0248_fourth hr
  · exact w150D5Samples0248_fifth hr

theorem w150D5Charge0248_checked :
    blockCheck w150D5Packet0248 w150D5Samples0248 MeshSide.shared 20000000 w150D5Charge0248 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0248_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0248 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0248 b :=
  blockPrices_sound w150D5Charge0248_checked w150D5Charge0248_columns hb

theorem w150D5Charge0248_peak :
    packetPeaks w150D5Packet0248 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0248_checked w150D5Charge0248_columns (by decide)

def w150D5Charge0249 : Component → Lanes × Lanes
  | .rough => (⟨7257864086300930500000000, 0⟩, ⟨7257869401664195740000000, 0⟩)
  | .score .first => (⟨2475971225825111818474200, 0⟩, ⟨2475973294645466437980528, 0⟩)
  | .residual .first => (⟨2475971225825111818474200, 0⟩, ⟨2475973294645466437980528, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 5117047670276510144867038⟩, ⟨0, 5117043394687951211489350⟩)
  | .residual .third => (⟨7593014620513063029963550, 0⟩, ⟨7593020964921976582847566, 0⟩)
  | .score .fourth => (⟨17839726071261257704480950, 0⟩, ⟨17839739579249742511174746, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨10352955775355954288572300, 0⟩, ⟨10352963993754204860898934, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0249_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0249 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0249_first hr
  · exact w150D5Samples0249_second hr
  · exact w150D5Samples0249_third hr
  · exact w150D5Samples0249_fourth hr
  · exact w150D5Samples0249_fifth hr

theorem w150D5Charge0249_checked :
    blockCheck w150D5Packet0249 w150D5Samples0249 MeshSide.shared 20000000 w150D5Charge0249 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0249_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0249 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0249 b :=
  blockPrices_sound w150D5Charge0249_checked w150D5Charge0249_columns hb

theorem w150D5Charge0249_peak :
    packetPeaks w150D5Packet0249 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0249_checked w150D5Charge0249_columns (by decide)

def w150D5Charge0250 : Component → Lanes × Lanes
  | .rough => (⟨3159554540689696780000000, 0⟩, ⟨3159555502108024580000000, 0⟩)
  | .score .first => (⟨0, 4641019726421387792⟩, ⟨0, 4641018226818350232⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 4937463209658514470⟩, ⟨0, 4937461616735812350⟩)
  | .residual .third => (⟨4937461616735812350, 0⟩, ⟨4937463209658514470, 0⟩)
  | .score .fourth => (⟨4490926200611916614225600, 0⟩, ⟨4490927862610137726409870, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1951747098403300538821436, 0⟩, ⟨1951747666135752507378166, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0250_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0250 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0250_first hr
  · exact w150D5Samples0250_second hr
  · exact w150D5Samples0250_third hr
  · exact w150D5Samples0250_fourth hr
  · exact w150D5Samples0250_fifth hr

theorem w150D5Charge0250_checked :
    blockCheck w150D5Packet0250 w150D5Samples0250 MeshSide.shared 20000000 w150D5Charge0250 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0250_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0250 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0250 b :=
  blockPrices_sound w150D5Charge0250_checked w150D5Charge0250_columns hb

theorem w150D5Charge0250_peak :
    packetPeaks w150D5Packet0250 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0250_checked w150D5Charge0250_columns (by decide)

def w150D5Charge0251 : Component → Lanes × Lanes
  | .rough => (⟨29180701932918719060000000, 0⟩, ⟨29180740878711352600000000, 0⟩)
  | .score .first => (⟨18042653146960705350559400, 3998997056812872128⟩, ⟨18042679906712244889291080, 3998996679015681216⟩)
  | .residual .first => (⟨18042653146960705350559400, 0⟩, ⟨18042679906712244889291080, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 37288327659852555569128174⟩, ⟨0, 37288272356190397507578288⟩)
  | .residual .third => (⟨55330925503151102858137688, 0⟩, ⟨55331007566564800458419254, 0⟩)
  | .score .fourth => (⟨57928422884414893709680114, 0⟩, ⟨57928505587772418932046464, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨61995997726870120966137056, 448285171279792742⟩, ⟨61996087174612000177816384, 448285124854483392⟩)
  | .residual .fifth => (⟨1665059035173795456, 0⟩, ⟨1665059207610658756, 0⟩)

private theorem w150D5Charge0251_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0251 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0251_first hr
  · exact w150D5Samples0251_second hr
  · exact w150D5Samples0251_third hr
  · exact w150D5Samples0251_fourth hr
  · exact w150D5Samples0251_fifth hr

theorem w150D5Charge0251_checked :
    blockCheck w150D5Packet0251 w150D5Samples0251 MeshSide.shared 20000000 w150D5Charge0251 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0251_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0251 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0251 b :=
  blockPrices_sound w150D5Charge0251_checked w150D5Charge0251_columns hb

theorem w150D5Charge0251_peak :
    packetPeaks w150D5Packet0251 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0251_checked w150D5Charge0251_columns (by decide)

def w150D5Charge0252 : Component → Lanes × Lanes
  | .rough => (⟨70786578816640463580000000, 0⟩, ⟨70786716572173306460000000, 0⟩)
  | .score .first => (⟨16337568643275394349713688, 37398391994919668000⟩, ⟨16337602416376446304442368, 37398328281086141984⟩)
  | .residual .first => (⟨16337568643275394349713688, 0⟩, ⟨16337602416376446304442368, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 33764626184020671268460158⟩, ⟨0, 33764556385777530007386234⟩)
  | .residual .third => (⟨50102125029052924357099922, 0⟩, ⟨50102228600397117572902526, 0⟩)
  | .score .fourth => (⟨132137714270236860422828226, 0⟩, ⟨132137973706223069659381532, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨73310991620963661990531432, 0⟩, ⟨73311139525498555099379174, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0252_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0252 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0252_first hr
  · exact w150D5Samples0252_second hr
  · exact w150D5Samples0252_third hr
  · exact w150D5Samples0252_fourth hr
  · exact w150D5Samples0252_fifth hr

theorem w150D5Charge0252_checked :
    blockCheck w150D5Packet0252 w150D5Samples0252 MeshSide.shared 20000000 w150D5Charge0252 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0252_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0252 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0252 b :=
  blockPrices_sound w150D5Charge0252_checked w150D5Charge0252_columns hb

theorem w150D5Charge0252_peak :
    packetPeaks w150D5Packet0252 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0252_checked w150D5Charge0252_columns (by decide)

def w150D5Charge0253 : Component → Lanes × Lanes
  | .rough => (⟨51570268144484183400000000, 0⟩, ⟨51570326536460890940000000, 0⟩)
  | .score .first => (⟨0, 61884391843753069128⟩, ⟨0, 61884321773381020080⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 51570326536460890940⟩, ⟨0, 51570268144484183400⟩)
  | .residual .third => (⟨51570268144484183400, 0⟩, ⟨51570326536460890940, 0⟩)
  | .score .fourth => (⟨20628200084276333431530120, 0⟩, ⟨20628223441172122005603692, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨21917369118432592393418340, 0⟩, ⟨21917393935028532295589094, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0253_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0253 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0253_first hr
  · exact w150D5Samples0253_second hr
  · exact w150D5Samples0253_third hr
  · exact w150D5Samples0253_fourth hr
  · exact w150D5Samples0253_fifth hr

theorem w150D5Charge0253_checked :
    blockCheck w150D5Packet0253 w150D5Samples0253 MeshSide.shared 20000000 w150D5Charge0253 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0253_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0253 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0253 b :=
  blockPrices_sound w150D5Charge0253_checked w150D5Charge0253_columns hb

theorem w150D5Charge0253_peak :
    packetPeaks w150D5Packet0253 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0253_checked w150D5Charge0253_columns (by decide)

def w150D5Charge0254 : Component → Lanes × Lanes
  | .rough => (⟨79752576263399836200000000, 0⟩, ⟨79752667532664207660000000, 0⟩)
  | .score .first => (⟨16793362806779400366288160, 47960762071553452568⟩, ⟨16793387950854938240580792, 47960722099047778608⟩)
  | .residual .first => (⟨16793362806779400366288160, 0⟩, ⟨16793387950854938240580792, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 34706605682350168973595186⟩, ⟨0, 34706553717582323899594292⟩)
  | .residual .third => (⟨51499916524361724265882452, 0⟩, ⟨51499993633205107214175978, 0⟩)
  | .score .fourth => (⟨182681345280440183513235532, 0⟩, ⟨182681573287362905120572452, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨67623436502930612521386612, 0⟩, ⟨67623527290165420502523678, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0254_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0254 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0254_first hr
  · exact w150D5Samples0254_second hr
  · exact w150D5Samples0254_third hr
  · exact w150D5Samples0254_fourth hr
  · exact w150D5Samples0254_fifth hr

theorem w150D5Charge0254_checked :
    blockCheck w150D5Packet0254 w150D5Samples0254 MeshSide.shared 20000000 w150D5Charge0254 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0254_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0254 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0254 b :=
  blockPrices_sound w150D5Charge0254_checked w150D5Charge0254_columns hb

theorem w150D5Charge0254_peak :
    packetPeaks w150D5Packet0254 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0254_checked w150D5Charge0254_columns (by decide)

def w150D5Charge0255 : Component → Lanes × Lanes
  | .rough => (⟨11005092859104254660000000, 0⟩, ⟨11005094479964500440000000, 0⟩)
  | .score .first => (⟨0, 1830507072026081646456⟩, ⟨0, 1830507033053379961728⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨194272864633849913362548, 13763762216931415042⟩, ⟨194272868553307595435770, 13763760036933168274⟩)
  | .residual .third => (⟨13763760036933168274, 0⟩, ⟨13763762216931415042, 0⟩)
  | .score .fourth => (⟨14554353781148228873772790, 214002787356221127376742⟩, ⟨14554356582933407581427442, 214002783038712037338892⟩)
  | .residual .fourth => (⟨214002783038712037338892, 0⟩, ⟨214002787356221127376742, 0⟩)
  | .score .fifth => (⟨3204287476682398343709564, 0⟩, ⟨3204287867668236852463646, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0255_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0255 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0255_first hr
  · exact w150D5Samples0255_second hr
  · exact w150D5Samples0255_third hr
  · exact w150D5Samples0255_fourth hr
  · exact w150D5Samples0255_fifth hr

theorem w150D5Charge0255_checked :
    blockCheck w150D5Packet0255 w150D5Samples0255 MeshSide.shared 20000000 w150D5Charge0255 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0255_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0255 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0255 b :=
  blockPrices_sound w150D5Charge0255_checked w150D5Charge0255_columns hb

theorem w150D5Charge0255_peak :
    packetPeaks w150D5Packet0255 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0255_checked w150D5Charge0255_columns (by decide)

def w150D5Charge0256 : Component → Lanes × Lanes
  | .rough => (⟨105804354498250760000000, 0⟩, ⟨105804365272789860000000, 0⟩)
  | .score .first => (⟨44980386447233235593656, 769924093818303596736⟩, ⟨44980391375943492001544, 769924080238843828504⟩)
  | .residual .first => (⟨44980386447233235593656, 0⟩, ⟨44980391375943492001544, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨549154479824552802596672, 0⟩, ⟨549154534893963932547194, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 568876489404179314904134⟩, ⟨0, 568876433092527119127244⟩)
  | .residual .fourth => (⟨568876433092527119127244, 0⟩, ⟨568876489404179314904134, 0⟩)
  | .score .fifth => (⟨183871623671481909135212, 0⟩, ⟨183871642897789958892962, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0256_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0256 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0256_first hr
  · exact w150D5Samples0256_second hr
  · exact w150D5Samples0256_third hr
  · exact w150D5Samples0256_fourth hr
  · exact w150D5Samples0256_fifth hr

theorem w150D5Charge0256_checked :
    blockCheck w150D5Packet0256 w150D5Samples0256 MeshSide.shared 20000000 w150D5Charge0256 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0256_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0256 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0256 b :=
  blockPrices_sound w150D5Charge0256_checked w150D5Charge0256_columns hb

theorem w150D5Charge0256_peak :
    packetPeaks w150D5Packet0256 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0256_checked w150D5Charge0256_columns (by decide)

def w150D5ChargePage016 : Component → Lanes × Lanes
  | .rough => (⟨272518303778064008980000000, 0⟩, ⟨272518652619442758460000000, 0⟩)
  | .score .first => (⟨57112916861170373246919742, 2770021713581195993968⟩, ⟨57113006724397491338355526, 2770021475235718207712⟩)
  | .residual .first => (⟨57112916861170373246919742, 0⟩, ⟨57113006724397491338355526, 0⟩)
  | .score .second => (⟨117633951218784444000000, 0⟩, ⟨117634096837168140000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨867479335779872612966522, 117694363712756176577572906⟩, ⟨867479548223298337676890, 117694178310021630359213062⟩)
  | .residual .third => (⟨174642587176373841984072710, 0⟩, ⟨174642862289552945978278378, 0⟩)
  | .score .fourth => (⟨449021838740027578117842146, 898167208278025665697062⟩, ⟨449022463766492211325637006, 898167006270940707028058⟩)
  | .residual .fourth => (⟨898167006270940707028058, 0⟩, ⟨898167208278025665697062, 0⟩)
  | .score .fifth => (⟨270601015810801784699423480, 448285171279792742⟩, ⟨270601398831713735560358072, 448285124854483392⟩)
  | .residual .fifth => (⟨1665059035173795456, 0⟩, ⟨1665059207610658756, 0⟩)

theorem w150D5ChargePage016_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page016.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage016 b := by
  have h1 := w150D5Charge0241_price hb
  have h2 := w150D5Charge0242_price hb
  have h3 := w150D5Charge0243_price hb
  have h4 := w150D5Charge0244_price hb
  have h5 := w150D5Charge0245_price hb
  have h6 := w150D5Charge0246_price hb
  have h7 := w150D5Charge0247_price hb
  have h8 := w150D5Charge0248_price hb
  have h9 := w150D5Charge0249_price hb
  have h10 := w150D5Charge0250_price hb
  have h11 := w150D5Charge0251_price hb
  have h12 := w150D5Charge0252_price hb
  have h13 := w150D5Charge0253_price hb
  have h14 := w150D5Charge0254_price hb
  have h15 := w150D5Charge0255_price hb
  have h16 := w150D5Charge0256_price hb
  simp only [w150D5Page016, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage016_peak :
    packetPeaks (w150D5Page016.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page016, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0241_peak, w150D5Charge0242_peak, w150D5Charge0243_peak, w150D5Charge0244_peak, w150D5Charge0245_peak, w150D5Charge0246_peak, w150D5Charge0247_peak, w150D5Charge0248_peak, w150D5Charge0249_peak, w150D5Charge0250_peak, w150D5Charge0251_peak, w150D5Charge0252_peak, w150D5Charge0253_peak, w150D5Charge0254_peak, w150D5Charge0255_peak, w150D5Charge0256_peak]


end Goldbach.DS7.Finite
