import Goldbach.DoubleSieve7Data150DegreeD6Page005
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0015
import Goldbach.DoubleSieve7Data150SamplesD6Part0016
import Goldbach.DoubleSieve7Data150SamplesD6Part0017

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0065 : Component → Lanes × Lanes
  | .rough => (⟨288651029171412000000000, 0⟩, ⟨288651294496798380000000, 0⟩)
  | .score .first => (⟨0, 2253701990414416469530050⟩, ⟨0, 2253699918834060543870000⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3463815533961580560000000⟩, ⟨0, 3463812350056944000000000⟩)
  | .residual .second => (⟨3463812350056944000000000, 0⟩, ⟨3463815533961580560000000, 0⟩)
  | .score .third => (⟨0, 975864762635989596666282⟩, ⟨0, 975863865630848315746800⟩)
  | .residual .third => (⟨975863865630848315746800, 0⟩, ⟨975864762635989596666282, 0⟩)
  | .score .fourth => (⟨1449671540719408400206800, 0⟩, ⟨1449672873244231781509182, 0⟩)
  | .residual .fourth => (⟨2014140809337535599793200, 0⟩, ⟨2014142660717348778490818, 0⟩)
  | .score .fifth => (⟨1049115991907794224634800, 0⟩, ⟨1049116956245620108752402, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0065_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0065 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0065_first hr
  · exact w150D6Samples0065_second hr
  · exact w150D6Samples0065_third hr
  · exact w150D6Samples0065_fourth hr
  · exact w150D6Samples0065_fifth hr

theorem w150D6Charge0065_checked :
    blockCheck w150D6Packet0065 w150D6Samples0065 MeshSide.shared 20000000 w150D6Charge0065 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0065_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0065 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0065 b :=
  blockPrices_sound w150D6Charge0065_checked w150D6Charge0065_columns hb

theorem w150D6Charge0065_peak :
    packetPeaks w150D6Packet0065 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0065_checked w150D6Charge0065_columns (by decide)

def w150D6Charge0066 : Component → Lanes × Lanes
  | .rough => (⟨245783475096311500000000, 0⟩, ⟨245783505238894200000000, 0⟩)
  | .score .first => (⟨0, 1919003259394951148104500⟩, ⟨0, 1919003024050783557771250⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2949402062866730400000000⟩, ⟨0, 2949401701155738000000000⟩)
  | .residual .second => (⟨2949401701155738000000000, 0⟩, ⟨2949402062866730400000000, 0⟩)
  | .score .third => (⟨0, 812977362928174628657400⟩, ⟨0, 812977263225644259615500⟩)
  | .residual .third => (⟨812977263225644259615500, 0⟩, ⟨812977362928174628657400, 0⟩)
  | .score .fourth => (⟨1187955101522006225410000, 0⟩, ⟨1187955247211356892628000, 0⟩)
  | .residual .fourth => (⟨1761446599633731774590000, 0⟩, ⟨1761446815655373507372000, 0⟩)
  | .score .fifth => (⟨855646011852789224950000, 0⟩, ⟨855646116788162378460000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0066_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0066 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0066_first hr
  · exact w150D6Samples0066_second hr
  · exact w150D6Samples0066_third hr
  · exact w150D6Samples0066_fourth hr
  · exact w150D6Samples0066_fifth hr

theorem w150D6Charge0066_checked :
    blockCheck w150D6Packet0066 w150D6Samples0066 MeshSide.shared 20000000 w150D6Charge0066 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0066_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0066 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0066 b :=
  blockPrices_sound w150D6Charge0066_checked w150D6Charge0066_columns hb

theorem w150D6Charge0066_peak :
    packetPeaks w150D6Packet0066 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0066_checked w150D6Charge0066_columns (by decide)

def w150D6Charge0067 : Component → Lanes × Lanes
  | .rough => (⟨180105132403743080000000, 0⟩, ⟨180105243901237720000000, 0⟩)
  | .score .first => (⟨0, 1481020207240402063176812⟩, ⟨0, 1481019290387349694146868⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2161262926814852640000000⟩, ⟨0, 2161261588844916960000000⟩)
  | .residual .second => (⟨2161261588844916960000000, 0⟩, ⟨2161262926814852640000000, 0⟩)
  | .score .third => (⟨0, 755057429301658878779956⟩, ⟨0, 755056961869340680323884⟩)
  | .residual .third => (⟨755056961869340680323884, 0⟩, ⟨755057429301658878779956, 0⟩)
  | .score .fourth => (⟨920538566110641283189132, 0⟩, ⟨920539135987481942847188, 0⟩)
  | .residual .fourth => (⟨1240723022734275676810868, 0⟩, ⟨1240723790827370697152812, 0⟩)
  | .score .fifth => (⟨825677517062828129690676, 0⟩, ⟨825678028214139057951084, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0067_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0067 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0067_first hr
  · exact w150D6Samples0067_second hr
  · exact w150D6Samples0067_third hr
  · exact w150D6Samples0067_fourth hr
  · exact w150D6Samples0067_fifth hr

theorem w150D6Charge0067_checked :
    blockCheck w150D6Packet0067 w150D6Samples0067 MeshSide.shared 20000000 w150D6Charge0067 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0067_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0067 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0067 b :=
  blockPrices_sound w150D6Charge0067_checked w150D6Charge0067_columns hb

theorem w150D6Charge0067_peak :
    packetPeaks w150D6Packet0067 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0067_checked w150D6Charge0067_columns (by decide)

def w150D6Charge0068 : Component → Lanes × Lanes
  | .rough => (⟨354298358149382100000000, 0⟩, ⟨354298712808992500000000, 0⟩)
  | .score .first => (⟨0, 2913427403352666945784250⟩, ⟨0, 2913424486957573072570410⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4251584553707910000000000⟩, ⟨0, 4251580297792585200000000⟩)
  | .residual .second => (⟨4251580297792585200000000, 0⟩, ⟨4251584553707910000000000, 0⟩)
  | .score .third => (⟨0, 1459439799977235344334500⟩, ⟨0, 1459438339050813234446340⟩)
  | .residual .third => (⟨1459438339050813234446340, 0⟩, ⟨1459439799977235344334500, 0⟩)
  | .score .fourth => (⟨1743937653135274904700900, 0⟩, ⟨1743939398851094344282500, 0⟩)
  | .residual .fourth => (⟨2507642644657310295299100, 0⟩, ⟨2507645154856815655717500, 0⟩)
  | .score .fifth => (⟨1569956893417842148944780, 0⟩, ⟨1569958464975506352411500, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0068_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0068 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0068_first hr
  · exact w150D6Samples0068_second hr
  · exact w150D6Samples0068_third hr
  · exact w150D6Samples0068_fourth hr
  · exact w150D6Samples0068_fifth hr

theorem w150D6Charge0068_checked :
    blockCheck w150D6Packet0068 w150D6Samples0068 MeshSide.shared 20000000 w150D6Charge0068 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0068_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0068 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0068 b :=
  blockPrices_sound w150D6Charge0068_checked w150D6Charge0068_columns hb

theorem w150D6Charge0068_peak :
    packetPeaks w150D6Packet0068 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0068_checked w150D6Charge0068_columns (by decide)

def w150D6Charge0069 : Component → Lanes × Lanes
  | .rough => (⟨24723158151799300000000, 0⟩, ⟨24723170182261120000000, 0⟩)
  | .score .first => (⟨0, 203300658181005153397952⟩, ⟨0, 203300559253529906622530⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 296678042187133440000000⟩, ⟨0, 296677897821591600000000⟩)
  | .residual .second => (⟨296677897821591600000000, 0⟩, ⟨296678042187133440000000, 0⟩)
  | .score .third => (⟨0, 100033865179902379907520⟩, ⟨0, 100033816502747027989050⟩)
  | .residual .third => (⟨100033816502747027989050, 0⟩, ⟨100033865179902379907520, 0⟩)
  | .score .fourth => (⟨117023115878553513841930, 0⟩, ⟨117023172822820867966912, 0⟩)
  | .residual .fourth => (⟨179654781943038086158070, 0⟩, ⟨179654869364312572033088, 0⟩)
  | .score .fifth => (⟨105763789141062053473270, 0⟩, ⟨105763840606462201288768, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0069_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0069 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0069_first hr
  · exact w150D6Samples0069_second hr
  · exact w150D6Samples0069_third hr
  · exact w150D6Samples0069_fourth hr
  · exact w150D6Samples0069_fifth hr

theorem w150D6Charge0069_checked :
    blockCheck w150D6Packet0069 w150D6Samples0069 MeshSide.shared 20000000 w150D6Charge0069 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0069_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0069 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0069 b :=
  blockPrices_sound w150D6Charge0069_checked w150D6Charge0069_columns hb

theorem w150D6Charge0069_peak :
    packetPeaks w150D6Packet0069 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0069_checked w150D6Charge0069_columns (by decide)

def w150D6Charge0070 : Component → Lanes × Lanes
  | .rough => (⟨183617573239152100000000, 0⟩, ⟨183617692397252960000000, 0⟩)
  | .score .first => (⟨0, 1505666014107705497990096⟩, ⟨0, 1505665037010670739675710⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2203412308767035520000000⟩, ⟨0, 2203410878869825200000000⟩)
  | .residual .second => (⟨2203410878869825200000000, 0⟩, ⟨2203412308767035520000000, 0⟩)
  | .score .third => (⟨0, 676561421760766201475200⟩, ⟨0, 676560982708444610702000⟩)
  | .residual .third => (⟨676560982708444610702000, 0⟩, ⟨676561421760766201475200, 0⟩)
  | .score .fourth => (⟨828320521393700019132590, 0⟩, ⟨828321058929941738683984, 0⟩)
  | .residual .fourth => (⟨1375090357476125180867410, 0⟩, ⟨1375091249837093781316016, 0⟩)
  | .score .fifth => (⟨731503547102268771689880, 0⟩, ⟨731504021809410944474688, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0070_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0070 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0070_first hr
  · exact w150D6Samples0070_second hr
  · exact w150D6Samples0070_third hr
  · exact w150D6Samples0070_fourth hr
  · exact w150D6Samples0070_fifth hr

theorem w150D6Charge0070_checked :
    blockCheck w150D6Packet0070 w150D6Samples0070 MeshSide.shared 20000000 w150D6Charge0070 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0070_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0070 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0070 b :=
  blockPrices_sound w150D6Charge0070_checked w150D6Charge0070_columns hb

theorem w150D6Charge0070_peak :
    packetPeaks w150D6Packet0070 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0070_checked w150D6Charge0070_columns (by decide)

def w150D6Charge0071 : Component → Lanes × Lanes
  | .rough => (⟨702959922460923220000000, 0⟩, ⟨702960203875423600000000, 0⟩)
  | .score .first => (⟨0, 5764277256875513284660360⟩, ⟨0, 5764274949275174954708422⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 8435522446505083200000000⟩, ⟨0, 8435519069531078640000000⟩)
  | .residual .second => (⟨8435519069531078640000000, 0⟩, ⟨8435522446505083200000000, 0⟩)
  | .score .third => (⟨0, 2538771073880879362157160⟩, ⟨0, 2538770057540282274820782⟩)
  | .residual .third => (⟨2538770057540282274820782, 0⟩, ⟨2538771073880879362157160, 0⟩)
  | .score .fourth => (⟨3038353762698353708257380, 0⟩, ⟨3038354979036268271204400, 0⟩)
  | .residual .fourth => (⟨5397165306832724931742620, 0⟩, ⟨5397167467468814928795600, 0⟩)
  | .score .fifth => (⟨2692754693883207935823578, 0⟩, ⟨2692755771868157877499640, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0071_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0071 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0071_first hr
  · exact w150D6Samples0071_second hr
  · exact w150D6Samples0071_third hr
  · exact w150D6Samples0071_fourth hr
  · exact w150D6Samples0071_fifth hr

theorem w150D6Charge0071_checked :
    blockCheck w150D6Packet0071 w150D6Samples0071 MeshSide.shared 20000000 w150D6Charge0071 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0071_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0071 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0071 b :=
  blockPrices_sound w150D6Charge0071_checked w150D6Charge0071_columns hb

theorem w150D6Charge0071_peak :
    packetPeaks w150D6Packet0071 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0071_checked w150D6Charge0071_columns (by decide)

def w150D6Charge0072 : Component → Lanes × Lanes
  | .rough => (⟨534115936235422580000000, 0⟩, ⟨534116055277800880000000, 0⟩)
  | .score .first => (⟨0, 4379754377269849132784488⟩, ⟨0, 4379753401121739956655158⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6409392663333610560000000⟩, ⟨0, 6409391234825070960000000⟩)
  | .residual .second => (⟨6409391234825070960000000, 0⟩, ⟨6409392663333610560000000, 0⟩)
  | .score .third => (⟨0, 1889951608477830024210256⟩, ⟨0, 1889951187250398042046796⟩)
  | .residual .third => (⟨1889951187250398042046796, 0⟩, ⟨1889951608477830024210256, 0⟩)
  | .score .fourth => (⟨2207682817290915190359458, 0⟩, ⟨2207683309333551017119288, 0⟩)
  | .residual .fourth => (⟨4201708417534155769640542, 0⟩, ⟨4201709354000059542880712, 0⟩)
  | .score .fifth => (⟨1964129635767522518295260, 0⟩, ⟨1964130073527655232665360, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0072_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0072 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0072_first hr
  · exact w150D6Samples0072_second hr
  · exact w150D6Samples0072_third hr
  · exact w150D6Samples0072_fourth hr
  · exact w150D6Samples0072_fifth hr

theorem w150D6Charge0072_checked :
    blockCheck w150D6Packet0072 w150D6Samples0072 MeshSide.shared 20000000 w150D6Charge0072 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0072_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0072 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0072 b :=
  blockPrices_sound w150D6Charge0072_checked w150D6Charge0072_columns hb

theorem w150D6Charge0072_peak :
    packetPeaks w150D6Packet0072 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0072_checked w150D6Charge0072_columns (by decide)

def w150D6Charge0073 : Component → Lanes × Lanes
  | .rough => (⟨23204234937961100000000, 0⟩, ⟨23204250117427900000000, 0⟩)
  | .score .first => (⟨0, 199378172977952236504330⟩, ⟨0, 199378042551226871635970⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 278451001409134800000000⟩, ⟨0, 278450819255533200000000⟩)
  | .residual .second => (⟨278450819255533200000000, 0⟩, ⟨278451001409134800000000, 0⟩)
  | .score .third => (⟨0, 94245059634688465249700⟩, ⟨0, 94244997982631339977300⟩)
  | .residual .third => (⟨94244997982631339977300, 0⟩, ⟨94245059634688465249700, 0⟩)
  | .score .fourth => (⟨97200122273838512353380, 0⟩, ⟨97200185859043237112820, 0⟩)
  | .residual .fourth => (⟨181250696981694687646620, 0⟩, ⟨181250815550091562887180, 0⟩)
  | .score .fifth => (⟨104103145484685572400160, 0⟩, ⟨104103213585626839598240, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0073_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0073 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0073_first hr
  · exact w150D6Samples0073_second hr
  · exact w150D6Samples0073_third hr
  · exact w150D6Samples0073_fourth hr
  · exact w150D6Samples0073_fifth hr

theorem w150D6Charge0073_checked :
    blockCheck w150D6Packet0073 w150D6Samples0073 MeshSide.shared 20000000 w150D6Charge0073 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0073_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0073 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0073 b :=
  blockPrices_sound w150D6Charge0073_checked w150D6Charge0073_columns hb

theorem w150D6Charge0073_peak :
    packetPeaks w150D6Packet0073 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0073_checked w150D6Charge0073_columns (by decide)

def w150D6Charge0074 : Component → Lanes × Lanes
  | .rough => (⟨470973917110372980000000, 0⟩, ⟨470974091079589420000000, 0⟩)
  | .score .first => (⟨0, 4046756664154112884251634⟩, ⟨0, 4046755169356205057790846⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5651689092955073040000000⟩, ⟨0, 5651687005324475760000000⟩)
  | .residual .second => (⟨5651687005324475760000000, 0⟩, ⟨5651689092955073040000000, 0⟩)
  | .score .third => (⟨0, 1878464196249254803588662⟩, ⟨0, 1878463502378932589085978⟩)
  | .residual .third => (⟨1878463502378932589085978, 0⟩, ⟨1878464196249254803588662, 0⟩)
  | .score .fourth => (⟨1883898918161519981573562, 0⟩, ⟨1883899614039586129166998, 0⟩)
  | .residual .fourth => (⟨3767788087162955778426438, 0⟩, ⟨3767789478915486910833002, 0⟩)
  | .score .fifth => (⟨2040794835947632220699346, 0⟩, ⟨2040795589780202616323134, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0074_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0074 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0074_first hr
  · exact w150D6Samples0074_second hr
  · exact w150D6Samples0074_third hr
  · exact w150D6Samples0074_fourth hr
  · exact w150D6Samples0074_fifth hr

theorem w150D6Charge0074_checked :
    blockCheck w150D6Packet0074 w150D6Samples0074 MeshSide.shared 20000000 w150D6Charge0074 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0074_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0074 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0074 b :=
  blockPrices_sound w150D6Charge0074_checked w150D6Charge0074_columns hb

theorem w150D6Charge0074_peak :
    packetPeaks w150D6Packet0074 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0074_checked w150D6Charge0074_columns (by decide)

def w150D6Charge0075 : Component → Lanes × Lanes
  | .rough => (⟨671730298751171980000000, 0⟩, ⟨671730430287020780000000, 0⟩)
  | .score .first => (⟨0, 5771717907131633293157906⟩, ⟨0, 5771716776934489143638146⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 8060765163444249360000000⟩, ⟨0, 8060763585014063760000000⟩)
  | .residual .second => (⟨8060763585014063760000000, 0⟩, ⟨8060765163444249360000000, 0⟩)
  | .score .third => (⟨0, 2630086072057154062187576⟩, ⟨0, 2630085557043112257834616⟩)
  | .residual .third => (⟨2630085557043112257834616, 0⟩, ⟨2630086072057154062187576, 0⟩)
  | .score .fourth => (⟨2560043432715969054073640, 0⟩, ⟨2560043934014610061032040, 0⟩)
  | .residual .fourth => (⟨5500720152298094705926360, 0⟩, ⟨5500721229429639298967960, 0⟩)
  | .score .fifth => (⟨2807758624100976497247804, 0⟩, ⟨2807759173906329230710044, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0075_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0075 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0075_first hr
  · exact w150D6Samples0075_second hr
  · exact w150D6Samples0075_third hr
  · exact w150D6Samples0075_fourth hr
  · exact w150D6Samples0075_fifth hr

theorem w150D6Charge0075_checked :
    blockCheck w150D6Packet0075 w150D6Samples0075 MeshSide.shared 20000000 w150D6Charge0075 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0075_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0075 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0075 b :=
  blockPrices_sound w150D6Charge0075_checked w150D6Charge0075_columns hb

theorem w150D6Charge0075_peak :
    packetPeaks w150D6Packet0075 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0075_checked w150D6Charge0075_columns (by decide)

def w150D6Charge0076 : Component → Lanes × Lanes
  | .rough => (⟨779156965496949540000000, 0⟩, ⟨779157339845756300000000, 0⟩)
  | .score .first => (⟨0, 6694763506454907897595010⟩, ⟨0, 6694760289932901343801158⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9349888078149075600000000⟩, ⟨0, 9349883585963394480000000⟩)
  | .residual .second => (⟨9349883585963394480000000, 0⟩, ⟨9349888078149075600000000, 0⟩)
  | .score .third => (⟨0, 2993765830524629534292490⟩, ⟨0, 2993764392159604830021342⟩)
  | .residual .third => (⟨2993764392159604830021342, 0⟩, ⟨2993765830524629534292490, 0⟩)
  | .score .fourth => (⟨2822285033890746585019614, 0⟩, ⟨2822286389867887981368330, 0⟩)
  | .residual .fourth => (⟨6527598552072647894980386, 0⟩, ⟨6527601688281187618631670, 0⟩)
  | .score .fifth => (⟨3137386083946871339949726, 0⟩, ⟨3137387591315461854768970, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0076_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0076 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0076_first hr
  · exact w150D6Samples0076_second hr
  · exact w150D6Samples0076_third hr
  · exact w150D6Samples0076_fourth hr
  · exact w150D6Samples0076_fifth hr

theorem w150D6Charge0076_checked :
    blockCheck w150D6Packet0076 w150D6Samples0076 MeshSide.shared 20000000 w150D6Charge0076 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0076_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0076 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0076 b :=
  blockPrices_sound w150D6Charge0076_checked w150D6Charge0076_columns hb

theorem w150D6Charge0076_peak :
    packetPeaks w150D6Packet0076 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0076_checked w150D6Charge0076_columns (by decide)

def w150D6Charge0077 : Component → Lanes × Lanes
  | .rough => (⟨450990450545047620000000, 0⟩, ⟨450990752963926160000000, 0⟩)
  | .score .first => (⟨0, 3875053574274505386430232⟩, ⟨0, 3875050975796934587430774⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5411889035567113920000000⟩, ⟨0, 5411885406540571440000000⟩)
  | .residual .second => (⟨5411885406540571440000000, 0⟩, ⟨5411889035567113920000000, 0⟩)
  | .score .third => (⟨0, 1699890311144285405258064⟩, ⟨0, 1699889171256342783989748⟩)
  | .residual .third => (⟨1699889171256342783989748, 0⟩, ⟨1699890311144285405258064, 0⟩)
  | .score .fourth => (⟨1548403643672423904660324, 0⟩, ⟨1548404681979316834959632, 0⟩)
  | .residual .fourth => (⟨3863481762868147535339676, 0⟩, ⟨3863484353587797085040368, 0⟩)
  | .score .fifth => (⟨1746863705198484181022280, 0⟩, ⟨1746864876585953804587040, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0077_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0077 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0077_first hr
  · exact w150D6Samples0077_second hr
  · exact w150D6Samples0077_third hr
  · exact w150D6Samples0077_fourth hr
  · exact w150D6Samples0077_fifth hr

theorem w150D6Charge0077_checked :
    blockCheck w150D6Packet0077 w150D6Samples0077 MeshSide.shared 20000000 w150D6Charge0077 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0077_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0077 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0077 b :=
  blockPrices_sound w150D6Charge0077_checked w150D6Charge0077_columns hb

theorem w150D6Charge0077_peak :
    packetPeaks w150D6Packet0077 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0077_checked w150D6Charge0077_columns (by decide)

def w150D6Charge0078 : Component → Lanes × Lanes
  | .rough => (⟨242309991601165640000000, 0⟩, ⟨242310051620754840000000, 0⟩)
  | .score .first => (⟨0, 2087595522939919554761148⟩, ⟨0, 2087595005847768962849908⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2907720619449058080000000⟩, ⟨0, 2907719899213987680000000⟩)
  | .residual .second => (⟨2907719899213987680000000, 0⟩, ⟨2907720619449058080000000, 0⟩)
  | .score .third => (⟨0, 1071757106587805748839460⟩, ⟨0, 1071756841116271120719660⟩)
  | .residual .third => (⟨1071756841116271120719660, 0⟩, ⟨1071757106587805748839460, 0⟩)
  | .score .fourth => (⟨1068857965531750575585520, 0⟩, ⟨1068858230285240848311120, 0⟩)
  | .residual .fourth => (⟨1838861933682237104414480, 0⟩, ⟨1838862389163817231688880, 0⟩)
  | .score .fifth => (⟨1158354845926652023204188, 0⟩, ⟨1158355132848299541483828, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0078_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0078 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0078_first hr
  · exact w150D6Samples0078_second hr
  · exact w150D6Samples0078_third hr
  · exact w150D6Samples0078_fourth hr
  · exact w150D6Samples0078_fifth hr

theorem w150D6Charge0078_checked :
    blockCheck w150D6Packet0078 w150D6Samples0078 MeshSide.shared 20000000 w150D6Charge0078 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0078_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0078 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0078 b :=
  blockPrices_sound w150D6Charge0078_checked w150D6Charge0078_columns hb

theorem w150D6Charge0078_peak :
    packetPeaks w150D6Packet0078 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0078_checked w150D6Charge0078_columns (by decide)

def w150D6Charge0079 : Component → Lanes × Lanes
  | .rough => (⟨49638258640793160000000, 0⟩, ⟨49638271651187960000000, 0⟩)
  | .score .first => (⟨0, 427653054309446743348012⟩, ⟨0, 427652942219825390494452⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 595659259814255520000000⟩, ⟨0, 595659103689517920000000⟩)
  | .residual .second => (⟨595659103689517920000000, 0⟩, ⟨595659259814255520000000, 0⟩)
  | .score .third => (⟨0, 223181532045970616332864⟩, ⟨0, 223181473549174748996544⟩)
  | .residual .third => (⟨223181473549174748996544, 0⟩, ⟨223181532045970616332864, 0⟩)
  | .score .fourth => (⟨228336332251633157472804, 0⟩, ⟨228336392099539009196924, 0⟩)
  | .residual .fourth => (⟨367322771437884762527196, 0⟩, ⟨367322867714716510803076, 0⟩)
  | .score .fifth => (⟨244901001374657369072136, 0⟩, ⟨244901065564232145596216, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0079_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0079 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0079_first hr
  · exact w150D6Samples0079_second hr
  · exact w150D6Samples0079_third hr
  · exact w150D6Samples0079_fourth hr
  · exact w150D6Samples0079_fifth hr

theorem w150D6Charge0079_checked :
    blockCheck w150D6Packet0079 w150D6Samples0079 MeshSide.shared 20000000 w150D6Charge0079 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0079_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0079 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0079 b :=
  blockPrices_sound w150D6Charge0079_checked w150D6Charge0079_columns hb

theorem w150D6Charge0079_peak :
    packetPeaks w150D6Packet0079 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0079_checked w150D6Charge0079_columns (by decide)

def w150D6Charge0080 : Component → Lanes × Lanes
  | .rough => (⟨263374956619846000000000, 0⟩, ⟨263375208441896460000000, 0⟩)
  | .score .first => (⟨0, 2269080058045667809950462⟩, ⟨0, 2269077888500568043986200⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3160502501302757520000000⟩, ⟨0, 3160499479438152000000000⟩)
  | .residual .second => (⟨3160499479438152000000000, 0⟩, ⟨3160502501302757520000000, 0⟩)
  | .score .third => (⟨0, 1145683368248208433723716⟩, ⟨0, 1145682272821130551291600⟩)
  | .residual .third => (⟨1145682272821130551291600, 0⟩, ⟨1145683368248208433723716, 0⟩)
  | .score .fourth => (⟨1112029406051551418718600, 0⟩, ⟨1112030469301940892598986, 0⟩)
  | .residual .fourth => (⟨2048470073386600581281400, 0⟩, ⟨2048472032000816627401014, 0⟩)
  | .score .fifth => (⟨1218693550720535864304800, 0⟩, ⟨1218694715956262007365448, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0080_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0080 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0080_first hr
  · exact w150D6Samples0080_second hr
  · exact w150D6Samples0080_third hr
  · exact w150D6Samples0080_fourth hr
  · exact w150D6Samples0080_fifth hr

theorem w150D6Charge0080_checked :
    blockCheck w150D6Packet0080 w150D6Samples0080 MeshSide.shared 20000000 w150D6Charge0080 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0080_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0080 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0080 b :=
  blockPrices_sound w150D6Charge0080_checked w150D6Charge0080_columns hb

theorem w150D6Charge0080_peak :
    packetPeaks w150D6Packet0080 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0080_checked w150D6Charge0080_columns (by decide)

def w150D6ChargePage005 : Component → Lanes × Lanes
  | .rough => (⟨5465633658611453900000000, 0⟩, ⟨5465636274186221180000000, 0⟩)
  | .score .first => (⟨0, 45792149627124655501427242⟩, ⟨0, 45792127758030801827647802⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 65587635290234654160000000⟩, ⟨0, 65587603903337446800000000⟩)
  | .residual .second => (⟨65587603903337446800000000, 0⟩, ⟨65587635290234654160000000, 0⟩)
  | .score .third => (⟨0, 20945730800634433485660806⟩, ⟨0, 20945720682085718667607940⟩)
  | .residual .third => (⟨20945720682085718667607940, 0⟩, ⟨20945730800634433485660806, 0⟩)
  | .score .fourth => (⟨22814537933298286434555634, 0⟩, ⟨22814549072863911849988304, 0⟩)
  | .residual .fourth => (⟨42773065970039160365444366, 0⟩, ⟨42773086217370742310011696, 0⟩)
  | .score .fifth => (⟨22253403872835810075402684, 0⟩, ⟨22253414633577482193936362, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage005_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page005.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage005 b := by
  have h1 := w150D6Charge0065_price hb
  have h2 := w150D6Charge0066_price hb
  have h3 := w150D6Charge0067_price hb
  have h4 := w150D6Charge0068_price hb
  have h5 := w150D6Charge0069_price hb
  have h6 := w150D6Charge0070_price hb
  have h7 := w150D6Charge0071_price hb
  have h8 := w150D6Charge0072_price hb
  have h9 := w150D6Charge0073_price hb
  have h10 := w150D6Charge0074_price hb
  have h11 := w150D6Charge0075_price hb
  have h12 := w150D6Charge0076_price hb
  have h13 := w150D6Charge0077_price hb
  have h14 := w150D6Charge0078_price hb
  have h15 := w150D6Charge0079_price hb
  have h16 := w150D6Charge0080_price hb
  simp only [w150D6Page005, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage005_peak :
    packetPeaks (w150D6Page005.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page005, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0065_peak, w150D6Charge0066_peak, w150D6Charge0067_peak, w150D6Charge0068_peak, w150D6Charge0069_peak, w150D6Charge0070_peak, w150D6Charge0071_peak, w150D6Charge0072_peak, w150D6Charge0073_peak, w150D6Charge0074_peak, w150D6Charge0075_peak, w150D6Charge0076_peak, w150D6Charge0077_peak, w150D6Charge0078_peak, w150D6Charge0079_peak, w150D6Charge0080_peak]


end Goldbach.DS7.Finite
