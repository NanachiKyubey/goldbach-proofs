import Goldbach.DoubleSieve7Data150DegreeD4Page003
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD4Part0009
import Goldbach.DoubleSieve7Data150SamplesD4Part0010
import Goldbach.DoubleSieve7Data150SamplesD4Part0011
import Goldbach.DoubleSieve7Data150SamplesD4Part0012
import Goldbach.DoubleSieve7Data150SamplesD4Part0013
import Goldbach.DoubleSieve7Data150SamplesD4Part0014

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Charge0033 : Component → Lanes × Lanes
  | .rough => (⟨2578263970328499087260000000, 0⟩, ⟨2578265613209343113760000000, 0⟩)
  | .score .first => (⟨203908360904885042643801660, 430143070600007746508⟩, ⟨203908509994776052474147938, 430142804545429332372⟩)
  | .residual .first => (⟨203908360904885042643801660, 0⟩, ⟨203908509994776052474147938, 0⟩)
  | .score .second => (⟨342039958081081940320000000, 0⟩, ⟨342040208167443504976000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨203908304637356345009339502, 742013607589175996008⟩, ⟨203908453727208677547074418, 742013127386059824716⟩)
  | .residual .third => (⟨798280656083694286874, 0⟩, ⟨798281174964103069528, 0⟩)
  | .score .fourth => (⟨1224648749550619230133726178, 0⟩, ⟨1224649499017422296134934128, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 110311543043161011644⟩, ⟨0, 110311454505415045776⟩)
  | .residual .fifth => (⟨908592110589109332650, 0⟩, ⟨908592718007264081172, 0⟩)

private theorem w150D4Charge0033_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0033 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0033_first hr
  · exact w150D4Samples0033_second hr
  · exact w150D4Samples0033_third hr
  · exact w150D4Samples0033_fourth hr
  · exact w150D4Samples0033_fifth hr

theorem w150D4Charge0033_checked :
    blockCheck w150D4Packet0033 w150D4Samples0033 MeshSide.shared 20000000 w150D4Charge0033 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0033_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0033 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0033 b :=
  blockPrices_sound w150D4Charge0033_checked w150D4Charge0033_columns hb

theorem w150D4Charge0033_peak :
    packetPeaks w150D4Packet0033 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0033_checked w150D4Charge0033_columns (by decide)

def w150D4Charge0034 : Component → Lanes × Lanes
  | .rough => (⟨2001349808237861794100000000, 0⟩, ⟨2001351016138275455040000000, 0⟩)
  | .score .first => (⟨993993265332922738106689764, 42529295842732863260⟩, ⟨993993733400515993122203136, 42529270576613042184⟩)
  | .residual .first => (⟨993993265332922738106689764, 0⟩, ⟨993993733400515993122203136, 0⟩)
  | .score .second => (⟨1213993754568959521088000000, 0⟩, ⟨1213994294111929067040000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨993993165520107425648925024, 63793943764099294890⟩, ⟨993993633587620948855509092, 63793905864919563276⟩)
  | .residual .third => (⟨180945860965289964134, 0⟩, ⟨180945985684505133204, 0⟩)
  | .score .fourth => (⟨193543646415607428454538230, 0⟩, ⟨193543859804650489978636512, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 29345623745415135150⟩, ⟨0, 29345606011005841430⟩)
  | .residual .fifth => (⟨210291466976295805564, 0⟩, ⟨210291609429920268354, 0⟩)

private theorem w150D4Charge0034_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0034 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0034_first hr
  · exact w150D4Samples0034_second hr
  · exact w150D4Samples0034_third hr
  · exact w150D4Samples0034_fourth hr
  · exact w150D4Samples0034_fifth hr

theorem w150D4Charge0034_checked :
    blockCheck w150D4Packet0034 w150D4Samples0034 MeshSide.shared 20000000 w150D4Charge0034 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0034_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0034 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0034 b :=
  blockPrices_sound w150D4Charge0034_checked w150D4Charge0034_columns hb

theorem w150D4Charge0034_peak :
    packetPeaks w150D4Packet0034 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0034_checked w150D4Charge0034_columns (by decide)

def w150D4Charge0035 : Component → Lanes × Lanes
  | .rough => (⟨896399640271361246300000000, 0⟩, ⟨896400273070600681000000000, 0⟩)
  | .score .first => (⟨252279041184576313986024988, 0⟩, ⟨252279209914336120797564262, 0⟩)
  | .residual .first => (⟨252279041184576313986024988, 0⟩, ⟨252279209914336120797564262, 0⟩)
  | .score .second => (⟨279686376486880590656000000, 0⟩, ⟨279686565809140445744000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨252278951445942614405665356, 0⟩, ⟨252279120175635134464910112, 0⟩)
  | .residual .third => (⟨91876361002433229740, 0⟩, ⟨91876429527806040990, 0⟩)
  | .score .fourth => (⟨324315580260734620848373890, 0⟩, ⟨324315817707057783900204300, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨91876361002433229740, 0⟩, ⟨91876429527806040990, 0⟩)

private theorem w150D4Charge0035_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0035 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0035_first hr
  · exact w150D4Samples0035_second hr
  · exact w150D4Samples0035_third hr
  · exact w150D4Samples0035_fourth hr
  · exact w150D4Samples0035_fifth hr

theorem w150D4Charge0035_checked :
    blockCheck w150D4Packet0035 w150D4Samples0035 MeshSide.shared 20000000 w150D4Charge0035 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0035_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0035 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0035 b :=
  blockPrices_sound w150D4Charge0035_checked w150D4Charge0035_columns hb

theorem w150D4Charge0035_peak :
    packetPeaks w150D4Packet0035 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0035_checked w150D4Charge0035_columns (by decide)

def w150D4Charge0036 : Component → Lanes × Lanes
  | .rough => (⟨417421940561459484580000000, 0⟩, ⟨417422205608584288580000000, 0⟩)
  | .score .first => (⟨29279715298022242657872680, 360655596929430022000932⟩, ⟨29279738910633711706850736, 360655518684793746650532⟩)
  | .residual .first => (⟨29279715298022242657872680, 0⟩, ⟨29279738910633711706850736, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨29279664061074478114412366, 360669958014047110101740⟩, ⟨29279687673644783356382116, 360669879764114105320846⟩)
  | .residual .third => (⟨360721116711878648781160, 0⟩, ⟨360721195002975460570360, 0⟩)
  | .score .fourth => (⟨27309578013158935169845374, 0⟩, ⟨27309581912657810591286574, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨360654666228464925975038, 0⟩, ⟨360654744472916259928638, 0⟩)
  | .residual .fifth => (⟨66450483413722806122, 0⟩, ⟨66450530059200641722, 0⟩)

private theorem w150D4Charge0036_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0036 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0036_first hr
  · exact w150D4Samples0036_second hr
  · exact w150D4Samples0036_third hr
  · exact w150D4Samples0036_fourth hr
  · exact w150D4Samples0036_fifth hr

theorem w150D4Charge0036_checked :
    blockCheck w150D4Packet0036 w150D4Samples0036 MeshSide.shared 20000000 w150D4Charge0036 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0036_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0036 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0036 b :=
  blockPrices_sound w150D4Charge0036_checked w150D4Charge0036_columns hb

theorem w150D4Charge0036_peak :
    packetPeaks w150D4Packet0036 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0036_checked w150D4Charge0036_columns (by decide)

def w150D4Charge0037 : Component → Lanes × Lanes
  | .rough => (⟨1156921573012593722520000000, 0⟩, ⟨1156922282367472936200000000, 0⟩)
  | .score .first => (⟨60685543207741661176291340, 423935217864242261789436⟩, ⟨60685563942004220151962944, 423934919359906284350844⟩)
  | .residual .first => (⟨60685543207741661176291340, 0⟩, ⟨60685563942004220151962944, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨60685435928872141402483624, 424000501151843830518486⟩, ⟨60685456663097883098536286, 424000202597417732092896⟩)
  | .residual .third => (⟨424107481466937505900612, 0⟩, ⟨424107780058180883945144, 0⟩)
  | .score .fourth => (⟨979160403225418354116756, 0⟩, ⟨979160435676975477880860, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨423933917334465680239346, 0⟩, ⟨423934215838096103770674, 0⟩)
  | .residual .fifth => (⟨173564132471825661266, 0⟩, ⟨173564220084780174470, 0⟩)

private theorem w150D4Charge0037_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0037 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0037_first hr
  · exact w150D4Samples0037_second hr
  · exact w150D4Samples0037_third hr
  · exact w150D4Samples0037_fourth hr
  · exact w150D4Samples0037_fifth hr

theorem w150D4Charge0037_checked :
    blockCheck w150D4Packet0037 w150D4Samples0037 MeshSide.shared 20000000 w150D4Charge0037 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0037_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0037 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0037 b :=
  blockPrices_sound w150D4Charge0037_checked w150D4Charge0037_columns hb

theorem w150D4Charge0037_peak :
    packetPeaks w150D4Packet0037 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0037_checked w150D4Charge0037_columns (by decide)

def w150D4Charge0038 : Component → Lanes × Lanes
  | .rough => (⟨1051310397291445264220000000, 0⟩, ⟨1051310751353643321200000000, 0⟩)
  | .score .first => (⟨44525028331393108052708584, 4070901015636842560⟩, ⟨44525044489381764751179968, 4070900712349120304⟩)
  | .residual .first => (⟨44525028331393108052708584, 0⟩, ⟨44525044489381764751179968, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨49812086900333141558612990, 118182338831812954906⟩, ⟨49812105742632929734479318, 118182311441859229686⟩)
  | .residual .third => (⟨197328767162709497300, 0⟩, ⟨197328824315912901312, 0⟩)
  | .score .fourth => (⟨40418551637210372127070534, 5938796408401865439032712⟩, ⟨40418555865833300032057332, 5938793393207921775035298⟩)
  | .residual .fourth => (⟨5938793393207921775035298, 0⟩, ⟨5938796408401865439032712, 0⟩)
  | .score .fifth => (⟨5236242667037181324312970, 0⟩, ⟨5236242885184230189757576, 0⟩)
  | .residual .fifth => (⟨194537597201965780652, 0⟩, ⟨194537654260726649316, 0⟩)

private theorem w150D4Charge0038_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0038 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0038_first hr
  · exact w150D4Samples0038_second hr
  · exact w150D4Samples0038_third hr
  · exact w150D4Samples0038_fourth hr
  · exact w150D4Samples0038_fifth hr

theorem w150D4Charge0038_checked :
    blockCheck w150D4Packet0038 w150D4Samples0038 MeshSide.shared 20000000 w150D4Charge0038 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0038_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0038 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0038 b :=
  blockPrices_sound w150D4Charge0038_checked w150D4Charge0038_columns hb

theorem w150D4Charge0038_peak :
    packetPeaks w150D4Packet0038 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0038_checked w150D4Charge0038_columns (by decide)

def w150D4Charge0039 : Component → Lanes × Lanes
  | .rough => (⟨23889850257252502960000000, 0⟩, ⟨23889866118999798780000000, 0⟩)
  | .score .first => (⟨4256864448301183768705524, 5644785200029880328⟩, ⟨4256870848569567686099190, 5644784575468627348⟩)
  | .residual .first => (⟨4256864448301183768705524, 0⟩, ⟨4256870848569567686099190, 0⟩)
  | .score .second => (⟨7140549465418722848000000, 0⟩, ⟨7140560201356768880000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4256862663163817414024812, 6653632037489641594⟩, ⟨4256869063429517346906970, 6653631249390472948⟩)
  | .residual .third => (⟨8438768615745153660, 0⟩, ⟨8438772087828833814, 0⟩)
  | .score .fourth => (⟨4441799048189569059350480, 5746102586422058006⟩, ⟨4441799314192261331569510, 5746094992844380470⟩)
  | .residual .fourth => (⟨5746094992844380470, 0⟩, ⟨5746102586422058006, 0⟩)
  | .score .fifth => (⟨5416509195885552745563696, 0⟩, ⟨5416509874450360287089854, 0⟩)
  | .residual .fifth => (⟨987105473730348494, 0⟩, ⟨987106922919794078, 0⟩)

private theorem w150D4Charge0039_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0039 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0039_first hr
  · exact w150D4Samples0039_second hr
  · exact w150D4Samples0039_third hr
  · exact w150D4Samples0039_fourth hr
  · exact w150D4Samples0039_fifth hr

theorem w150D4Charge0039_checked :
    blockCheck w150D4Packet0039 w150D4Samples0039 MeshSide.shared 20000000 w150D4Charge0039 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0039_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0039 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0039 b :=
  blockPrices_sound w150D4Charge0039_checked w150D4Charge0039_columns hb

theorem w150D4Charge0039_peak :
    packetPeaks w150D4Packet0039 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0039_checked w150D4Charge0039_columns (by decide)

def w150D4Charge0040 : Component → Lanes × Lanes
  | .rough => (⟨18806229543710664940000000, 0⟩, ⟨18806233389117087360000000, 0⟩)
  | .score .first => (⟨5611890039188191191780714, 3143188177037727184⟩, ⟨5611891537461578355347064, 3143187529631807064⟩)
  | .residual .first => (⟨5611890039188191191780714, 0⟩, ⟨5611891537461578355347064, 0⟩)
  | .score .second => (⟨9651726832919046056000000, 0⟩, ⟨9651728863010994464000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨6483952276106385931684736, 2326756270148721212⟩, ⟨6483954017098100763123820, 2326755793069358528⟩)
  | .residual .third => (⟨4625487153841799958, 0⟩, ⟨4625488141273393640, 0⟩)
  | .score .fourth => (⟨947544833257376789967558, 873917135139023119453404⟩, ⟨947544885459602622415498, 873916891905035059864652⟩)
  | .residual .fourth => (⟨873916891905035059864652, 0⟩, ⟨873917135139023119453404, 0⟩)
  | .score .fifth => (⟨5951097882953158579043112, 0⟩, ⟨5951098614282309970849360, 0⟩)
  | .residual .fifth => (⟨1203905288809326702, 0⟩, ⟨1203905576472395488, 0⟩)

private theorem w150D4Charge0040_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0040 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0040_first hr
  · exact w150D4Samples0040_second hr
  · exact w150D4Samples0040_third hr
  · exact w150D4Samples0040_fourth hr
  · exact w150D4Samples0040_fifth hr

theorem w150D4Charge0040_checked :
    blockCheck w150D4Packet0040 w150D4Samples0040 MeshSide.shared 20000000 w150D4Charge0040 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0040_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0040 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0040 b :=
  blockPrices_sound w150D4Charge0040_checked w150D4Charge0040_columns hb

theorem w150D4Charge0040_peak :
    packetPeaks w150D4Packet0040 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0040_checked w150D4Charge0040_columns (by decide)

def w150D4Charge0041 : Component → Lanes × Lanes
  | .rough => (⟨14276001164413797360000000, 0⟩, ⟨14276011377452281060000000, 0⟩)
  | .score .first => (⟨3060484839115118875198110, 3017871976424812316⟩, ⟨3060489375924891666342918, 3017871757080585968⟩)
  | .residual .first => (⟨3060484839115118875198110, 0⟩, ⟨3060489375924891666342918, 0⟩)
  | .score .second => (⟨5133718408766060720000000, 0⟩, ⟨5133726018901405936000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨3060483555685516683682930, 3778665687758219152⟩, ⟨3060488092493386940991434, 3778665405490618338⟩)
  | .residual .third => (⟨5062095007682133518, 0⟩, ⟨5062097192483570636, 0⟩)
  | .score .fourth => (⟨2892200806677556962658324, 1409101069830748624⟩, ⟨2892200965218209516292412, 1409099106493417796⟩)
  | .residual .fourth => (⟨1409099106493417796, 0⟩, ⟨1409101069830748624, 0⟩)
  | .score .fifth => (⟨3345579343362602574194696, 2000422279235463810⟩, ⟨3345579603281180142824456, 2000419404094042098⟩)
  | .residual .fifth => (⟨3334032340156736830, 0⟩, ⟨3334037132059106350, 0⟩)

private theorem w150D4Charge0041_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0041 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0041_first hr
  · exact w150D4Samples0041_second hr
  · exact w150D4Samples0041_third hr
  · exact w150D4Samples0041_fourth hr
  · exact w150D4Samples0041_fifth hr

theorem w150D4Charge0041_checked :
    blockCheck w150D4Packet0041 w150D4Samples0041 MeshSide.shared 20000000 w150D4Charge0041 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0041_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0041 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0041 b :=
  blockPrices_sound w150D4Charge0041_checked w150D4Charge0041_columns hb

theorem w150D4Charge0041_peak :
    packetPeaks w150D4Packet0041 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0041_checked w150D4Charge0041_columns (by decide)

def w150D4Charge0042 : Component → Lanes × Lanes
  | .rough => (⟨106586931130392723340000000, 0⟩, ⟨106587043066202426280000000, 0⟩)
  | .score .first => (⟨3567195678956571226167548, 39827067584660895448⟩, ⟨3567196085540808126434246, 39827023076095492168⟩)
  | .residual .first => (⟨3567195678956571226167548, 0⟩, ⟨3567196085540808126434246, 0⟩)
  | .score .second => (⟨5615498752123194336000000, 0⟩, ⟨5615499283640150128000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨3567194287136469959102450, 19913533792330447724⟩, ⟨3567194693720576942006392, 19913511538047746084⟩)
  | .residual .third => (⟨21305331639314811182, 0⟩, ⟨21305354023514875578, 0⟩)
  | .score .fourth => (⟨26551361993071353477164056, 1403874820910037532⟩, ⟨26551391665463125185631816, 1403874688030798584⟩)
  | .residual .fourth => (⟨1403874688030798584, 0⟩, ⟨1403874820910037532, 0⟩)
  | .score .fifth => (⟨49493380106360014928857028, 2045506617574113078⟩, ⟨49493435417532564390840908, 2045506447769664092⟩)
  | .residual .fifth => (⟨3437326549036729190, 0⟩, ⟨3437326848758540932, 0⟩)

private theorem w150D4Charge0042_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0042 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0042_first hr
  · exact w150D4Samples0042_second hr
  · exact w150D4Samples0042_third hr
  · exact w150D4Samples0042_fourth hr
  · exact w150D4Samples0042_fifth hr

theorem w150D4Charge0042_checked :
    blockCheck w150D4Packet0042 w150D4Samples0042 MeshSide.shared 20000000 w150D4Charge0042 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0042_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0042 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0042 b :=
  blockPrices_sound w150D4Charge0042_checked w150D4Charge0042_columns hb

theorem w150D4Charge0042_peak :
    packetPeaks w150D4Packet0042 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0042_checked w150D4Charge0042_columns (by decide)

def w150D4Charge0043 : Component → Lanes × Lanes
  | .rough => (⟨215054461350974191640000000, 0⟩, ⟨215054518623307251580000000, 0⟩)
  | .score .first => (⟨4736568933398558520875760, 80048492233570620272⟩, ⟨4736569381714225003394364, 80048469963078938228⟩)
  | .residual .first => (⟨4736568933398558520875760, 0⟩, ⟨4736569381714225003394364, 0⟩)
  | .score .second => (⟨7945215351829083520000000, 0⟩, ⟨7945216103842738528000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4736567940246639542240320, 69322476925340828352⟩, ⟨4736568388562212023052048, 69322457677871673102⟩)
  | .residual .third => (⟨70315609596850308542, 0⟩, ⟨70315628938321170668, 0⟩)
  | .score .fourth => (⟨122802674331343888056317036, 3266628285360515016767352⟩, ⟨122802708588012263493680548, 3266623966586212427020224⟩)
  | .residual .fourth => (⟨3266623966586212427020224, 0⟩, ⟨3266628285360515016767352, 0⟩)
  | .score .fifth => (⟨57951442103484841243307244, 0⟩, ⟨57951457397885115754811898, 0⟩)
  | .residual .fifth => (⟨993151918978635440, 0⟩, ⟨993152012980342316, 0⟩)

private theorem w150D4Charge0043_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0043 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0043_first hr
  · exact w150D4Samples0043_second hr
  · exact w150D4Samples0043_third hr
  · exact w150D4Samples0043_fourth hr
  · exact w150D4Samples0043_fifth hr

theorem w150D4Charge0043_checked :
    blockCheck w150D4Packet0043 w150D4Samples0043 MeshSide.shared 20000000 w150D4Charge0043 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0043_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0043 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0043 b :=
  blockPrices_sound w150D4Charge0043_checked w150D4Charge0043_columns hb

theorem w150D4Charge0043_peak :
    packetPeaks w150D4Packet0043 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0043_checked w150D4Charge0043_columns (by decide)

def w150D4Charge0044 : Component → Lanes × Lanes
  | .rough => (⟨217070487921476233640000000, 0⟩, ⟨217070580820216102160000000, 0⟩)
  | .score .first => (⟨105807467992525011683807478, 6262368325688860⟩, ⟨105807512427736655530298098, 6262366932231660⟩)
  | .residual .first => (⟨105807467992525011683807478, 0⟩, ⟨105807512427736655530298098, 0⟩)
  | .score .second => (⟨173631340869452060272000000, 0⟩, ⟨173631415182870126288000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨105807455411813641454953342, 3131184162844430⟩, ⟨105807499847016321126977040, 3131183466115830⟩)
  | .residual .third => (⟨16715191132218776538, 0⟩, ⟨16715200232229870824, 0⟩)
  | .score .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨16715191132218776538, 0⟩, ⟨16715200232229870824, 0⟩)

private theorem w150D4Charge0044_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0044 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0044_first hr
  · exact w150D4Samples0044_second hr
  · exact w150D4Samples0044_third hr
  · exact w150D4Samples0044_fourth hr
  · exact w150D4Samples0044_fifth hr

theorem w150D4Charge0044_checked :
    blockCheck w150D4Packet0044 w150D4Samples0044 MeshSide.shared 20000000 w150D4Charge0044 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0044_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0044 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0044 b :=
  blockPrices_sound w150D4Charge0044_checked w150D4Charge0044_columns hb

theorem w150D4Charge0044_peak :
    packetPeaks w150D4Packet0044 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0044_checked w150D4Charge0044_columns (by decide)

def w150D4Charge0045 : Component → Lanes × Lanes
  | .rough => (⟨107356439293707961960000000, 0⟩, ⟨107356483703827558100000000, 0⟩)
  | .score .first => (⟨44202498998832470440955178, 6241736688826896880⟩, ⟨44202516539740750064804318, 6241733392912679752⟩)
  | .residual .first => (⟨44202498998832470440955178, 0⟩, ⟨44202516539740750064804318, 0⟩)
  | .score .second => (⟨73401684649141010064000000, 0⟩, ⟨73401713585408252720000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨44202490134806385260063764, 7802170861033621100⟩, ⟨44202507675711155832754692, 7802166741140849690⟩)
  | .residual .third => (⟨16773064129690813178, 0⟩, ⟨16773071773955731494, 0⟩)
  | .score .fourth => (⟨12483462104525314819490186, 0⟩, ⟨12483468696351277139827340, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨16773064129690813178, 0⟩, ⟨16773071773955731494, 0⟩)

private theorem w150D4Charge0045_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0045 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0045_first hr
  · exact w150D4Samples0045_second hr
  · exact w150D4Samples0045_third hr
  · exact w150D4Samples0045_fourth hr
  · exact w150D4Samples0045_fifth hr

theorem w150D4Charge0045_checked :
    blockCheck w150D4Packet0045 w150D4Samples0045 MeshSide.shared 20000000 w150D4Charge0045 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0045_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0045 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0045 b :=
  blockPrices_sound w150D4Charge0045_checked w150D4Charge0045_columns hb

theorem w150D4Charge0045_peak :
    packetPeaks w150D4Packet0045 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0045_checked w150D4Charge0045_columns (by decide)

def w150D4Charge0046 : Component → Lanes × Lanes
  | .rough => (⟨99307203960178347540000000, 0⟩, ⟨99307235189804449440000000, 0⟩)
  | .score .first => (⟨4860155012215251641541324, 33768638265202009500⟩, ⟨4860157303797972911061232, 33768628019023128360⟩)
  | .residual .first => (⟨4860155012215251641541324, 0⟩, ⟨4860157303797972911061232, 0⟩)
  | .score .second => (⟨7838904003494786560000000, 0⟩, ⟨7838907603952317792000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4860153120008846338779192, 43575164511063162750⟩, ⟨4860155411590720500877502, 43575151525494213112⟩)
  | .residual .third => (⟨45467357930796975244, 0⟩, ⟨45467371763473346480, 0⟩)
  | .score .fourth => (⟨84291198084729427981040698, 2939590351482119172⟩, ⟨84291223532110567908784340, 2939589001310544960⟩)
  | .residual .fourth => (⟨2939589001310544960, 0⟩, ⟨2939590351482119172, 0⟩)
  | .score .fifth => (⟨1813102293084661150395600, 0⟩, ⟨1813102655347103096779320, 0⟩)
  | .residual .fifth => (⟨41635320259479601428, 0⟩, ⟨41635333384831528114, 0⟩)

private theorem w150D4Charge0046_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0046 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0046_first hr
  · exact w150D4Samples0046_second hr
  · exact w150D4Samples0046_third hr
  · exact w150D4Samples0046_fourth hr
  · exact w150D4Samples0046_fifth hr

theorem w150D4Charge0046_checked :
    blockCheck w150D4Packet0046 w150D4Samples0046 MeshSide.shared 20000000 w150D4Charge0046 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0046_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0046 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0046 b :=
  blockPrices_sound w150D4Charge0046_checked w150D4Charge0046_columns hb

theorem w150D4Charge0046_peak :
    packetPeaks w150D4Packet0046 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0046_checked w150D4Charge0046_columns (by decide)

def w150D4Charge0047 : Component → Lanes × Lanes
  | .rough => (⟨215919970720846278700000000, 0⟩, ⟨215919987966181867400000000, 0⟩)
  | .score .first => (⟨126615787669568914746305390, 0⟩, ⟨126615798213090408792168516, 0⟩)
  | .residual .first => (⟨126615787669568914746305390, 0⟩, ⟨126615798213090408792168516, 0⟩)
  | .score .second => (⟨172735976576677022960000000, 0⟩, ⟨172735990372945493920000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨126615771853783694928235880, 0⟩, ⟨126615782397304276410466246, 0⟩)
  | .residual .third => (⟨15815785219818069510, 0⟩, ⟨15815786132381702270, 0⟩)
  | .score .fourth => (⟨0, 64775996389854560220⟩, ⟨0, 64775991216253883610⟩)
  | .residual .fourth => (⟨64775991216253883610, 0⟩, ⟨64775996389854560220, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨15815785219818069510, 0⟩, ⟨15815786132381702270, 0⟩)

private theorem w150D4Charge0047_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0047 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0047_first hr
  · exact w150D4Samples0047_second hr
  · exact w150D4Samples0047_third hr
  · exact w150D4Samples0047_fourth hr
  · exact w150D4Samples0047_fifth hr

theorem w150D4Charge0047_checked :
    blockCheck w150D4Packet0047 w150D4Samples0047 MeshSide.shared 20000000 w150D4Charge0047 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0047_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0047 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0047 b :=
  blockPrices_sound w150D4Charge0047_checked w150D4Charge0047_columns hb

theorem w150D4Charge0047_peak :
    packetPeaks w150D4Packet0047 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0047_checked w150D4Charge0047_columns (by decide)

def w150D4Charge0048 : Component → Lanes × Lanes
  | .rough => (⟨63597096512080407560000000, 0⟩, ⟨63597111412192515660000000, 0⟩)
  | .score .first => (⟨98710072096340478604800, 8111990917573553377240⟩, ⟨98710135765421903147180, 8111984630918992822960⟩)
  | .residual .first => (⟨98710072096340478604800, 0⟩, ⟨98710135765421903147180, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨98709936676880384257528, 8112830285221372902890⟩, ⟨98710000345865404375050, 8112823998082798977634⟩)
  | .residual .third => (⟨8112959417542893324906, 0⟩, ⟨8112965704777871675020, 0⟩)
  | .score .fourth => (⟨0, 19079133423657754698⟩, ⟨0, 19079128953624122268⟩)
  | .residual .fourth => (⟨19079128953624122268, 0⟩, ⟨19079133423657754698, 0⟩)
  | .score .fifth => (⟨1839999093010108283386556, 0⟩, ⟨1840000196111407570256878, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0048_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0048 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0048_first hr
  · exact w150D4Samples0048_second hr
  · exact w150D4Samples0048_third hr
  · exact w150D4Samples0048_fourth hr
  · exact w150D4Samples0048_fifth hr

theorem w150D4Charge0048_checked :
    blockCheck w150D4Packet0048 w150D4Samples0048 MeshSide.shared 20000000 w150D4Charge0048 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0048_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0048 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0048 b :=
  blockPrices_sound w150D4Charge0048_checked w150D4Charge0048_columns hb

theorem w150D4Charge0048_peak :
    packetPeaks w150D4Packet0048 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0048_checked w150D4Charge0048_columns (by decide)

def w150D4ChargePage003 : Component → Lanes × Lanes
  | .rough => (⟨9183532001558253708620000000, 0⟩, ⟨9183537213415221133600000000, 0⟩)
  | .score .first => (⟨1887488577943738719197330842, 793351247021198293150724⟩, ⟨1887489512500990143043006110, 793350863612133638809744⟩)
  | .residual .first => (⟨1887488577943738719197330842, 0⟩, ⟨1887489512500990143043006110, 0⟩)
  | .score .second => (⟨2298814704046743039400000000, 0⟩, ⟨2298815825304441266416000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1893647249673114424036463816, 793860654872566729255234⟩, ⟨1893648187157112490348422536, 793860271175421446056686⟩)
  | .residual .third => (⟨794414507931999133826056, 0⟩, ⟨794414891950712005830962, 0⟩)
  | .score .fourth => (⟨2065625507482350492233659300, 10079437182700045732531720⟩, ⟨2065626812390105963313201170, 10079429605477127819067862⟩)
  | .residual .fourth => (⟨10079429605477127819067862, 0⟩, ⟨10079437182700045732531720, 0⟩)
  | .score .fifth => (⟨131831941268741051435275286, 143703095685385723682⟩, ⟨131832015604385283766909562, 143702986368284593396⟩)
  | .residual .fifth => (⟨1746207033967271653304, 0⟩, ⟨1746208081386286867890, 0⟩)

theorem w150D4ChargePage003_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D4Page003.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4ChargePage003 b := by
  have h1 := w150D4Charge0033_price hb
  have h2 := w150D4Charge0034_price hb
  have h3 := w150D4Charge0035_price hb
  have h4 := w150D4Charge0036_price hb
  have h5 := w150D4Charge0037_price hb
  have h6 := w150D4Charge0038_price hb
  have h7 := w150D4Charge0039_price hb
  have h8 := w150D4Charge0040_price hb
  have h9 := w150D4Charge0041_price hb
  have h10 := w150D4Charge0042_price hb
  have h11 := w150D4Charge0043_price hb
  have h12 := w150D4Charge0044_price hb
  have h13 := w150D4Charge0045_price hb
  have h14 := w150D4Charge0046_price hb
  have h15 := w150D4Charge0047_price hb
  have h16 := w150D4Charge0048_price hb
  simp only [w150D4Page003, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D4ChargePage003_peak :
    packetPeaks (w150D4Page003.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D4Page003, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D4Charge0033_peak, w150D4Charge0034_peak, w150D4Charge0035_peak, w150D4Charge0036_peak, w150D4Charge0037_peak, w150D4Charge0038_peak, w150D4Charge0039_peak, w150D4Charge0040_peak, w150D4Charge0041_peak, w150D4Charge0042_peak, w150D4Charge0043_peak, w150D4Charge0044_peak, w150D4Charge0045_peak, w150D4Charge0046_peak, w150D4Charge0047_peak, w150D4Charge0048_peak]


end Goldbach.DS7.Finite
