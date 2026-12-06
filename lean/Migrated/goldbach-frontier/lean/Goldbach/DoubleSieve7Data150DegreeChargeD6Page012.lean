import Goldbach.DoubleSieve7Data150DegreeD6Page012
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0041
import Goldbach.DoubleSieve7Data150SamplesD6Part0042
import Goldbach.DoubleSieve7Data150SamplesD6Part0043
import Goldbach.DoubleSieve7Data150SamplesD6Part0044
import Goldbach.DoubleSieve7Data150SamplesD6Part0045
import Goldbach.DoubleSieve7Data150SamplesD6Part0046
import Goldbach.DoubleSieve7Data150SamplesD6Part0047
import Goldbach.DoubleSieve7Data150SamplesD6Part0048
import Goldbach.DoubleSieve7Data150SamplesD6Part0049

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0177 : Component → Lanes × Lanes
  | .rough => (⟨95979019704346960000000, 0⟩, ⟨95979079327432700000000, 0⟩)
  | .score .first => (⟨0, 275019788459460488605190⟩, ⟨0, 275019617187915288175228⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 691049371157515440000000⟩, ⟨0, 691048941871298112000000⟩)
  | .residual .second => (⟨691048941871298112000000, 0⟩, ⟨691049371157515440000000, 0⟩)
  | .score .third => (⟨0, 41888031249021717326432⟩, ⟨0, 41887995839845122676942⟩)
  | .residual .third => (⟨41887995839845122676942, 0⟩, ⟨41888031249021717326432, 0⟩)
  | .score .fourth => (⟨1034487512373748884609534, 0⟩, ⟨1034488163636624505799548, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨347033778764337513976502, 0⟩, ⟨347034003150988863412306, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0177_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0177 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0177_first hr
  · exact w150D6Samples0177_second hr
  · exact w150D6Samples0177_third hr
  · exact w150D6Samples0177_fourth hr
  · exact w150D6Samples0177_fifth hr

theorem w150D6Charge0177_checked :
    blockCheck w150D6Packet0177 w150D6Samples0177 MeshSide.shared 20000000 w150D6Charge0177 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0177_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0177 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0177 b :=
  blockPrices_sound w150D6Charge0177_checked w150D6Charge0177_columns hb

theorem w150D6Charge0177_peak :
    packetPeaks w150D6Packet0177 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0177_checked w150D6Charge0177_columns (by decide)

def w150D6Charge0178 : Component → Lanes × Lanes
  | .rough => (⟨430002161800786060000000, 0⟩, ⟨430002309829254940000000, 0⟩)
  | .score .first => (⟨0, 1784174471750806738811850⟩, ⟨0, 1784173871884290985257172⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4063487563446642000000000⟩, ⟨0, 4063486188422540928000000⟩)
  | .residual .second => (⟨4063486188422540928000000, 0⟩, ⟨4063487563446642000000000, 0⟩)
  | .score .third => (⟨11031422893595280625384, 769067533041453407215426⟩, ⟨11031430765163053893842, 769067294481629044038250⟩)
  | .residual .third => (⟨769067294481629044038250, 0⟩, ⟨769067533041453407215426, 0⟩)
  | .score .fourth => (⟨4340788626941578753811528, 0⟩, ⟨4340790113595266475173056, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2017410847553818363185780, 0⟩, ⟨2017411515441691047430658, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0178_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0178 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0178_first hr
  · exact w150D6Samples0178_second hr
  · exact w150D6Samples0178_third hr
  · exact w150D6Samples0178_fourth hr
  · exact w150D6Samples0178_fifth hr

theorem w150D6Charge0178_checked :
    blockCheck w150D6Packet0178 w150D6Samples0178 MeshSide.shared 20000000 w150D6Charge0178 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0178_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0178 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0178 b :=
  blockPrices_sound w150D6Charge0178_checked w150D6Charge0178_columns hb

theorem w150D6Charge0178_peak :
    packetPeaks w150D6Packet0178 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0178_checked w150D6Charge0178_columns (by decide)

def w150D6Charge0179 : Component → Lanes × Lanes
  | .rough => (⟨439136111744112220000000, 0⟩, ⟨439136232280848340000000, 0⟩)
  | .score .first => (⟨0, 1855335188802501282210076⟩, ⟨0, 1855334680551971304062008⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4215707829896144064000000⟩, ⟨0, 4215706672743477312000000⟩)
  | .residual .second => (⟨4215706672743477312000000, 0⟩, ⟨4215707829896144064000000, 0⟩)
  | .score .third => (⟨0, 717432533218523927452730⟩, ⟨0, 717432358578293933082020⟩)
  | .residual .third => (⟨717432358578293933082020, 0⟩, ⟨717432533218523927452730, 0⟩)
  | .score .fourth => (⟨4325136098884709437425226, 0⟩, ⟨4325137265590085431066732, 0⟩)
  | .residual .fourth => (⟨22723915456844162551208, 0⟩, ⟨22723923935763618174740, 0⟩)
  | .score .fifth => (⟨2002144080262864824109150, 0⟩, ⟨2002144608920094676405720, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0179_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0179 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0179_first hr
  · exact w150D6Samples0179_second hr
  · exact w150D6Samples0179_third hr
  · exact w150D6Samples0179_fourth hr
  · exact w150D6Samples0179_fifth hr

theorem w150D6Charge0179_checked :
    blockCheck w150D6Packet0179 w150D6Samples0179 MeshSide.shared 20000000 w150D6Charge0179 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0179_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0179 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0179 b :=
  blockPrices_sound w150D6Charge0179_checked w150D6Charge0179_columns hb

theorem w150D6Charge0179_peak :
    packetPeaks w150D6Packet0179 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0179_checked w150D6Charge0179_columns (by decide)

def w150D6Charge0180 : Component → Lanes × Lanes
  | .rough => (⟨468622199921709620000000, 0⟩, ⟨468622340332917400000000, 0⟩)
  | .score .first => (⟨0, 1964494654958192999271880⟩, ⟨0, 1964494066446668462363108⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4498774467196007040000000⟩, ⟨0, 4498773119248412352000000⟩)
  | .residual .second => (⟨4498773119248412352000000, 0⟩, ⟨4498774467196007040000000, 0⟩)
  | .score .third => (⟨0, 426403425956523955127948⟩, ⟨0, 426403300421321683102246⟩)
  | .residual .third => (⟨426403300421321683102246, 0⟩, ⟨426403425956523955127948, 0⟩)
  | .score .fourth => (⟨4303758921325710492283400, 0⟩, ⟨4303760208795806839200712, 0⟩)
  | .residual .fourth => (⟨195014197922701859716600, 0⟩, ⟨195014258400200200799288, 0⟩)
  | .score .fifth => (⟨1818406660340225683074548, 0⟩, ⟨1818407203093279508304304, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0180_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0180 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0180_first hr
  · exact w150D6Samples0180_second hr
  · exact w150D6Samples0180_third hr
  · exact w150D6Samples0180_fourth hr
  · exact w150D6Samples0180_fifth hr

theorem w150D6Charge0180_checked :
    blockCheck w150D6Packet0180 w150D6Samples0180 MeshSide.shared 20000000 w150D6Charge0180 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0180_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0180 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0180 b :=
  blockPrices_sound w150D6Charge0180_checked w150D6Charge0180_columns hb

theorem w150D6Charge0180_peak :
    packetPeaks w150D6Packet0180 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0180_checked w150D6Charge0180_columns (by decide)

def w150D6Charge0181 : Component → Lanes × Lanes
  | .rough => (⟨527171389957227140000000, 0⟩, ⟨527171574623537460000000, 0⟩)
  | .score .first => (⟨0, 1900273756783368672880284⟩, ⟨0, 1900273088102093893420946⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4280276496410756160000000⟩, ⟨0, 4280274988848476784000000⟩)
  | .residual .second => (⟨4280274988848476784000000, 0⟩, ⟨4280276496410756160000000, 0⟩)
  | .score .third => (⟨24624012037024157408640, 335738094724620635791138⟩, ⟨24624021111411160584720, 335737979948704448343710⟩)
  | .residual .third => (⟨335737979948704448343710, 0⟩, ⟨335738094724620635791138, 0⟩)
  | .score .fourth => (⟨5015484795259791769515912, 0⟩, ⟨5015486545696785138894388, 0⟩)
  | .residual .fourth => (⟨251346169907579732098208, 0⟩, ⟨251346262260154221513484, 0⟩)
  | .score .fifth => (⟨1918451080682793459099460, 0⟩, ⟨1918451749307125706754176, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0181_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0181 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0181_first hr
  · exact w150D6Samples0181_second hr
  · exact w150D6Samples0181_third hr
  · exact w150D6Samples0181_fourth hr
  · exact w150D6Samples0181_fifth hr

theorem w150D6Charge0181_checked :
    blockCheck w150D6Packet0181 w150D6Samples0181 MeshSide.shared 20000000 w150D6Charge0181 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0181_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0181 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0181 b :=
  blockPrices_sound w150D6Charge0181_checked w150D6Charge0181_columns hb

theorem w150D6Charge0181_peak :
    packetPeaks w150D6Packet0181 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0181_checked w150D6Charge0181_columns (by decide)

def w150D6Charge0182 : Component → Lanes × Lanes
  | .rough => (⟨378937696786424100000000, 0⟩, ⟨378937797199668080000000, 0⟩)
  | .score .first => (⟨0, 1235022232745232973144752⟩, ⟨0, 1235021906428595779784570⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2728352139837610176000000⟩, ⟨0, 2728351416862253520000000⟩)
  | .residual .second => (⟨2728351416862253520000000, 0⟩, ⟨2728352139837610176000000, 0⟩)
  | .score .third => (⟨0, 308615355172401821582500⟩, ⟨0, 308615294229124087636672⟩)
  | .residual .third => (⟨308615294229124087636672, 0⟩, ⟨308615355172401821582500, 0⟩)
  | .score .fourth => (⟨3830125691648665925880538, 0⟩, ⟨3830126687427125748641660, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1472542746815401942774086, 0⟩, ⟨1472543117475039922727404, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0182_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0182 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0182_first hr
  · exact w150D6Samples0182_second hr
  · exact w150D6Samples0182_third hr
  · exact w150D6Samples0182_fourth hr
  · exact w150D6Samples0182_fifth hr

theorem w150D6Charge0182_checked :
    blockCheck w150D6Packet0182 w150D6Samples0182 MeshSide.shared 20000000 w150D6Charge0182 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0182_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0182 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0182 b :=
  blockPrices_sound w150D6Charge0182_checked w150D6Charge0182_columns hb

theorem w150D6Charge0182_peak :
    packetPeaks w150D6Packet0182 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0182_checked w150D6Charge0182_columns (by decide)

def w150D6Charge0183 : Component → Lanes × Lanes
  | .rough => (⟨735703696601543780000000, 0⟩, ⟨735704099335271400000000, 0⟩)
  | .score .first => (⟨0, 2858164503270005991517984⟩, ⟨0, 2858163183156099631402296⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6028288619021728032000000⟩, ⟨0, 6028285839731080032000000⟩)
  | .residual .second => (⟨6028285839731080032000000, 0⟩, ⟨6028288619021728032000000, 0⟩)
  | .score .third => (⟨8442220140403662412476, 748045166673182837212610⟩, ⟨8442223371176879376400, 748044896557341465372498⟩)
  | .residual .third => (⟨748044896557341465372498, 0⟩, ⟨748045166673182837212610, 0⟩)
  | .score .fourth => (⟨6794473354118854264472146, 0⟩, ⟨6794477265499131377601100, 0⟩)
  | .residual .fourth => (⟨363465563585607875807630, 0⟩, ⟨363465684451410997698330, 0⟩)
  | .score .fifth => (⟨2923335216300032064540356, 0⟩, ⟨2923336716030535215223654, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0183_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0183 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0183_first hr
  · exact w150D6Samples0183_second hr
  · exact w150D6Samples0183_third hr
  · exact w150D6Samples0183_fourth hr
  · exact w150D6Samples0183_fifth hr

theorem w150D6Charge0183_checked :
    blockCheck w150D6Packet0183 w150D6Samples0183 MeshSide.shared 20000000 w150D6Charge0183 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0183_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0183 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0183 b :=
  blockPrices_sound w150D6Charge0183_checked w150D6Charge0183_columns hb

theorem w150D6Charge0183_peak :
    packetPeaks w150D6Packet0183 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0183_checked w150D6Charge0183_columns (by decide)

def w150D6Charge0184 : Component → Lanes × Lanes
  | .rough => (⟨787531899356195080000000, 0⟩, ⟨787532125274082200000000, 0⟩)
  | .score .first => (⟨0, 3611540481608023305070800⟩, ⟨0, 3611539446356503359225720⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7560308402631189120000000⟩, ⟨0, 7560306233819472768000000⟩)
  | .residual .second => (⟨7560306233819472768000000, 0⟩, ⟨7560308402631189120000000, 0⟩)
  | .score .third => (⟨0, 1015608809469852900720360⟩, ⟨0, 1015608535381467802691844⟩)
  | .residual .third => (⟨1015608535381467802691844, 0⟩, ⟨1015608809469852900720360, 0⟩)
  | .score .fourth => (⟨6705592050003583220581412, 0⟩, ⟨6705593957762044199804680, 0⟩)
  | .residual .fourth => (⟨854714183815889547418588, 0⟩, ⟨854714444869144920195320, 0⟩)
  | .score .fifth => (⟨3269972201986938830618848, 0⟩, ⟨3269973123850529098125020, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0184_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0184 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0184_first hr
  · exact w150D6Samples0184_second hr
  · exact w150D6Samples0184_third hr
  · exact w150D6Samples0184_fourth hr
  · exact w150D6Samples0184_fifth hr

theorem w150D6Charge0184_checked :
    blockCheck w150D6Packet0184 w150D6Samples0184 MeshSide.shared 20000000 w150D6Charge0184 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0184_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0184 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0184 b :=
  blockPrices_sound w150D6Charge0184_checked w150D6Charge0184_columns hb

theorem w150D6Charge0184_peak :
    packetPeaks w150D6Packet0184 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0184_checked w150D6Charge0184_columns (by decide)

def w150D6Charge0185 : Component → Lanes × Lanes
  | .rough => (⟨1119474716762637000000000, 0⟩, ⟨1119475116301479360000000, 0⟩)
  | .score .first => (⟨0, 4489723339619545895365330⟩, ⟨0, 4489721748282519947333410⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9131818259224383408000000⟩, ⟨0, 9131815027652984688000000⟩)
  | .residual .second => (⟨9131815027652984688000000, 0⟩, ⟨9131818259224383408000000, 0⟩)
  | .score .third => (⟨0, 1021768655520306818329790⟩, ⟨0, 1021768299105948038907178⟩)
  | .residual .third => (⟨1021768299105948038907178, 0⟩, ⟨1021768655520306818329790, 0⟩)
  | .score .fourth => (⟨9824840711299682445637738, 0⟩, ⟨9824844221798913734271326, 0⟩)
  | .residual .fourth => (⟨563199792695532120346498, 0⟩, ⟨563199983548027172032318, 0⟩)
  | .score .fifth => (⟨4316576318851015360064278, 0⟩, ⟨4316577852782451624191118, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0185_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0185 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0185_first hr
  · exact w150D6Samples0185_second hr
  · exact w150D6Samples0185_third hr
  · exact w150D6Samples0185_fourth hr
  · exact w150D6Samples0185_fifth hr

theorem w150D6Charge0185_checked :
    blockCheck w150D6Packet0185 w150D6Samples0185 MeshSide.shared 20000000 w150D6Charge0185 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0185_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0185 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0185 b :=
  blockPrices_sound w150D6Charge0185_checked w150D6Charge0185_columns hb

theorem w150D6Charge0185_peak :
    packetPeaks w150D6Packet0185 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0185_checked w150D6Charge0185_columns (by decide)

def w150D6Charge0186 : Component → Lanes × Lanes
  | .rough => (⟨1409121157098558080000000, 0⟩, ⟨1409121776334932260000000, 0⟩)
  | .score .first => (⟨0, 6523950404813786926019054⟩, ⟨0, 6523947570046336963633748⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 12682061843836237008000000⟩, ⟨0, 12682056327595231968000000⟩)
  | .residual .second => (⟨12682056327595231968000000, 0⟩, ⟨12682061843836237008000000, 0⟩)
  | .score .third => (⟨0, 1619576861446885603106326⟩, ⟨0, 1619576177129111684161196⟩)
  | .residual .third => (⟨1619576177129111684161196, 0⟩, ⟨1619576861446885603106326, 0⟩)
  | .score .fourth => (⟨11096850661973480099558712, 0⟩, ⟨11096855561375924654592006, 0⟩)
  | .residual .fourth => (⟨2078419891896163897645788, 0⟩, ⟨2078420758652148665207904, 0⟩)
  | .score .fifth => (⟨5609978075171263438733020, 0⟩, ⟨5609980519018683784182964, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0186_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0186 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0186_first hr
  · exact w150D6Samples0186_second hr
  · exact w150D6Samples0186_third hr
  · exact w150D6Samples0186_fourth hr
  · exact w150D6Samples0186_fifth hr

theorem w150D6Charge0186_checked :
    blockCheck w150D6Packet0186 w150D6Samples0186 MeshSide.shared 20000000 w150D6Charge0186 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0186_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0186 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0186 b :=
  blockPrices_sound w150D6Charge0186_checked w150D6Charge0186_columns hb

theorem w150D6Charge0186_peak :
    packetPeaks w150D6Packet0186 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0186_checked w150D6Charge0186_columns (by decide)

def w150D6Charge0187 : Component → Lanes × Lanes
  | .rough => (⟨1161386626348827860000000, 0⟩, ⟨1161387214799912680000000, 0⟩)
  | .score .first => (⟨0, 5153583611439315512771642⟩, ⟨0, 5153581117820670024523356⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9407518042038676176000000⟩, ⟨0, 9407513517999822912000000⟩)
  | .residual .second => (⟨9407513517999822912000000, 0⟩, ⟨9407518042038676176000000, 0⟩)
  | .score .third => (⟨0, 1368111397183528324882628⟩, ⟨0, 1368110852803886390440962⟩)
  | .residual .third => (⟨1368110852803886390440962, 0⟩, ⟨1368111397183528324882628, 0⟩)
  | .score .fourth => (⟨9131920534573488039833776, 0⟩, ⟨9131925172896494146830352, 0⟩)
  | .residual .fourth => (⟨783621491981992744990160, 0⟩, ⟨783621705852170409635936, 0⟩)
  | .score .fifth => (⟨4656205327075902084633008, 0⟩, ⟨4656207560118540351829728, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0187_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0187 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0187_first hr
  · exact w150D6Samples0187_second hr
  · exact w150D6Samples0187_third hr
  · exact w150D6Samples0187_fourth hr
  · exact w150D6Samples0187_fifth hr

theorem w150D6Charge0187_checked :
    blockCheck w150D6Packet0187 w150D6Samples0187 MeshSide.shared 20000000 w150D6Charge0187 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0187_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0187 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0187 b :=
  blockPrices_sound w150D6Charge0187_checked w150D6Charge0187_columns hb

theorem w150D6Charge0187_peak :
    packetPeaks w150D6Packet0187 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0187_checked w150D6Charge0187_columns (by decide)

def w150D6Charge0188 : Component → Lanes × Lanes
  | .rough => (⟨577883338031672860000000, 0⟩, ⟨577883842204921480000000, 0⟩)
  | .score .first => (⟨0, 2527569953575083707449130⟩, ⟨0, 2527567757154717019961132⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4220385435998456592000000⟩, ⟨0, 4220381713126672512000000⟩)
  | .residual .second => (⟨4220381713126672512000000, 0⟩, ⟨4220385435998456592000000, 0⟩)
  | .score .third => (⟨0, 595041182060127520678784⟩, ⟨0, 595040639335555306221678⟩)
  | .residual .third => (⟨595040639335555306221678, 0⟩, ⟨595041182060127520678784, 0⟩)
  | .score .fourth => (⟨4266201335136816887393834, 0⟩, ⟨4266205130904486942578080, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2222177538681664377238208, 0⟩, ⟨2222179503651930658123740, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0188_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0188 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0188_first hr
  · exact w150D6Samples0188_second hr
  · exact w150D6Samples0188_third hr
  · exact w150D6Samples0188_fourth hr
  · exact w150D6Samples0188_fifth hr

theorem w150D6Charge0188_checked :
    blockCheck w150D6Packet0188 w150D6Samples0188 MeshSide.shared 20000000 w150D6Charge0188 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0188_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0188 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0188 b :=
  blockPrices_sound w150D6Charge0188_checked w150D6Charge0188_columns hb

theorem w150D6Charge0188_peak :
    packetPeaks w150D6Packet0188 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0188_checked w150D6Charge0188_columns (by decide)

def w150D6Charge0189 : Component → Lanes × Lanes
  | .rough => (⟨57156745057711340000000, 0⟩, ⟨57156785074825060000000, 0⟩)
  | .score .first => (⟨0, 223697133947124725827788⟩, ⟨0, 223696977616580321617312⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 548705136718320576000000⟩, ⟨0, 548704752554028864000000⟩)
  | .residual .second => (⟨548704752554028864000000, 0⟩, ⟨548705136718320576000000, 0⟩)
  | .score .third => (⟨0, 175558455706399116457386⟩, ⟨0, 175558339090798286991416⟩)
  | .residual .third => (⟨175558339090798286991416, 0⟩, ⟨175558455706399116457386, 0⟩)
  | .score .fourth => (⟨696682312255430839379460, 0⟩, ⟨696682794234134827124558, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨342497013572971204970450, 0⟩, ⟨342497247457675734573016, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0189_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0189 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0189_first hr
  · exact w150D6Samples0189_second hr
  · exact w150D6Samples0189_third hr
  · exact w150D6Samples0189_fourth hr
  · exact w150D6Samples0189_fifth hr

theorem w150D6Charge0189_checked :
    blockCheck w150D6Packet0189 w150D6Samples0189 MeshSide.shared 20000000 w150D6Charge0189 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0189_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0189 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0189 b :=
  blockPrices_sound w150D6Charge0189_checked w150D6Charge0189_columns hb

theorem w150D6Charge0189_peak :
    packetPeaks w150D6Packet0189 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0189_checked w150D6Charge0189_columns (by decide)

def w150D6Charge0190 : Component → Lanes × Lanes
  | .rough => (⟨312055133219161320000000, 0⟩, ⟨312055211356855100000000, 0⟩)
  | .score .first => (⟨0, 919806551241527958581280⟩, ⟨0, 919806318919860012062836⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2276813095969336512000000⟩, ⟨0, 2276812521568898304000000⟩)
  | .residual .second => (⟨2276812521568898304000000, 0⟩, ⟨2276813095969336512000000, 0⟩)
  | .score .third => (⟨0, 444766388121079440318656⟩, ⟨0, 444766269189105099203958⟩)
  | .residual .third => (⟨444766269189105099203958, 0⟩, ⟨444766388121079440318656, 0⟩)
  | .score .fourth => (⟨3634404939328761082173054, 0⟩, ⟨3634405854516399135535068, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1416561095559043113170546, 0⟩, ⟨1416561457186356609042354, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0190_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0190 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0190_first hr
  · exact w150D6Samples0190_second hr
  · exact w150D6Samples0190_third hr
  · exact w150D6Samples0190_fourth hr
  · exact w150D6Samples0190_fifth hr

theorem w150D6Charge0190_checked :
    blockCheck w150D6Packet0190 w150D6Samples0190 MeshSide.shared 20000000 w150D6Charge0190 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0190_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0190 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0190 b :=
  blockPrices_sound w150D6Charge0190_checked w150D6Charge0190_columns hb

theorem w150D6Charge0190_peak :
    packetPeaks w150D6Packet0190 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0190_checked w150D6Charge0190_columns (by decide)

def w150D6Charge0191 : Component → Lanes × Lanes
  | .rough => (⟨269040223785470880000000, 0⟩, ⟨269040266751937240000000, 0⟩)
  | .score .first => (⟨0, 781199113397617335320972⟩, ⟨0, 781198988014826370634744⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1937089920613948128000000⟩, ⟨0, 1937089611255390336000000⟩)
  | .residual .second => (⟨1937089611255390336000000, 0⟩, ⟨1937089920613948128000000, 0⟩)
  | .score .third => (⟨0, 343738781100385942222584⟩, ⟨0, 343738712494972824265820⟩)
  | .residual .third => (⟨343738712494972824265820, 0⟩, ⟨343738781100385942222584, 0⟩)
  | .score .fourth => (⟨3107820627908820334621628, 0⟩, ⟨3107821136837916374621840, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1185066584723312012247468, 0⟩, ⟨1185066786841194429660716, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0191_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0191 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0191_first hr
  · exact w150D6Samples0191_second hr
  · exact w150D6Samples0191_third hr
  · exact w150D6Samples0191_fourth hr
  · exact w150D6Samples0191_fifth hr

theorem w150D6Charge0191_checked :
    blockCheck w150D6Packet0191 w150D6Samples0191 MeshSide.shared 20000000 w150D6Charge0191 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0191_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0191 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0191 b :=
  blockPrices_sound w150D6Charge0191_checked w150D6Charge0191_columns hb

theorem w150D6Charge0191_peak :
    packetPeaks w150D6Packet0191 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0191_checked w150D6Charge0191_columns (by decide)

def w150D6Charge0192 : Component → Lanes × Lanes
  | .rough => (⟨341029722676924280000000, 0⟩, ⟨341029802228080280000000, 0⟩)
  | .score .first => (⟨0, 747347860378610395803044⟩, ⟨0, 747347690544969823441514⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1857435945623191488000000⟩, ⟨0, 1857435524009907600000000⟩)
  | .residual .second => (⟨1857435524009907600000000, 0⟩, ⟨1857435945623191488000000, 0⟩)
  | .score .third => (⟨5220770003327814692590, 187339540520221748904836⟩, ⟨5220771605275551349738, 187339496099650894826342⟩)
  | .residual .third => (⟨187339496099650894826342, 0⟩, ⟨187339540520221748904836, 0⟩)
  | .score .fourth => (⟨3958313500813225703162864, 0⟩, ⟨3958314429384765792275474, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1288014019246145316404156, 0⟩, ⟨1288014320476207222904798, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0192_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0192 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0192_first hr
  · exact w150D6Samples0192_second hr
  · exact w150D6Samples0192_third hr
  · exact w150D6Samples0192_fourth hr
  · exact w150D6Samples0192_fifth hr

theorem w150D6Charge0192_checked :
    blockCheck w150D6Packet0192 w150D6Samples0192 MeshSide.shared 20000000 w150D6Charge0192 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0192_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0192 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0192 b :=
  blockPrices_sound w150D6Charge0192_checked w150D6Charge0192_columns hb

theorem w150D6Charge0192_peak :
    packetPeaks w150D6Packet0192 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0192_checked w150D6Charge0192_columns (by decide)

def w150D6ChargePage012 : Component → Lanes × Lanes
  | .rough => (⟨9110231838853308580000000, 0⟩, ⟨9110235573255955980000000, 0⟩)
  | .score .first => (⟨0, 36850903046790204908651056⟩, ⟨0, 36850888028514619186899100⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 76128072569620141920000000⟩, ⟨0, 76128042397309948992000000⟩)
  | .residual .second => (⟨76128042397309948992000000, 0⟩, ⟨76128072569620141920000000, 0⟩)
  | .score .third => (⟨49318425074350915139090, 10118700211164515717330134⟩, ⟨49318446853026645204700, 10118696440686756111962732⟩)
  | .residual .third => (⟨10118696440686756111962732, 0⟩, ⟨10118700211164515717330134, 0⟩)
  | .score .fourth => (⟨82066881673846348180340762, 0⟩, ⟨82066914509951905324010580, 0⟩)
  | .residual .fourth => (⟨5112505207262311940574680, 0⟩, ⟨5112507021969020205257320, 0⟩)
  | .score .fifth => (⟨36806372585587729588839864, 0⟩, ⟨36806387284802324452891676, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage012_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page012.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage012 b := by
  have h1 := w150D6Charge0177_price hb
  have h2 := w150D6Charge0178_price hb
  have h3 := w150D6Charge0179_price hb
  have h4 := w150D6Charge0180_price hb
  have h5 := w150D6Charge0181_price hb
  have h6 := w150D6Charge0182_price hb
  have h7 := w150D6Charge0183_price hb
  have h8 := w150D6Charge0184_price hb
  have h9 := w150D6Charge0185_price hb
  have h10 := w150D6Charge0186_price hb
  have h11 := w150D6Charge0187_price hb
  have h12 := w150D6Charge0188_price hb
  have h13 := w150D6Charge0189_price hb
  have h14 := w150D6Charge0190_price hb
  have h15 := w150D6Charge0191_price hb
  have h16 := w150D6Charge0192_price hb
  simp only [w150D6Page012, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage012_peak :
    packetPeaks (w150D6Page012.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page012, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0177_peak, w150D6Charge0178_peak, w150D6Charge0179_peak, w150D6Charge0180_peak, w150D6Charge0181_peak, w150D6Charge0182_peak, w150D6Charge0183_peak, w150D6Charge0184_peak, w150D6Charge0185_peak, w150D6Charge0186_peak, w150D6Charge0187_peak, w150D6Charge0188_peak, w150D6Charge0189_peak, w150D6Charge0190_peak, w150D6Charge0191_peak, w150D6Charge0192_peak]


end Goldbach.DS7.Finite
