import Goldbach.DoubleSieve7Data150DegreeD5Page005
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0013
import Goldbach.DoubleSieve7Data150SamplesD5Part0014
import Goldbach.DoubleSieve7Data150SamplesD5Part0015
import Goldbach.DoubleSieve7Data150SamplesD5Part0016
import Goldbach.DoubleSieve7Data150SamplesD5Part0017

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0065 : Component → Lanes × Lanes
  | .rough => (⟨100789342746530902900000000, 0⟩, ⟨100789423959853740100000000, 0⟩)
  | .score .first => (⟨42518864962297752275953414, 0⟩, ⟨42518899079655949113123174, 0⟩)
  | .residual .first => (⟨42518864962297752275953414, 0⟩, ⟨42518899079655949113123174, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨46980203654037446584751786, 1381445736615927250820370⟩, ⟨46980239139177403187839636, 1381445268531556928860620⟩)
  | .residual .third => (⟨16308122272948946290062248, 0⟩, ⟨16308134375123060796103908, 0⟩)
  | .score .fourth => (⟨73286387713660502571092782, 0⟩, ⟨73286446482708511475910332, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨66357070186975836533415430, 0⟩, ⟨66357125197624471877612410, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0065_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0065 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0065_first hr
  · exact w150D5Samples0065_second hr
  · exact w150D5Samples0065_third hr
  · exact w150D5Samples0065_fourth hr
  · exact w150D5Samples0065_fifth hr

theorem w150D5Charge0065_checked :
    blockCheck w150D5Packet0065 w150D5Samples0065 MeshSide.shared 20000000 w150D5Charge0065 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0065_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0065 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0065 b :=
  blockPrices_sound w150D5Charge0065_checked w150D5Charge0065_columns hb

theorem w150D5Charge0065_peak :
    packetPeaks w150D5Packet0065 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0065_checked w150D5Charge0065_columns (by decide)

def w150D5Charge0066 : Component → Lanes × Lanes
  | .rough => (⟨59228394580867320780000000, 0⟩, ⟨59228468889501514020000000, 0⟩)
  | .score .first => (⟨12756795232850404238290818, 0⟩, ⟨12756811237674393544321062, 0⟩)
  | .residual .first => (⟨12756795232850404238290818, 0⟩, ⟨12756811237674393544321062, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨43282197682552876011562806, 0⟩, ⟨43282251984902575546913154, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨21717180675535291122689352, 0⟩, ⟨21717207922163296943290968, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨21679067203622503001767422, 0⟩, ⟨21679094402432902719019098, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0066_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0066 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0066_first hr
  · exact w150D5Samples0066_second hr
  · exact w150D5Samples0066_third hr
  · exact w150D5Samples0066_fourth hr
  · exact w150D5Samples0066_fifth hr

theorem w150D5Charge0066_checked :
    blockCheck w150D5Packet0066 w150D5Samples0066 MeshSide.shared 20000000 w150D5Charge0066 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0066_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0066 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0066 b :=
  blockPrices_sound w150D5Charge0066_checked w150D5Charge0066_columns hb

theorem w150D5Charge0066_peak :
    packetPeaks w150D5Packet0066 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0066_checked w150D5Charge0066_columns (by decide)

def w150D5Charge0067 : Component → Lanes × Lanes
  | .rough => (⟨29280100478581367680000000, 0⟩, ⟨29280111529499638820000000, 0⟩)
  | .score .first => (⟨4875336530392259478086552, 0⟩, ⟨4875338590474473246920798, 0⟩)
  | .residual .first => (⟨4875336530392259478086552, 0⟩, ⟨4875338590474473246920798, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨13062956491518825538669058, 0⟩, ⟨13062960967023511354258842, 0⟩)
  | .residual .third => (⟨1838339146217701156489150, 0⟩, ⟨1838340008733967531673100, 0⟩)
  | .score .fourth => (⟨8060309609434173117749568, 0⟩, ⟨8060313032945987692028582, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨18025590487918411146117458, 0⟩, ⟨18025597746488446913237442, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0067_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0067 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0067_first hr
  · exact w150D5Samples0067_second hr
  · exact w150D5Samples0067_third hr
  · exact w150D5Samples0067_fourth hr
  · exact w150D5Samples0067_fifth hr

theorem w150D5Charge0067_checked :
    blockCheck w150D5Packet0067 w150D5Samples0067 MeshSide.shared 20000000 w150D5Charge0067 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0067_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0067 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0067 b :=
  blockPrices_sound w150D5Charge0067_checked w150D5Charge0067_columns hb

theorem w150D5Charge0067_peak :
    packetPeaks w150D5Packet0067 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0067_checked w150D5Charge0067_columns (by decide)

def w150D5Charge0068 : Component → Lanes × Lanes
  | .rough => (⟨23010825419224506600000000, 0⟩, ⟨23010837729709445180000000, 0⟩)
  | .score .first => (⟨5795145876392322904645148, 0⟩, ⟨5795149378081758060393818, 0⟩)
  | .residual .first => (⟨5795145876392322904645148, 0⟩, ⟨5795149378081758060393818, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨17212266445256039796704264, 0⟩, ⟨17212276007733612050296796, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨15145667885538162952176232, 0⟩, ⟨15145676704427324331313476, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨6118851736659702329604372, 0⟩, ⟨6118854764230202652945726, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0068_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0068 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0068_first hr
  · exact w150D5Samples0068_second hr
  · exact w150D5Samples0068_third hr
  · exact w150D5Samples0068_fourth hr
  · exact w150D5Samples0068_fifth hr

theorem w150D5Charge0068_checked :
    blockCheck w150D5Packet0068 w150D5Samples0068 MeshSide.shared 20000000 w150D5Charge0068 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0068_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0068 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0068 b :=
  blockPrices_sound w150D5Charge0068_checked w150D5Charge0068_columns hb

theorem w150D5Charge0068_peak :
    packetPeaks w150D5Packet0068 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0068_checked w150D5Charge0068_columns (by decide)

def w150D5Charge0069 : Component → Lanes × Lanes
  | .rough => (⟨8071393828471776060000000, 0⟩, ⟨8071397878241160800000000, 0⟩)
  | .score .first => (⟨710512521070709274027472, 1665480023977259519832⟩, ⟨710512878668541861580744, 1665479715786610027854⟩)
  | .residual .first => (⟨710512521070709274027472, 0⟩, ⟨710512878668541861580744, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4869325533592626187695088, 0⟩, ⟨4869327978183512505716176, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨2950340038220702202563930, 0⟩, ⟨2950341521443509576305128, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2957485316509149780532290, 0⟩, ⟨2957486799409256048069088, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0069_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0069 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0069_first hr
  · exact w150D5Samples0069_second hr
  · exact w150D5Samples0069_third hr
  · exact w150D5Samples0069_fourth hr
  · exact w150D5Samples0069_fifth hr

theorem w150D5Charge0069_checked :
    blockCheck w150D5Packet0069 w150D5Samples0069 MeshSide.shared 20000000 w150D5Charge0069 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0069_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0069 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0069 b :=
  blockPrices_sound w150D5Charge0069_checked w150D5Charge0069_columns hb

theorem w150D5Charge0069_peak :
    packetPeaks w150D5Packet0069 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0069_checked w150D5Charge0069_columns (by decide)

def w150D5Charge0070 : Component → Lanes × Lanes
  | .rough => (⟨73519625029054703940000000, 0⟩, ⟨73519671690220145200000000, 0⟩)
  | .score .first => (⟨5063521717469506466263704, 20878938099294281295969504⟩, ⟨5063525983466428151152402, 20878929676199322257309472⟩)
  | .residual .first => (⟨5063521717469506466263704, 0⟩, ⟨5063525983466428151152402, 0⟩)
  | .score .second => (⟨0, 27838509896365984752000000⟩, ⟨0, 27838498665602654736000000⟩)
  | .residual .second => (⟨27838498665602654736000000, 0⟩, ⟨27838509896365984752000000, 0⟩)
  | .score .third => (⟨27575988139146342538426854, 0⟩, ⟨27576009726419233062976838, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨91424851437927622071950514, 0⟩, ⟨91424902488970667196824698, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨15081177729161499980420886, 0⟩, ⟨15081187311660954086744772, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0070_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0070 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0070_first hr
  · exact w150D5Samples0070_second hr
  · exact w150D5Samples0070_third hr
  · exact w150D5Samples0070_fourth hr
  · exact w150D5Samples0070_fifth hr

theorem w150D5Charge0070_checked :
    blockCheck w150D5Packet0070 w150D5Samples0070 MeshSide.shared 20000000 w150D5Charge0070 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0070_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0070 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0070 b :=
  blockPrices_sound w150D5Charge0070_checked w150D5Charge0070_columns hb

theorem w150D5Charge0070_peak :
    packetPeaks w150D5Packet0070 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0070_checked w150D5Charge0070_columns (by decide)

def w150D5Charge0071 : Component → Lanes × Lanes
  | .rough => (⟨61310977019823916840000000, 0⟩, ⟨61310996289285718480000000, 0⟩)
  | .score .first => (⟨453383009342615359150272, 562647043929234097979112⟩, ⟨453383391011846710046478, 562646922006423144969042⟩)
  | .residual .first => (⟨453383009342615359150272, 0⟩, ⟨453383391011846710046478, 0⟩)
  | .score .second => (⟨0, 1125113985692052816000000⟩, ⟨0, 1125113741900838576000000⟩)
  | .residual .second => (⟨1125113741900838576000000, 0⟩, ⟨1125113985692052816000000, 0⟩)
  | .score .third => (⟨29962740403055200585325536, 2250227971384105632⟩, ⟨29962749894262309786493986, 2250227483801677152⟩)
  | .residual .third => (⟨2250227483801677152, 0⟩, ⟨2250227971384105632, 0⟩)
  | .score .fourth => (⟨38653551594541533150291716, 0⟩, ⟨38653563760705034651719078, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨19128999167418485143170270, 0⟩, ⟨19129005517662156893834604, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0071_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0071 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0071_first hr
  · exact w150D5Samples0071_second hr
  · exact w150D5Samples0071_third hr
  · exact w150D5Samples0071_fourth hr
  · exact w150D5Samples0071_fifth hr

theorem w150D5Charge0071_checked :
    blockCheck w150D5Packet0071 w150D5Samples0071 MeshSide.shared 20000000 w150D5Charge0071 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0071_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0071 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0071 b :=
  blockPrices_sound w150D5Charge0071_checked w150D5Charge0071_columns hb

theorem w150D5Charge0071_peak :
    packetPeaks w150D5Packet0071 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0071_checked w150D5Charge0071_columns (by decide)

def w150D5Charge0072 : Component → Lanes × Lanes
  | .rough => (⟨24286764417809228760000000, 0⟩, ⟨24286781910050128600000000, 0⟩)
  | .score .first => (⟨1883228241130923551965070, 1494769547791366473881354⟩, ⟨1883228724553671519178430, 1494767624232764828012898⟩)
  | .residual .first => (⟨1883228241130923551965070, 0⟩, ⟨1883228724553671519178430, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨8832095119359637442629094, 0⟩, ⟨8832101803983804854857018, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨10676416008412121601300480, 0⟩, ⟨10676422941082639403916094, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨16730854400129128969957518, 0⟩, ⟨16730862453153975149063154, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0072_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0072 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0072_first hr
  · exact w150D5Samples0072_second hr
  · exact w150D5Samples0072_third hr
  · exact w150D5Samples0072_fourth hr
  · exact w150D5Samples0072_fifth hr

theorem w150D5Charge0072_checked :
    blockCheck w150D5Packet0072 w150D5Samples0072 MeshSide.shared 20000000 w150D5Charge0072 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0072_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0072 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0072 b :=
  blockPrices_sound w150D5Charge0072_checked w150D5Charge0072_columns hb

theorem w150D5Charge0072_peak :
    packetPeaks w150D5Packet0072 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0072_checked w150D5Charge0072_columns (by decide)

def w150D5Charge0073 : Component → Lanes × Lanes
  | .rough => (⟨60674630414796606900000000, 0⟩, ⟨60674662308352922500000000, 0⟩)
  | .score .first => (⟨954565466142550908395148, 32025055823417738596291392⟩, ⟨954566496925539876439726, 32025041416775785510863456⟩)
  | .residual .first => (⟨954565466142550908395148, 0⟩, ⟨954566496925539876439726, 0⟩)
  | .score .second => (⟨0, 42699960564662145696000000⟩, ⟨0, 42699941355857431728000000⟩)
  | .residual .second => (⟨42699941355857431728000000, 0⟩, ⟨42699960564662145696000000, 0⟩)
  | .score .third => (⟨10240096792523307861341082, 0⟩, ⟨10240104229072867167645824, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨83225697891103353115737822, 0⟩, ⟨83225737323437998127126904, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨12413074362190506513662358, 0⟩, ⟨12413080892556133107771306, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0073_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0073 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0073_first hr
  · exact w150D5Samples0073_second hr
  · exact w150D5Samples0073_third hr
  · exact w150D5Samples0073_fourth hr
  · exact w150D5Samples0073_fifth hr

theorem w150D5Charge0073_checked :
    blockCheck w150D5Packet0073 w150D5Samples0073 MeshSide.shared 20000000 w150D5Charge0073 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0073_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0073 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0073 b :=
  blockPrices_sound w150D5Charge0073_checked w150D5Charge0073_columns hb

theorem w150D5Charge0073_peak :
    packetPeaks w150D5Packet0073 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0073_checked w150D5Charge0073_columns (by decide)

def w150D5Charge0074 : Component → Lanes × Lanes
  | .rough => (⟨53903672307736920140000000, 0⟩, ⟨53903695013237857020000000, 0⟩)
  | .score .first => (⟨1456695610635047070400878, 17864062443164262692147426⟩, ⟨1456695904720195905697914, 17864054598771688279886666⟩)
  | .residual .first => (⟨1456695610635047070400878, 0⟩, ⟨1456695904720195905697914, 0⟩)
  | .score .second => (⟨0, 38292086921122409008000000⟩, ⟨0, 38292069606490557328000000⟩)
  | .residual .second => (⟨38292069606490557328000000, 0⟩, ⟨38292086921122409008000000, 0⟩)
  | .score .third => (⟨3053159753085049164345954, 690416563657107272771466⟩, ⟨3053160291028125086406070, 690416125875764467461966⟩)
  | .residual .third => (⟨690416125875764467461966, 0⟩, ⟨690416563657107272771466, 0⟩)
  | .score .fourth => (⟨74033035294427460830079500, 0⟩, ⟨74033068179299352059713840, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨49716073641462640236491836, 0⟩, ⟨49716095775119077904197528, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0074_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0074 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0074_first hr
  · exact w150D5Samples0074_second hr
  · exact w150D5Samples0074_third hr
  · exact w150D5Samples0074_fourth hr
  · exact w150D5Samples0074_fifth hr

theorem w150D5Charge0074_checked :
    blockCheck w150D5Packet0074 w150D5Samples0074 MeshSide.shared 20000000 w150D5Charge0074 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0074_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0074 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0074 b :=
  blockPrices_sound w150D5Charge0074_checked w150D5Charge0074_columns hb

theorem w150D5Charge0074_peak :
    packetPeaks w150D5Packet0074 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0074_checked w150D5Charge0074_columns (by decide)

def w150D5Charge0075 : Component → Lanes × Lanes
  | .rough => (⟨10871555585369645900000000, 0⟩, ⟨10871559656826345700000000, 0⟩)
  | .score .first => (⟨780920140718447454343776, 3431176799244891870649276⟩, ⟨780920432394401792651766, 3431174584597683260783540⟩)
  | .residual .first => (⟨780920140718447454343776, 0⟩, ⟨780920432394401792651766, 0⟩)
  | .score .second => (⟨0, 11154350361355753408000000⟩, ⟨0, 11154344563200122320000000⟩)
  | .residual .second => (⟨11154344563200122320000000, 0⟩, ⟨11154350361355753408000000, 0⟩)
  | .score .third => (⟨1578942497484621140240448, 4884711179889253558890382⟩, ⟨1578943071557890432544686, 4884708404362206317769030⟩)
  | .residual .third => (⟨4884708404362206317769030, 0⟩, ⟨4884711179889253558890382, 0⟩)
  | .score .fourth => (⟨11600093431576205411615806, 11131940507900787371072⟩, ⟨11600098092803888376401626, 11131940050246079986752⟩)
  | .residual .fourth => (⟨2529157191771043693252842, 0⟩, ⟨2529158817486905179406398, 0⟩)
  | .score .fifth => (⟨18597570220608734067624064, 0⟩, ⟨18597577271148965932095852, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0075_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0075 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0075_first hr
  · exact w150D5Samples0075_second hr
  · exact w150D5Samples0075_third hr
  · exact w150D5Samples0075_fourth hr
  · exact w150D5Samples0075_fifth hr

theorem w150D5Charge0075_checked :
    blockCheck w150D5Packet0075 w150D5Samples0075 MeshSide.shared 20000000 w150D5Charge0075 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0075_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0075 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0075 b :=
  blockPrices_sound w150D5Charge0075_checked w150D5Charge0075_columns hb

theorem w150D5Charge0075_peak :
    packetPeaks w150D5Packet0075 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0075_checked w150D5Charge0075_columns (by decide)

def w150D5Charge0076 : Component → Lanes × Lanes
  | .rough => (⟨16600058819944839680000000, 0⟩, ⟨16600074655919611080000000, 0⟩)
  | .score .first => (⟨10931977830565848065380992, 0⟩, ⟨10931988461958621541534652, 0⟩)
  | .residual .first => (⟨10931977830565848065380992, 0⟩, ⟨10931988461958621541534652, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1467738245971077963110640, 3364518806558130437892480⟩, ⟨1467738848113568699183550, 3364515194912783797831254⟩)
  | .residual .third => (⟨12828754779507553900101606, 0⟩, ⟨12828768420403183280243582, 0⟩)
  | .score .fourth => (⟨6798303132960152120065210, 0⟩, ⟨6798309145604154522549926, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨20230449914314016753617370, 0⟩, ⟨20230470343477461837853874, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0076_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0076 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0076_first hr
  · exact w150D5Samples0076_second hr
  · exact w150D5Samples0076_third hr
  · exact w150D5Samples0076_fourth hr
  · exact w150D5Samples0076_fifth hr

theorem w150D5Charge0076_checked :
    blockCheck w150D5Packet0076 w150D5Samples0076 MeshSide.shared 20000000 w150D5Charge0076 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0076_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0076 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0076 b :=
  blockPrices_sound w150D5Charge0076_checked w150D5Charge0076_columns hb

theorem w150D5Charge0076_peak :
    packetPeaks w150D5Packet0076 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0076_checked w150D5Charge0076_columns (by decide)

def w150D5Charge0077 : Component → Lanes × Lanes
  | .rough => (⟨8338264259947786400000000, 0⟩, ⟨8338272258207393580000000, 0⟩)
  | .score .first => (⟨5682360740041836491035688, 0⟩, ⟨5682366653085513156994834, 0⟩)
  | .residual .first => (⟨5682360740041836491035688, 0⟩, ⟨5682366653085513156994834, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨358412424078517745991448, 4968127794139371396386576⟩, ⟨358412549746653262806176, 4968121959742224554804758⟩)
  | .residual .third => (⟨10292070275705543299848998, 0⟩, ⟨10292081897478231290575234, 0⟩)
  | .score .fourth => (⟨1441234683103437471751656, 0⟩, ⟨1441235865065870753766450, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨13524172228227491466378658, 0⟩, ⟨13524186459219812055392366, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0077_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0077 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0077_first hr
  · exact w150D5Samples0077_second hr
  · exact w150D5Samples0077_third hr
  · exact w150D5Samples0077_fourth hr
  · exact w150D5Samples0077_fifth hr

theorem w150D5Charge0077_checked :
    blockCheck w150D5Packet0077 w150D5Samples0077 MeshSide.shared 20000000 w150D5Charge0077 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0077_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0077 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0077 b :=
  blockPrices_sound w150D5Charge0077_checked w150D5Charge0077_columns hb

theorem w150D5Charge0077_peak :
    packetPeaks w150D5Packet0077 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0077_checked w150D5Charge0077_columns (by decide)

def w150D5Charge0078 : Component → Lanes × Lanes
  | .rough => (⟨19919813479909231600000000, 0⟩, ⟨19919825229164933480000000, 0⟩)
  | .score .first => (⟨10890648709820075266663016, 0⟩, ⟨10890654639818610717141748, 0⟩)
  | .residual .first => (⟨10890648709820075266663016, 0⟩, ⟨10890654639818610717141748, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨10704184034269583547379444, 0⟩, ⟨10704193304757371434166830, 0⟩)
  | .residual .third => (⟨2949403443455756894068968, 0⟩, ⟨2949404148365184565640520, 0⟩)
  | .score .fourth => (⟨13226190096653455732074668, 0⟩, ⟨13226199069658506584111088, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨12047681444334314177414540, 0⟩, ⟨12047685767392039999909730, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0078_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0078 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0078_first hr
  · exact w150D5Samples0078_second hr
  · exact w150D5Samples0078_third hr
  · exact w150D5Samples0078_fourth hr
  · exact w150D5Samples0078_fifth hr

theorem w150D5Charge0078_checked :
    blockCheck w150D5Packet0078 w150D5Samples0078 MeshSide.shared 20000000 w150D5Charge0078 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0078_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0078 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0078 b :=
  blockPrices_sound w150D5Charge0078_checked w150D5Charge0078_columns hb

theorem w150D5Charge0078_peak :
    packetPeaks w150D5Packet0078 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0078_checked w150D5Charge0078_columns (by decide)

def w150D5Charge0079 : Component → Lanes × Lanes
  | .rough => (⟨7328090589681231460000000, 0⟩, ⟨7328095428374289120000000, 0⟩)
  | .score .first => (⟨4061807165717795609129366, 0⟩, ⟨4061809780140239400286784, 0⟩)
  | .residual .first => (⟨4061807165717795609129366, 0⟩, ⟨4061809780140239400286784, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1756235130006048188542248, 919805662694067239046360⟩, ⟨1756236387232604211088868, 919805115999448699094904⟩)
  | .residual .third => (⟨4021162977662076028066636, 0⟩, ⟨4021165431134336490256076, 0⟩)
  | .score .fourth => (⟨3058345991571510542929402, 0⟩, ⟨3058348022238852013438408, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨7263400919054211014433114, 0⟩, ⟨7263405558286948534711260, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0079_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0079 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0079_first hr
  · exact w150D5Samples0079_second hr
  · exact w150D5Samples0079_third hr
  · exact w150D5Samples0079_fourth hr
  · exact w150D5Samples0079_fifth hr

theorem w150D5Charge0079_checked :
    blockCheck w150D5Packet0079 w150D5Samples0079 MeshSide.shared 20000000 w150D5Charge0079 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0079_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0079 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0079 b :=
  blockPrices_sound w150D5Charge0079_checked w150D5Charge0079_columns hb

theorem w150D5Charge0079_peak :
    packetPeaks w150D5Packet0079 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0079_checked w150D5Charge0079_columns (by decide)

def w150D5Charge0080 : Component → Lanes × Lanes
  | .rough => (⟨1278102792358559880000000, 0⟩, ⟨1278103462147039460000000, 0⟩)
  | .score .first => (⟨429261524730175334645940, 0⟩, ⟨429261746982268967102742, 0⟩)
  | .residual .first => (⟨429261524730175334645940, 0⟩, ⟨429261746982268967102742, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1052112984597481928080270, 0⟩, ⟨1052113534211284066831812, 0⟩)
  | .residual .third => (⟨170313778395603152640, 0⟩, ⟨170313778748356167264, 0⟩)
  | .score .fourth => (⟨1002230519737356340415354, 0⟩, ⟨1002231035833535214073192, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨333467961883840249227482, 0⟩, ⟨333468138687831762386438, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0080_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0080 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0080_first hr
  · exact w150D5Samples0080_second hr
  · exact w150D5Samples0080_third hr
  · exact w150D5Samples0080_fourth hr
  · exact w150D5Samples0080_fifth hr

theorem w150D5Charge0080_checked :
    blockCheck w150D5Packet0080 w150D5Samples0080 MeshSide.shared 20000000 w150D5Charge0080 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0080_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0080 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0080 b :=
  blockPrices_sound w150D5Charge0080_checked w150D5Charge0080_columns hb

theorem w150D5Charge0080_peak :
    packetPeaks w150D5Packet0080 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0080_checked w150D5Charge0080_columns (by decide)

def w150D5ChargePage005 : Component → Lanes × Lanes
  | .rough => (⟨558411611770108545520000000, 0⟩, ⟨558411977888591883140000000, 0⟩)
  | .score .first => (⟨109245025279318269748377254, 76258315236865752286437896⟩, ⟨109245113379612453564567072, 76258280302299453891852928⟩)
  | .residual .first => (⟨109245025279318269748377254, 0⟩, ⟨109245113379612453564567072, 0⟩)
  | .score .second => (⟨0, 121110021729198345680000000⟩, ⟨0, 121109967933051604688000000⟩)
  | .residual .second => (⟨121109967933051604688000000, 0⟩, ⟨121110021729198345680000000, 0⟩)
  | .score .third => (⟨221988655330534682224796020, 16209027993781828539913266⟩, ⟨221988819717406326710026262, 16209014319651468567499684⟩)
  | .residual .third => (⟨53813149989741427758698394, 0⟩, ⟨53813194588791044526427164, 0⟩)
  | .score .fourth => (⟨456299836004403040354483992, 11131940507900787371072⟩, ⟨456300101588389128922489790, 11131940050246079986752⟩)
  | .residual .fourth => (⟨2529157191771043693252842, 0⟩, ⟨2529158817486905179406398, 0⟩)
  | .score .fifth => (⟨300204986920470471363835068, 0⟩, ⟨300205184398550637474844648, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D5ChargePage005_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page005.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage005 b := by
  have h1 := w150D5Charge0065_price hb
  have h2 := w150D5Charge0066_price hb
  have h3 := w150D5Charge0067_price hb
  have h4 := w150D5Charge0068_price hb
  have h5 := w150D5Charge0069_price hb
  have h6 := w150D5Charge0070_price hb
  have h7 := w150D5Charge0071_price hb
  have h8 := w150D5Charge0072_price hb
  have h9 := w150D5Charge0073_price hb
  have h10 := w150D5Charge0074_price hb
  have h11 := w150D5Charge0075_price hb
  have h12 := w150D5Charge0076_price hb
  have h13 := w150D5Charge0077_price hb
  have h14 := w150D5Charge0078_price hb
  have h15 := w150D5Charge0079_price hb
  have h16 := w150D5Charge0080_price hb
  simp only [w150D5Page005, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage005_peak :
    packetPeaks (w150D5Page005.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page005, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0065_peak, w150D5Charge0066_peak, w150D5Charge0067_peak, w150D5Charge0068_peak, w150D5Charge0069_peak, w150D5Charge0070_peak, w150D5Charge0071_peak, w150D5Charge0072_peak, w150D5Charge0073_peak, w150D5Charge0074_peak, w150D5Charge0075_peak, w150D5Charge0076_peak, w150D5Charge0077_peak, w150D5Charge0078_peak, w150D5Charge0079_peak, w150D5Charge0080_peak]


end Goldbach.DS7.Finite
