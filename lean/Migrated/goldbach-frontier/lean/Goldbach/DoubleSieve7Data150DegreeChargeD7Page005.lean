import Goldbach.DoubleSieve7Data150DegreeD7Page005
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD7Part0026
import Goldbach.DoubleSieve7Data150SamplesD7Part0027
import Goldbach.DoubleSieve7Data150SamplesD7Part0028
import Goldbach.DoubleSieve7Data150SamplesD7Part0029
import Goldbach.DoubleSieve7Data150SamplesD7Part0030
import Goldbach.DoubleSieve7Data150SamplesD7Part0031
import Goldbach.DoubleSieve7Data150SamplesD7Part0032
import Goldbach.DoubleSieve7Data150SamplesD7Part0033

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Charge0065 : Component → Lanes × Lanes
  | .rough => (⟨665907605119380000000, 0⟩, ⟨665907754945520000000, 0⟩)
  | .score .first => (⟨0, 10570015723671448893360⟩, ⟨0, 10570013345467194842340⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 14383607506823232000000⟩, ⟨0, 14383604270578608000000⟩)
  | .residual .second => (⟨14383604270578608000000, 0⟩, ⟨14383607506823232000000, 0⟩)
  | .score .third => (⟨0, 5026758246534548156912⟩, ⟨0, 5026757115537380459028⟩)
  | .residual .third => (⟨5026757115537380459028, 0⟩, ⟨5026758246534548156912, 0⟩)
  | .score .fourth => (⟨24638591977347981398142, 0⟩, ⟨24638597520917543633768, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨7813564727542504941660, 0⟩, ⟨7813566485558532642640, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0065_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0065 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0065_first hr
  · exact w150D7Samples0065_second hr
  · exact w150D7Samples0065_third hr
  · exact w150D7Samples0065_fourth hr
  · exact w150D7Samples0065_fifth hr

theorem w150D7Charge0065_checked :
    blockCheck w150D7Packet0065 w150D7Samples0065 MeshSide.shared 20000000 w150D7Charge0065 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0065_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0065 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0065 b :=
  blockPrices_sound w150D7Charge0065_checked w150D7Charge0065_columns hb

theorem w150D7Charge0065_peak :
    packetPeaks w150D7Packet0065 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0065_checked w150D7Charge0065_columns (by decide)

def w150D7Charge0066 : Component → Lanes × Lanes
  | .rough => (⟨1487637464952540000000, 0⟩, ⟨1487638437728700000000, 0⟩)
  | .score .first => (⟨0, 21765318586436029348110⟩, ⟨0, 21765304353956887429662⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 28562658004391040000000⟩, ⟨0, 28562639327088768000000⟩)
  | .residual .second => (⟨28562639327088768000000, 0⟩, ⟨28562658004391040000000, 0⟩)
  | .score .third => (⟨0, 9223377058162255381620⟩, ⟨0, 9223371026937806402004⟩)
  | .residual .third => (⟨9223371026937806402004, 0⟩, ⟨9223377058162255381620, 0⟩)
  | .score .fourth => (⟨54050851497123397246968, 0⟩, ⟨54050886841339311962040, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨15760072362501241450104, 0⟩, ⟨15760082668118729112120, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0066_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0066 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0066_first hr
  · exact w150D7Samples0066_second hr
  · exact w150D7Samples0066_third hr
  · exact w150D7Samples0066_fourth hr
  · exact w150D7Samples0066_fifth hr

theorem w150D7Charge0066_checked :
    blockCheck w150D7Packet0066 w150D7Samples0066 MeshSide.shared 20000000 w150D7Charge0066 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0066_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0066 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0066 b :=
  blockPrices_sound w150D7Charge0066_checked w150D7Charge0066_columns hb

theorem w150D7Charge0066_peak :
    packetPeaks w150D7Packet0066 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0066_checked w150D7Charge0066_columns (by decide)

def w150D7Charge0067 : Component → Lanes × Lanes
  | .rough => (⟨481286115390980000000, 0⟩, ⟨481286276777860000000, 0⟩)
  | .score .first => (⟨0, 6443690535827778785936⟩, ⟨0, 6443688375103150972048⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 8085609449868048000000⟩, ⟨0, 8085606738568464000000⟩)
  | .residual .second => (⟨8085606738568464000000, 0⟩, ⟨8085609449868048000000, 0⟩)
  | .score .third => (⟨0, 2334861515586537617556⟩, ⟨0, 2334860732651238162708⟩)
  | .residual .third => (⟨2334860732651238162708, 0⟩, ⟨2334861515586537617556, 0⟩)
  | .score .fourth => (⟨17165879069308447023850, 0⟩, ⟨17165884825443055649450, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4550246518731704059236, 0⟩, ⟨4550248044539462490852, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0067_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0067 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0067_first hr
  · exact w150D7Samples0067_second hr
  · exact w150D7Samples0067_third hr
  · exact w150D7Samples0067_fourth hr
  · exact w150D7Samples0067_fifth hr

theorem w150D7Charge0067_checked :
    blockCheck w150D7Packet0067 w150D7Samples0067 MeshSide.shared 20000000 w150D7Charge0067 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0067_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0067 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0067 b :=
  blockPrices_sound w150D7Charge0067_checked w150D7Charge0067_columns hb

theorem w150D7Charge0067_peak :
    packetPeaks w150D7Packet0067 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0067_checked w150D7Charge0067_columns (by decide)

def w150D7Charge0068 : Component → Lanes × Lanes
  | .rough => (⟨597789374655120000000, 0⟩, ⟨597789552834860000000, 0⟩)
  | .score .first => (⟨0, 8746130602109843015558⟩, ⟨0, 8746127995200322265736⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 11477559414429312000000⟩, ⟨0, 11477555993378304000000⟩)
  | .residual .second => (⟨11477555993378304000000, 0⟩, ⟨11477559414429312000000, 0⟩)
  | .score .third => (⟨0, 3706302759724497719236⟩, ⟨0, 3706301655007864654512⟩)
  | .residual .third => (⟨3706301655007864654512, 0⟩, ⟨3706302759724497719236, 0⟩)
  | .score .fourth => (⟨21719690097394104527904, 0⟩, ⟨21719696571260818313112, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨6332997134083081761312, 0⟩, ⟨6332999021724165082136, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0068_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0068 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0068_first hr
  · exact w150D7Samples0068_second hr
  · exact w150D7Samples0068_third hr
  · exact w150D7Samples0068_fourth hr
  · exact w150D7Samples0068_fifth hr

theorem w150D7Charge0068_checked :
    blockCheck w150D7Packet0068 w150D7Samples0068 MeshSide.shared 20000000 w150D7Charge0068 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0068_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0068 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0068 b :=
  blockPrices_sound w150D7Charge0068_checked w150D7Charge0068_columns hb

theorem w150D7Charge0068_peak :
    packetPeaks w150D7Packet0068 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0068_checked w150D7Charge0068_columns (by decide)

def w150D7Charge0069 : Component → Lanes × Lanes
  | .rough => (⟨940530296910720000000, 0⟩, ⟨940530830073360000000, 0⟩)
  | .score .first => (⟨0, 12592275950546586716736⟩, ⟨0, 12592268812310523919872⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 15800917945232448000000⟩, ⟨0, 15800908988100096000000⟩)
  | .residual .second => (⟨15800908988100096000000, 0⟩, ⟨15800917945232448000000, 0⟩)
  | .score .third => (⟨0, 4562792137068408971856⟩, ⟨0, 4562789550539372618112⟩)
  | .residual .third => (⟨4562789550539372618112, 0⟩, ⟨4562792137068408971856, 0⟩)
  | .score .fourth => (⟨33545595481545381086400, 0⟩, ⟨33545614497687982828200, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨8892100919643331192704, 0⟩, ⟨8892105960348576983952, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0069_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0069 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0069_first hr
  · exact w150D7Samples0069_second hr
  · exact w150D7Samples0069_third hr
  · exact w150D7Samples0069_fourth hr
  · exact w150D7Samples0069_fifth hr

theorem w150D7Charge0069_checked :
    blockCheck w150D7Packet0069 w150D7Samples0069 MeshSide.shared 20000000 w150D7Charge0069 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0069_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0069 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0069 b :=
  blockPrices_sound w150D7Charge0069_checked w150D7Charge0069_columns hb

theorem w150D7Charge0069_peak :
    packetPeaks w150D7Packet0069 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0069_checked w150D7Charge0069_columns (by decide)

def w150D7Charge0070 : Component → Lanes × Lanes
  | .rough => (⟨615185648747300000000, 0⟩, ⟨615185954136180000000, 0⟩)
  | .score .first => (⟨0, 7185562830444020849766⟩, ⟨0, 7185559284256980116766⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 8305017247389600000000⟩, ⟨0, 8305013164915872000000⟩)
  | .residual .second => (⟨8305013164915872000000, 0⟩, ⟨8305017247389600000000, 0⟩)
  | .score .third => (⟨0, 1843597647739217499948⟩, ⟨0, 1843596755181398629820⟩)
  | .residual .third => (⟨1843596755181398629820, 0⟩, ⟨1843597647739217499948, 0⟩)
  | .score .fourth => (⟨21377712924775345526156, 0⟩, ⟨21377723525855926293708, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4852150295522425221952, 0⟩, ⟨4852152685086994825632, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0070_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0070 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0070_first hr
  · exact w150D7Samples0070_second hr
  · exact w150D7Samples0070_third hr
  · exact w150D7Samples0070_fourth hr
  · exact w150D7Samples0070_fifth hr

theorem w150D7Charge0070_checked :
    blockCheck w150D7Packet0070 w150D7Samples0070 MeshSide.shared 20000000 w150D7Charge0070 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0070_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0070 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0070 b :=
  blockPrices_sound w150D7Charge0070_checked w150D7Charge0070_columns hb

theorem w150D7Charge0070_peak :
    packetPeaks w150D7Packet0070 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0070_checked w150D7Charge0070_columns (by decide)

def w150D7Charge0071 : Component → Lanes × Lanes
  | .rough => (⟨928722033000640000000, 0⟩, ⟨928722361480280000000, 0⟩)
  | .score .first => (⟨0, 16790857903776286194788⟩, ⟨0, 16790852013559484546298⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 22846031890716864000000⟩, ⟨0, 22846023904079280000000⟩)
  | .residual .second => (⟨22846023904079280000000, 0⟩, ⟨22846031890716864000000, 0⟩)
  | .score .third => (⟨0, 9111904456410707390128⟩, ⟨0, 9111901286319120587224⟩)
  | .residual .third => (⟨9111901286319120587224, 0⟩, ⟨9111904456410707390128, 0⟩)
  | .score .fourth => (⟨34053006695808834533414, 0⟩, ⟨34053018713967157821260, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨12592237526075841705556, 0⟩, ⟨12592241935294763862936, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0071_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0071 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0071_first hr
  · exact w150D7Samples0071_second hr
  · exact w150D7Samples0071_third hr
  · exact w150D7Samples0071_fourth hr
  · exact w150D7Samples0071_fifth hr

theorem w150D7Charge0071_checked :
    blockCheck w150D7Packet0071 w150D7Samples0071 MeshSide.shared 20000000 w150D7Charge0071 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0071_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0071 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0071 b :=
  blockPrices_sound w150D7Charge0071_checked w150D7Charge0071_columns hb

theorem w150D7Charge0071_peak :
    packetPeaks w150D7Packet0071 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0071_checked w150D7Charge0071_columns (by decide)

def w150D7Charge0072 : Component → Lanes × Lanes
  | .rough => (⟨1936169187028580000000, 0⟩, ⟨1936169904415760000000, 0⟩)
  | .score .first => (⟨0, 32671701793196432741162⟩, ⟨0, 32671689728561946516306⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 43120928413127280000000⟩, ⟨0, 43120912514919360000000⟩)
  | .residual .second => (⟨43120912514919360000000, 0⟩, ⟨43120928413127280000000, 0⟩)
  | .score .third => (⟨0, 16463009613523324024216⟩, ⟨0, 16463003558010963711128⟩)
  | .residual .third => (⟨16463003558010963711128, 0⟩, ⟨16463009613523324024216, 0⟩)
  | .score .fourth => (⟨69740443126332648191158, 0⟩, ⟨69740468944563916470806, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨24111314675297475152732, 0⟩, ⟨24111323571525676572564, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0072_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0072 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0072_first hr
  · exact w150D7Samples0072_second hr
  · exact w150D7Samples0072_third hr
  · exact w150D7Samples0072_fourth hr
  · exact w150D7Samples0072_fifth hr

theorem w150D7Charge0072_checked :
    blockCheck w150D7Packet0072 w150D7Samples0072 MeshSide.shared 20000000 w150D7Charge0072 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0072_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0072 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0072 b :=
  blockPrices_sound w150D7Charge0072_checked w150D7Charge0072_columns hb

theorem w150D7Charge0072_peak :
    packetPeaks w150D7Packet0072 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0072_checked w150D7Charge0072_columns (by decide)

def w150D7Charge0073 : Component → Lanes × Lanes
  | .rough => (⟨4883627156334860000000, 0⟩, ⟨4883630588534800000000, 0⟩)
  | .score .first => (⟨0, 76665588974520929602212⟩, ⟨0, 76665535055938190172680⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 97670239531355424000000⟩, ⟨0, 97670170815124656000000⟩)
  | .residual .second => (⟨97670170815124656000000, 0⟩, ⟨97670239531355424000000, 0⟩)
  | .score .third => (⟨0, 35290263701935037845360⟩, ⟨0, 35290238858521900492096⟩)
  | .residual .third => (⟨35290238858521900492096, 0⟩, ⟨35290263701935037845360, 0⟩)
  | .score .fourth => (⟨172825558189909598423024, 0⟩, ⟨172825679671771423834172, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨55547992041218311974360, 0⟩, ⟨55548031115288946460264, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0073_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0073 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0073_first hr
  · exact w150D7Samples0073_second hr
  · exact w150D7Samples0073_third hr
  · exact w150D7Samples0073_fourth hr
  · exact w150D7Samples0073_fifth hr

theorem w150D7Charge0073_checked :
    blockCheck w150D7Packet0073 w150D7Samples0073 MeshSide.shared 20000000 w150D7Charge0073 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0073_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0073 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0073 b :=
  blockPrices_sound w150D7Charge0073_checked w150D7Charge0073_columns hb

theorem w150D7Charge0073_peak :
    packetPeaks w150D7Packet0073 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0073_checked w150D7Charge0073_columns (by decide)

def w150D7Charge0074 : Component → Lanes × Lanes
  | .rough => (⟨3228465835566240000000, 0⟩, ⟨3228467031211540000000, 0⟩)
  | .score .first => (⟨0, 50467522066368792214704⟩, ⟨0, 50467503444004019447472⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 64153361258226192000000⟩, ⟨0, 64153337630761728000000⟩)
  | .residual .second => (⟨64153337630761728000000, 0⟩, ⟨64153361258226192000000, 0⟩)
  | .score .third => (⟨0, 23096777498644733953504⟩, ⟨0, 23096769018712480148544⟩)
  | .residual .third => (⟨23096769018712480148544, 0⟩, ⟨23096777498644733953504, 0⟩)
  | .score .fourth => (⟨114136320784989892299408, 0⟩, ⟨114136363018278428466200, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨36524849455210498519584, 0⟩, ⟨36524862919605175171288, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0074_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0074 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0074_first hr
  · exact w150D7Samples0074_second hr
  · exact w150D7Samples0074_third hr
  · exact w150D7Samples0074_fourth hr
  · exact w150D7Samples0074_fifth hr

theorem w150D7Charge0074_checked :
    blockCheck w150D7Packet0074 w150D7Samples0074 MeshSide.shared 20000000 w150D7Charge0074 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0074_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0074 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0074 b :=
  blockPrices_sound w150D7Charge0074_checked w150D7Charge0074_columns hb

theorem w150D7Charge0074_peak :
    packetPeaks w150D7Packet0074 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0074_checked w150D7Charge0074_columns (by decide)

def w150D7Charge0075 : Component → Lanes × Lanes
  | .rough => (⟨4519112703072040000000, 0⟩, ⟨4519115985137700000000, 0⟩)
  | .score .first => (⟨0, 69073021634766024230010⟩, ⟨0, 69072971469602508738852⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 86767026914643840000000⟩, ⟨0, 86766963898983168000000⟩)
  | .residual .second => (⟨86766963898983168000000, 0⟩, ⟨86767026914643840000000, 0⟩)
  | .score .third => (⟨0, 30625758000208750032120⟩, ⟨0, 30625735757861137240624⟩)
  | .residual .third => (⟨30625735757861137240624, 0⟩, ⟨30625758000208750032120, 0⟩)
  | .score .fourth => (⟨158922202514473745921708, 0⟩, ⟨158922317933835411707790, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨49686146536327281725944, 0⟩, ⟨49686182621551536866220, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0075_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0075 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0075_first hr
  · exact w150D7Samples0075_second hr
  · exact w150D7Samples0075_third hr
  · exact w150D7Samples0075_fourth hr
  · exact w150D7Samples0075_fifth hr

theorem w150D7Charge0075_checked :
    blockCheck w150D7Packet0075 w150D7Samples0075 MeshSide.shared 20000000 w150D7Charge0075 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0075_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0075 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0075 b :=
  blockPrices_sound w150D7Charge0075_checked w150D7Charge0075_columns hb

theorem w150D7Charge0075_peak :
    packetPeaks w150D7Packet0075 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0075_checked w150D7Charge0075_columns (by decide)

def w150D7Charge0076 : Component → Lanes × Lanes
  | .rough => (⟨1453810784221580000000, 0⟩, ⟨1453811245903040000000, 0⟩)
  | .score .first => (⟨0, 20414887968289661903744⟩, ⟨0, 20414881485209200463288⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 24424028931171072000000⟩, ⟨0, 24424021174922544000000⟩)
  | .residual .second => (⟨24424021174922544000000, 0⟩, ⟨24424028931171072000000, 0⟩)
  | .score .third => (⟨0, 7891603792088809621504⟩, ⟨0, 7891601285981382855808⟩)
  | .residual .third => (⟨7891601285981382855808, 0⟩, ⟨7891603792088809621504, 0⟩)
  | .score .fourth => (⟨50156495316617057545280, 0⟩, ⟨50156511244634814448640, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨14327289577347201306936, 0⟩, ⟨14327294127213003447168, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0076_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0076 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0076_first hr
  · exact w150D7Samples0076_second hr
  · exact w150D7Samples0076_third hr
  · exact w150D7Samples0076_fourth hr
  · exact w150D7Samples0076_fifth hr

theorem w150D7Charge0076_checked :
    blockCheck w150D7Packet0076 w150D7Samples0076 MeshSide.shared 20000000 w150D7Charge0076 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0076_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0076 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0076 b :=
  blockPrices_sound w150D7Charge0076_checked w150D7Charge0076_columns hb

theorem w150D7Charge0076_peak :
    packetPeaks w150D7Packet0076 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0076_checked w150D7Charge0076_columns (by decide)

def w150D7Charge0077 : Component → Lanes × Lanes
  | .rough => (⟨1074985934335880000000, 0⟩, ⟨1074986374198480000000, 0⟩)
  | .score .first => (⟨0, 16430770382147599820424⟩, ⟨0, 16430763659009936161044⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 20639738384610816000000⟩, ⟨0, 20639729939248896000000⟩)
  | .residual .second => (⟨20639729939248896000000, 0⟩, ⟨20639738384610816000000, 0⟩)
  | .score .third => (⟨0, 7285113428820600577888⟩, ⟨0, 7285110447900087529328⟩)
  | .residual .third => (⟨7285110447900087529328, 0⟩, ⟨7285113428820600577888, 0⟩)
  | .score .fourth => (⟨37803689259752927185276, 0⟩, ⟨37803704728261412982296, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨11819114097684361689368, 0⟩, ⟨11819118933827878223728, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0077_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0077 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0077_first hr
  · exact w150D7Samples0077_second hr
  · exact w150D7Samples0077_third hr
  · exact w150D7Samples0077_fourth hr
  · exact w150D7Samples0077_fifth hr

theorem w150D7Charge0077_checked :
    blockCheck w150D7Packet0077 w150D7Samples0077 MeshSide.shared 20000000 w150D7Charge0077 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0077_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0077 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0077 b :=
  blockPrices_sound w150D7Charge0077_checked w150D7Charge0077_columns hb

theorem w150D7Charge0077_peak :
    packetPeaks w150D7Packet0077 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0077_checked w150D7Charge0077_columns (by decide)

def w150D7Charge0078 : Component → Lanes × Lanes
  | .rough => (⟨2797610952005160000000, 0⟩, ⟨2797612778193720000000, 0⟩)
  | .score .first => (⟨0, 39284983938891239727792⟩, ⟨0, 39284958294960525589776⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 46999894673654496000000⟩, ⟨0, 46999863993686688000000⟩)
  | .residual .second => (⟨46999863993686688000000, 0⟩, ⟨46999894673654496000000, 0⟩)
  | .score .third => (⟨0, 15186050920576047113472⟩, ⟨0, 15186041007627164802816⟩)
  | .residual .third => (⟨15186041007627164802816, 0⟩, ⟨15186050920576047113472, 0⟩)
  | .score .fourth => (⟨96517622605953252082560, 0⟩, ⟨96517685609487791099520, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨27570425717812570144272, 0⟩, ⟨27570443714881106107824, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0078_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0078 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0078_first hr
  · exact w150D7Samples0078_second hr
  · exact w150D7Samples0078_third hr
  · exact w150D7Samples0078_fourth hr
  · exact w150D7Samples0078_fifth hr

theorem w150D7Charge0078_checked :
    blockCheck w150D7Packet0078 w150D7Samples0078 MeshSide.shared 20000000 w150D7Charge0078 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0078_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0078 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0078 b :=
  blockPrices_sound w150D7Charge0078_checked w150D7Charge0078_columns hb

theorem w150D7Charge0078_peak :
    packetPeaks w150D7Packet0078 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0078_checked w150D7Charge0078_columns (by decide)

def w150D7Charge0079 : Component → Lanes × Lanes
  | .rough => (⟨1548219790670720000000, 0⟩, ⟨1548220858773920000000, 0⟩)
  | .score .first => (⟨0, 19096061505759569522806⟩, ⟨0, 19096048408953803703416⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 20901121475797584000000⟩, ⟨0, 20901107205816384000000⟩)
  | .residual .second => (⟨20901107205816384000000, 0⟩, ⟨20901121475797584000000, 0⟩)
  | .score .third => (⟨0, 5533002480604619246952⟩, ⟨0, 5532998747456235564832⟩)
  | .residual .third => (⟨5532998747456235564832, 0⟩, ⟨5533002480604619246952, 0⟩)
  | .score .fourth => (⟨51994444901628441878024, 0⟩, ⟨51994480730607947165994, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨12831603784779956080752, 0⟩, ⟨12831612566193796112332, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0079_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0079 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0079_first hr
  · exact w150D7Samples0079_second hr
  · exact w150D7Samples0079_third hr
  · exact w150D7Samples0079_fourth hr
  · exact w150D7Samples0079_fifth hr

theorem w150D7Charge0079_checked :
    blockCheck w150D7Packet0079 w150D7Samples0079 MeshSide.shared 20000000 w150D7Charge0079 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0079_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0079 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0079 b :=
  blockPrices_sound w150D7Charge0079_checked w150D7Charge0079_columns hb

theorem w150D7Charge0079_peak :
    packetPeaks w150D7Packet0079 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0079_checked w150D7Charge0079_columns (by decide)

def w150D7Charge0080 : Component → Lanes × Lanes
  | .rough => (⟨4564883830665520000000, 0⟩, ⟨4564886412070180000000, 0⟩)
  | .score .first => (⟨0, 68518737883320143700516⟩, ⟨0, 68518699431723141845416⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 79457315269991280000000⟩, ⟨0, 79457270907786624000000⟩)
  | .residual .second => (⟨79457270907786624000000, 0⟩, ⟨79457315269991280000000, 0⟩)
  | .score .third => (⟨0, 28967869814239726087228⟩, ⟨0, 28967853753607000860272⟩)
  | .residual .third => (⟨28967853753607000860272, 0⟩, ⟨28967869814239726087228, 0⟩)
  | .score .fourth => (⟨152931541124185655656544, 0⟩, ⟨152931627447328948845858, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨48129821530940137540832, 0⟩, ⟨48129848477176889023572, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0080_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0080 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0080_first hr
  · exact w150D7Samples0080_second hr
  · exact w150D7Samples0080_third hr
  · exact w150D7Samples0080_fourth hr
  · exact w150D7Samples0080_fifth hr

theorem w150D7Charge0080_checked :
    blockCheck w150D7Packet0080 w150D7Samples0080 MeshSide.shared 20000000 w150D7Charge0080 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0080_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0080 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0080 b :=
  blockPrices_sound w150D7Charge0080_checked w150D7Charge0080_columns hb

theorem w150D7Charge0080_peak :
    packetPeaks w150D7Packet0080 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0080_checked w150D7Charge0080_columns (by decide)

def w150D7ChargePage005 : Component → Lanes × Lanes
  | .rough => (⟨31723944712677260000000, 0⟩, ⟨31723962346415900000000, 0⟩)
  | .score .first => (⟨0, 476717128280072387267624⟩, ⟨0, 476716865157817816730972⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 593595056311428528000000⟩, ⟨0, 593594730467959440000000⟩)
  | .residual .second => (⟨593594730467959440000000, 0⟩, ⟨593595056311428528000000, 0⟩)
  | .score .third => (⟨0, 206149043071867821239500⟩, ⟨0, 206148930557852534718856⟩)
  | .residual .third => (⟨206148930557852534718856, 0⟩, ⟨206149043071867821239500, 0⟩)
  | .score .fourth => (⟨1111579645567146710525816, 0⟩, ⟨1111580261825241891522814, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨341341926900717924467304, 0⟩, ⟨341342114847935232985228, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D7ChargePage005_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D7Page005.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7ChargePage005 b := by
  have h1 := w150D7Charge0065_price hb
  have h2 := w150D7Charge0066_price hb
  have h3 := w150D7Charge0067_price hb
  have h4 := w150D7Charge0068_price hb
  have h5 := w150D7Charge0069_price hb
  have h6 := w150D7Charge0070_price hb
  have h7 := w150D7Charge0071_price hb
  have h8 := w150D7Charge0072_price hb
  have h9 := w150D7Charge0073_price hb
  have h10 := w150D7Charge0074_price hb
  have h11 := w150D7Charge0075_price hb
  have h12 := w150D7Charge0076_price hb
  have h13 := w150D7Charge0077_price hb
  have h14 := w150D7Charge0078_price hb
  have h15 := w150D7Charge0079_price hb
  have h16 := w150D7Charge0080_price hb
  simp only [w150D7Page005, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D7ChargePage005_peak :
    packetPeaks (w150D7Page005.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D7Page005, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D7Charge0065_peak, w150D7Charge0066_peak, w150D7Charge0067_peak, w150D7Charge0068_peak, w150D7Charge0069_peak, w150D7Charge0070_peak, w150D7Charge0071_peak, w150D7Charge0072_peak, w150D7Charge0073_peak, w150D7Charge0074_peak, w150D7Charge0075_peak, w150D7Charge0076_peak, w150D7Charge0077_peak, w150D7Charge0078_peak, w150D7Charge0079_peak, w150D7Charge0080_peak]


end Goldbach.DS7.Finite
