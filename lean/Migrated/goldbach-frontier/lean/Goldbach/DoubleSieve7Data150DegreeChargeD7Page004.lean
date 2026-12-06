import Goldbach.DoubleSieve7Data150DegreeD7Page004
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD7Part0020
import Goldbach.DoubleSieve7Data150SamplesD7Part0021
import Goldbach.DoubleSieve7Data150SamplesD7Part0022
import Goldbach.DoubleSieve7Data150SamplesD7Part0023
import Goldbach.DoubleSieve7Data150SamplesD7Part0024
import Goldbach.DoubleSieve7Data150SamplesD7Part0025
import Goldbach.DoubleSieve7Data150SamplesD7Part0026

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Charge0049 : Component → Lanes × Lanes
  | .rough => (⟨162700375506500000000, 0⟩, ⟨162700390592320000000, 0⟩)
  | .score .first => (⟨0, 3676390726296183638756⟩, ⟨0, 3676390385916283711058⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5627490505008864000000⟩, ⟨0, 5627489984186496000000⟩)
  | .residual .second => (⟨5627489984186496000000, 0⟩, ⟨5627490505008864000000, 0⟩)
  | .score .third => (⟨0, 2415706299728891395632⟩, ⟨0, 2415706076284377092620⟩)
  | .residual .third => (⟨2415706076284377092620, 0⟩, ⟨2415706299728891395632, 0⟩)
  | .score .fourth => (⟨6606905919260967681768, 0⟩, ⟨6606906531594510254204, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2912548141568242071176, 0⟩, ⟨2912548411164900842952, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0049_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0049 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0049_first hr
  · exact w150D7Samples0049_second hr
  · exact w150D7Samples0049_third hr
  · exact w150D7Samples0049_fourth hr
  · exact w150D7Samples0049_fifth hr

theorem w150D7Charge0049_checked :
    blockCheck w150D7Packet0049 w150D7Samples0049 MeshSide.shared 20000000 w150D7Charge0049 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0049_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0049 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0049 b :=
  blockPrices_sound w150D7Charge0049_checked w150D7Charge0049_columns hb

theorem w150D7Charge0049_peak :
    packetPeaks w150D7Packet0049 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0049_checked w150D7Charge0049_columns (by decide)

def w150D7Charge0050 : Component → Lanes × Lanes
  | .rough => (⟨367363535244920000000, 0⟩, ⟨367363645734120000000, 0⟩)
  | .score .first => (⟨0, 7656712056739017748056⟩, ⟨0, 7656709753887334945096⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 11461745746904544000000⟩, ⟨0, 11461742299641504000000⟩)
  | .residual .second => (⟨11461742299641504000000, 0⟩, ⟨11461745746904544000000, 0⟩)
  | .score .third => (⟨0, 4755009040069634540712⟩, ⟨0, 4755007609941338148792⟩)
  | .residual .third => (⟨4755007609941338148792, 0⟩, ⟨4755009040069634540712, 0⟩)
  | .score .fourth => (⟨14572092788110508426884, 0⟩, ⟨14572097170850546603724, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5985242698767301633032, 0⟩, ⟨5985244498904261747352, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0050_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0050 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0050_first hr
  · exact w150D7Samples0050_second hr
  · exact w150D7Samples0050_third hr
  · exact w150D7Samples0050_fourth hr
  · exact w150D7Samples0050_fifth hr

theorem w150D7Charge0050_checked :
    blockCheck w150D7Packet0050 w150D7Samples0050 MeshSide.shared 20000000 w150D7Charge0050 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0050_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0050 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0050 b :=
  blockPrices_sound w150D7Charge0050_checked w150D7Charge0050_columns hb

theorem w150D7Charge0050_peak :
    packetPeaks w150D7Packet0050 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0050_checked w150D7Charge0050_columns (by decide)

def w150D7Charge0051 : Component → Lanes × Lanes
  | .rough => (⟨879876660479840000000, 0⟩, ⟨879877002834080000000, 0⟩)
  | .score .first => (⟨0, 16549709331590322306378⟩, ⟨0, 16549702884226408184110⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 23996067869060784000000⟩, ⟨0, 23996058516929424000000⟩)
  | .residual .second => (⟨23996058516929424000000, 0⟩, ⟨23996067869060784000000, 0⟩)
  | .score .third => (⟨0, 9446571168714501731768⟩, ⟨0, 9446567484450213817704⟩)
  | .residual .third => (⟨9446567484450213817704, 0⟩, ⟨9446571168714501731768, 0⟩)
  | .score .fourth => (⟨33941762344487707331746, 0⟩, ⟨33941775555288884615270, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨12694141511859835341660, 0⟩, ⟨12694146458390611352596, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0051_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0051 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0051_first hr
  · exact w150D7Samples0051_second hr
  · exact w150D7Samples0051_third hr
  · exact w150D7Samples0051_fourth hr
  · exact w150D7Samples0051_fifth hr

theorem w150D7Charge0051_checked :
    blockCheck w150D7Packet0051 w150D7Samples0051 MeshSide.shared 20000000 w150D7Charge0051 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0051_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0051 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0051 b :=
  blockPrices_sound w150D7Charge0051_checked w150D7Charge0051_columns hb

theorem w150D7Charge0051_peak :
    packetPeaks w150D7Packet0051 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0051_checked w150D7Charge0051_columns (by decide)

def w150D7Charge0052 : Component → Lanes × Lanes
  | .rough => (⟨895851149909380000000, 0⟩, ⟨895851758393040000000, 0⟩)
  | .score .first => (⟨0, 16763322375027600964126⟩, ⟨0, 16763311118213737368714⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 24263932558608336000000⟩, ⟨0, 24263916327631296000000⟩)
  | .residual .second => (⟨24263916327631296000000, 0⟩, ⟨24263932558608336000000, 0⟩)
  | .score .third => (⟨0, 9523782135000383151064⟩, ⟨0, 9523775806522405742188⟩)
  | .residual .third => (⟨9523775806522405742188, 0⟩, ⟨9523782135000383151064, 0⟩)
  | .score .fourth => (⟨34511376717142916470096, 0⟩, ⟨34511400088750827578762, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨12844926000289550716088, 0⟩, ⟨12844934606317804580012, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0052_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0052 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0052_first hr
  · exact w150D7Samples0052_second hr
  · exact w150D7Samples0052_third hr
  · exact w150D7Samples0052_fourth hr
  · exact w150D7Samples0052_fifth hr

theorem w150D7Charge0052_checked :
    blockCheck w150D7Packet0052 w150D7Samples0052 MeshSide.shared 20000000 w150D7Charge0052 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0052_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0052 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0052 b :=
  blockPrices_sound w150D7Charge0052_checked w150D7Charge0052_columns hb

theorem w150D7Charge0052_peak :
    packetPeaks w150D7Packet0052 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0052_checked w150D7Charge0052_columns (by decide)

def w150D7Charge0053 : Component → Lanes × Lanes
  | .rough => (⟨2806506420045600000000, 0⟩, ⟨2806508701143040000000, 0⟩)
  | .score .first => (⟨0, 45941744518582774694832⟩, ⟨0, 45941707176980996878766⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 63313197963988608000000⟩, ⟨0, 63313146502430352000000⟩)
  | .residual .second => (⟨63313146502430352000000, 0⟩, ⟨63313197963988608000000, 0⟩)
  | .score .third => (⟨0, 22698732944821734839104⟩, ⟨0, 22698714494808811701800⟩)
  | .residual .third => (⟨22698714494808811701800, 0⟩, ⟨22698732944821734839104, 0⟩)
  | .score .fourth => (⟨104588728821826996356226, 0⟩, ⟨104588813830761229553488, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨34209353057891341492252, 0⟩, ⟨34209380863508250165344, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0053_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0053 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0053_first hr
  · exact w150D7Samples0053_second hr
  · exact w150D7Samples0053_third hr
  · exact w150D7Samples0053_fourth hr
  · exact w150D7Samples0053_fifth hr

theorem w150D7Charge0053_checked :
    blockCheck w150D7Packet0053 w150D7Samples0053 MeshSide.shared 20000000 w150D7Charge0053 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0053_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0053 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0053 b :=
  blockPrices_sound w150D7Charge0053_checked w150D7Charge0053_columns hb

theorem w150D7Charge0053_peak :
    packetPeaks w150D7Packet0053 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0053_checked w150D7Charge0053_columns (by decide)

def w150D7Charge0054 : Component → Lanes × Lanes
  | .rough => (⟨716297848082160000000, 0⟩, ⟨716298115394940000000, 0⟩)
  | .score .first => (⟨0, 13403500528289707578768⟩, ⟨0, 13403495588181099003496⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 19400793356087280000000⟩, ⟨0, 19400786235550848000000⟩)
  | .residual .second => (⟨19400786235550848000000, 0⟩, ⟨19400793356087280000000, 0⟩)
  | .score .third => (⟨0, 7614967053692405525484⟩, ⟨0, 7614964279088075723536⟩)
  | .residual .third => (⟨7614964279088075723536, 0⟩, ⟨7614967053692405525484, 0⟩)
  | .score .fourth => (⟨27594352021901767797680, 0⟩, ⟨27594362286529003440054, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨10270461798806492497472, 0⟩, ⟨10270465574822132076636, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0054_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0054 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0054_first hr
  · exact w150D7Samples0054_second hr
  · exact w150D7Samples0054_third hr
  · exact w150D7Samples0054_fourth hr
  · exact w150D7Samples0054_fifth hr

theorem w150D7Charge0054_checked :
    blockCheck w150D7Packet0054 w150D7Samples0054 MeshSide.shared 20000000 w150D7Charge0054 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0054_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0054 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0054 b :=
  blockPrices_sound w150D7Charge0054_checked w150D7Charge0054_columns hb

theorem w150D7Charge0054_peak :
    packetPeaks w150D7Packet0054 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0054_checked w150D7Charge0054_columns (by decide)

def w150D7Charge0055 : Component → Lanes × Lanes
  | .rough => (⟨1306210970370520000000, 0⟩, ⟨1306211532359340000000, 0⟩)
  | .score .first => (⟨0, 22864736686777986881158⟩, ⟨0, 22864726893596894734228⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 32331254531433600000000⟩, ⟨0, 32331240706554048000000⟩)
  | .residual .second => (⟨32331240706554048000000, 0⟩, ⟨32331254531433600000000, 0⟩)
  | .score .third => (⟨0, 12173900310357413670724⟩, ⟨0, 12173895120625189101032⟩)
  | .residual .third => (⟨12173895120625189101032, 0⟩, ⟨12173900310357413670724, 0⟩)
  | .score .fourth => (⟨49473461103687280926696, 0⟩, ⟨49473482365593979964504, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨17281761612354523971136, 0⟩, ⟨17281769007153958174616, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0055_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0055 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0055_first hr
  · exact w150D7Samples0055_second hr
  · exact w150D7Samples0055_third hr
  · exact w150D7Samples0055_fourth hr
  · exact w150D7Samples0055_fifth hr

theorem w150D7Charge0055_checked :
    blockCheck w150D7Packet0055 w150D7Samples0055 MeshSide.shared 20000000 w150D7Charge0055 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0055_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0055 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0055 b :=
  blockPrices_sound w150D7Charge0055_checked w150D7Charge0055_columns hb

theorem w150D7Charge0055_peak :
    packetPeaks w150D7Packet0055 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0055_checked w150D7Charge0055_columns (by decide)

def w150D7Charge0056 : Component → Lanes × Lanes
  | .rough => (⟨2821795093906160000000, 0⟩, ⟨2821797381648880000000, 0⟩)
  | .score .first => (⟨0, 46064263456972161403520⟩, ⟨0, 46064226072258126445676⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 63411298298731968000000⟩, ⟨0, 63411246814125408000000⟩)
  | .residual .second => (⟨63411246814125408000000, 0⟩, ⟨63411298298731968000000, 0⟩)
  | .score .third => (⟨0, 22683691044203844362928⟩, ⟨0, 22683672611738612139136⟩)
  | .residual .third => (⟨22683672611738612139136, 0⟩, ⟨22683691044203844362928, 0⟩)
  | .score .fourth => (⟨105089928037952132910060, 0⟩, ⟨105090013259292456760472, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨34278512741008437383432, 0⟩, ⟨34278540567382581531120, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0056_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0056 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0056_first hr
  · exact w150D7Samples0056_second hr
  · exact w150D7Samples0056_third hr
  · exact w150D7Samples0056_fourth hr
  · exact w150D7Samples0056_fifth hr

theorem w150D7Charge0056_checked :
    blockCheck w150D7Packet0056 w150D7Samples0056 MeshSide.shared 20000000 w150D7Charge0056 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0056_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0056 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0056 b :=
  blockPrices_sound w150D7Charge0056_checked w150D7Charge0056_columns hb

theorem w150D7Charge0056_peak :
    packetPeaks w150D7Packet0056 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0056_checked w150D7Charge0056_columns (by decide)

def w150D7Charge0057 : Component → Lanes × Lanes
  | .rough => (⟨1961004195614080000000, 0⟩, ⟨1961005038597320000000, 0⟩)
  | .score .first => (⟨0, 31890384578521716856576⟩, ⟨0, 31890370935994477505122⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 43832066712796704000000⟩, ⟨0, 43832047998636912000000⟩)
  | .residual .second => (⟨43832047998636912000000, 0⟩, ⟨43832066712796704000000, 0⟩)
  | .score .third => (⟨0, 15631637495770728867432⟩, ⟨0, 15631630848118972524728⟩)
  | .residual .third => (⟨15631630848118972524728, 0⟩, ⟨15631637495770728867432, 0⟩)
  | .score .fourth => (⟨72966730152990629338494, 0⟩, ⟨72966761483862199795924, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨23709971459885912480164, 0⟩, ⟨23709981591354559345992, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0057_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0057 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0057_first hr
  · exact w150D7Samples0057_second hr
  · exact w150D7Samples0057_third hr
  · exact w150D7Samples0057_fourth hr
  · exact w150D7Samples0057_fifth hr

theorem w150D7Charge0057_checked :
    blockCheck w150D7Packet0057 w150D7Samples0057 MeshSide.shared 20000000 w150D7Charge0057 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0057_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0057 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0057 b :=
  blockPrices_sound w150D7Charge0057_checked w150D7Charge0057_columns hb

theorem w150D7Charge0057_peak :
    packetPeaks w150D7Packet0057 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0057_checked w150D7Charge0057_columns (by decide)

def w150D7Charge0058 : Component → Lanes × Lanes
  | .rough => (⟨2615305783800620000000, 0⟩, ⟨2615307870949440000000, 0⟩)
  | .score .first => (⟨0, 41513025059212459417920⟩, ⟨0, 41512991929705134717660⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 56490650012507904000000⟩, ⟨0, 56490604930093392000000⟩)
  | .residual .second => (⟨56490604930093392000000, 0⟩, ⟨56490650012507904000000, 0⟩)
  | .score .third => (⟨0, 19742254553856888780864⟩, ⟨0, 19742238798532724492972⟩)
  | .residual .third => (⟨19742238798532724492972, 0⟩, ⟨19742254553856888780864, 0⟩)
  | .score .fourth => (⟨96766355583984902429858, 0⟩, ⟨96766432808524428096096, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨30687231782521821498340, 0⟩, ⟨30687256272514540774080, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0058_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0058 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0058_first hr
  · exact w150D7Samples0058_second hr
  · exact w150D7Samples0058_third hr
  · exact w150D7Samples0058_fourth hr
  · exact w150D7Samples0058_fifth hr

theorem w150D7Charge0058_checked :
    blockCheck w150D7Packet0058 w150D7Samples0058 MeshSide.shared 20000000 w150D7Charge0058 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0058_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0058 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0058 b :=
  blockPrices_sound w150D7Charge0058_checked w150D7Charge0058_columns hb

theorem w150D7Charge0058_peak :
    packetPeaks w150D7Packet0058 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0058_checked w150D7Charge0058_columns (by decide)

def w150D7Charge0059 : Component → Lanes × Lanes
  | .rough => (⟨358029073097000000000, 0⟩, ⟨358029136315060000000, 0⟩)
  | .score .first => (⟨0, 6572594483175722008504⟩, ⟨0, 6572593322637010914800⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9451969198717584000000⟩, ⟨0, 9451967529760800000000⟩)
  | .residual .second => (⟨9451967529760800000000, 0⟩, ⟨9451969198717584000000, 0⟩)
  | .score .third => (⟨0, 3668426178338214848996⟩, ⟨0, 3668425530595439960200⟩)
  | .residual .third => (⟨3668425530595439960200, 0⟩, ⟨3668426178338214848996, 0⟩)
  | .score .fourth => (⟨13724453518582533782100, 0⟩, ⟨13724455941942509830458, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5017084959621270782600, 0⟩, ⟨5017085845500105310948, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0059_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0059 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0059_first hr
  · exact w150D7Samples0059_second hr
  · exact w150D7Samples0059_third hr
  · exact w150D7Samples0059_fourth hr
  · exact w150D7Samples0059_fifth hr

theorem w150D7Charge0059_checked :
    blockCheck w150D7Packet0059 w150D7Samples0059 MeshSide.shared 20000000 w150D7Charge0059 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0059_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0059 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0059 b :=
  blockPrices_sound w150D7Charge0059_checked w150D7Charge0059_columns hb

theorem w150D7Charge0059_peak :
    packetPeaks w150D7Packet0059 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0059_checked w150D7Charge0059_columns (by decide)

def w150D7Charge0060 : Component → Lanes × Lanes
  | .rough => (⟨666094999874580000000, 0⟩, ⟨666095260325180000000, 0⟩)
  | .score .first => (⟨0, 11400487284836267999626⟩, ⟨0, 11400482827119886444206⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 15986286247804320000000⟩, ⟨0, 15986279996989920000000⟩)
  | .residual .second => (⟨15986279996989920000000, 0⟩, ⟨15986286247804320000000, 0⟩)
  | .score .third => (⟨0, 5926548341446908335748⟩, ⟨0, 5926546024101081996588⟩)
  | .residual .third => (⟨5926546024101081996588, 0⟩, ⟨5926548341446908335748, 0⟩)
  | .score .fourth => (⟨25089588941722844668308, 0⟩, ⟨25089598752032927847868, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨8574898312493419877712, 0⟩, ⟨8574901665374631789552, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0060_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0060 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0060_first hr
  · exact w150D7Samples0060_second hr
  · exact w150D7Samples0060_third hr
  · exact w150D7Samples0060_fourth hr
  · exact w150D7Samples0060_fifth hr

theorem w150D7Charge0060_checked :
    blockCheck w150D7Packet0060 w150D7Samples0060 MeshSide.shared 20000000 w150D7Charge0060 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0060_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0060 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0060 b :=
  blockPrices_sound w150D7Charge0060_checked w150D7Charge0060_columns hb

theorem w150D7Charge0060_peak :
    packetPeaks w150D7Packet0060 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0060_checked w150D7Charge0060_columns (by decide)

def w150D7Charge0061 : Component → Lanes × Lanes
  | .rough => (⟨820683524442880000000, 0⟩, ⟨820683859823260000000, 0⟩)
  | .score .first => (⟨0, 13026791230573569543180⟩, ⟨0, 13026785907049607427840⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 17726771372182416000000⟩, ⟨0, 17726764127966208000000⟩)
  | .residual .second => (⟨17726764127966208000000, 0⟩, ⟨17726771372182416000000, 0⟩)
  | .score .third => (⟨0, 6195121365573953353756⟩, ⟨0, 6195118833877816208128⟩)
  | .residual .third => (⟨6195118833877816208128, 0⟩, ⟨6195121365573953353756, 0⟩)
  | .score .fourth => (⟨30365303453254598641792, 0⟩, ⟨30365315862333991189834, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨9629660015540092156160, 0⟩, ⟨9629663950795204624820, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0061_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0061 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0061_first hr
  · exact w150D7Samples0061_second hr
  · exact w150D7Samples0061_third hr
  · exact w150D7Samples0061_fourth hr
  · exact w150D7Samples0061_fifth hr

theorem w150D7Charge0061_checked :
    blockCheck w150D7Packet0061 w150D7Samples0061 MeshSide.shared 20000000 w150D7Charge0061 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0061_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0061 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0061 b :=
  blockPrices_sound w150D7Charge0061_checked w150D7Charge0061_columns hb

theorem w150D7Charge0061_peak :
    packetPeaks w150D7Packet0061 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0061_checked w150D7Charge0061_columns (by decide)

def w150D7Charge0062 : Component → Lanes × Lanes
  | .rough => (⟨563162718939280000000, 0⟩, ⟨563162849961960000000, 0⟩)
  | .score .first => (⟨0, 9638757836452925157372⟩, ⟨0, 9638755593947256169496⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 13515908399087040000000⟩, ⟨0, 13515905254542720000000⟩)
  | .residual .second => (⟨13515905254542720000000, 0⟩, ⟨13515908399087040000000, 0⟩)
  | .score .third => (⟨0, 5010712510966051055256⟩, ⟨0, 5010711345198490321008⟩)
  | .residual .third => (⟨5010711345198490321008, 0⟩, ⟨5010712510966051055256, 0⟩)
  | .score .fourth => (⟨21212471386438868432528, 0⟩, ⟨21212476321628569393896, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨7249811286979949577792, 0⟩, ⟨7249812973685536381344, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0062_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0062 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0062_first hr
  · exact w150D7Samples0062_second hr
  · exact w150D7Samples0062_third hr
  · exact w150D7Samples0062_fourth hr
  · exact w150D7Samples0062_fifth hr

theorem w150D7Charge0062_checked :
    blockCheck w150D7Packet0062 w150D7Samples0062 MeshSide.shared 20000000 w150D7Charge0062 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0062_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0062 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0062 b :=
  blockPrices_sound w150D7Charge0062_checked w150D7Charge0062_columns hb

theorem w150D7Charge0062_peak :
    packetPeaks w150D7Packet0062 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0062_checked w150D7Charge0062_columns (by decide)

def w150D7Charge0063 : Component → Lanes × Lanes
  | .rough => (⟨872086273128880000000, 0⟩, ⟨872086928218500000000, 0⟩)
  | .score .first => (⟨0, 13842716915696574820500⟩, ⟨0, 13842706517398113225840⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 18837077649519600000000⟩, ⟨0, 18837063499583808000000⟩)
  | .residual .second => (⟨18837063499583808000000, 0⟩, ⟨18837077649519600000000, 0⟩)
  | .score .third => (⟨0, 6583149280902994436100⟩, ⟨0, 6583144335807934199728⟩)
  | .residual .third => (⟨6583144335807934199728, 0⟩, ⟨6583149280902994436100, 0⟩)
  | .score .fourth => (⟨32267205971940302749192, 0⟩, ⟨32267230210266658674150, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨10232804807616251158160, 0⟩, ⟨10232812494245910979500, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0063_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0063 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0063_first hr
  · exact w150D7Samples0063_second hr
  · exact w150D7Samples0063_third hr
  · exact w150D7Samples0063_fourth hr
  · exact w150D7Samples0063_fifth hr

theorem w150D7Charge0063_checked :
    blockCheck w150D7Packet0063 w150D7Samples0063 MeshSide.shared 20000000 w150D7Charge0063 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0063_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0063 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0063 b :=
  blockPrices_sound w150D7Charge0063_checked w150D7Charge0063_columns hb

theorem w150D7Charge0063_peak :
    packetPeaks w150D7Packet0063 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0063_checked w150D7Charge0063_columns (by decide)

def w150D7Charge0064 : Component → Lanes × Lanes
  | .rough => (⟨1488986361041500000000, 0⟩, ⟨1488987190384460000000, 0⟩)
  | .score .first => (⟨0, 21785051896965258716438⟩, ⟨0, 21785039763026470889950⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 28588554055381632000000⟩, ⟨0, 28588538131996800000000⟩)
  | .residual .second => (⟨28588538131996800000000, 0⟩, ⟨28588554055381632000000, 0⟩)
  | .score .third => (⟨0, 9231739341622250844196⟩, ⟨0, 9231734199685449122900⟩)
  | .residual .third => (⟨9231734199685449122900, 0⟩, ⟨9231739341622250844196, 0⟩)
  | .score .fourth => (⟨54099861409758095191800, 0⟩, ⟨54099891542565467433432, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨15774362604897215745400, 0⟩, ⟨15774371390979423851096, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0064_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0064 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0064_first hr
  · exact w150D7Samples0064_second hr
  · exact w150D7Samples0064_third hr
  · exact w150D7Samples0064_fourth hr
  · exact w150D7Samples0064_fifth hr

theorem w150D7Charge0064_checked :
    blockCheck w150D7Packet0064 w150D7Samples0064 MeshSide.shared 20000000 w150D7Charge0064 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0064_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0064 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0064 b :=
  blockPrices_sound w150D7Charge0064_checked w150D7Charge0064_columns hb

theorem w150D7Charge0064_peak :
    packetPeaks w150D7Packet0064 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0064_checked w150D7Charge0064_columns (by decide)

def w150D7ChargePage004 : Component → Lanes × Lanes
  | .rough => (⟨19301954983483900000000, 0⟩, ⟨19301966662674940000000, 0⟩)
  | .score .first => (⟨0, 322590188965710249735710⟩, ⟨0, 322589996670138838566058⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 448235064477821184000000⟩, ⟨0, 448234798856619936000000⟩)
  | .residual .second => (⟨448234798856619936000000, 0⟩, ⟨448235064477821184000000, 0⟩)
  | .score .third => (⟨0, 163301949065066799739764⟩, ⟨0, 163301853399376932293060⟩)
  | .residual .third => (⟨163301853399376932293060, 0⟩, ⟨163301949065066799739764, 0⟩)
  | .score .fourth => (⟨722870578173043053135228, 0⟩, ⟨722871014011818191032136, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨241352772792101658382576, 0⟩, ⟨241352916172094413527960, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D7ChargePage004_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D7Page004.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7ChargePage004 b := by
  have h1 := w150D7Charge0049_price hb
  have h2 := w150D7Charge0050_price hb
  have h3 := w150D7Charge0051_price hb
  have h4 := w150D7Charge0052_price hb
  have h5 := w150D7Charge0053_price hb
  have h6 := w150D7Charge0054_price hb
  have h7 := w150D7Charge0055_price hb
  have h8 := w150D7Charge0056_price hb
  have h9 := w150D7Charge0057_price hb
  have h10 := w150D7Charge0058_price hb
  have h11 := w150D7Charge0059_price hb
  have h12 := w150D7Charge0060_price hb
  have h13 := w150D7Charge0061_price hb
  have h14 := w150D7Charge0062_price hb
  have h15 := w150D7Charge0063_price hb
  have h16 := w150D7Charge0064_price hb
  simp only [w150D7Page004, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D7ChargePage004_peak :
    packetPeaks (w150D7Page004.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D7Page004, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D7Charge0049_peak, w150D7Charge0050_peak, w150D7Charge0051_peak, w150D7Charge0052_peak, w150D7Charge0053_peak, w150D7Charge0054_peak, w150D7Charge0055_peak, w150D7Charge0056_peak, w150D7Charge0057_peak, w150D7Charge0058_peak, w150D7Charge0059_peak, w150D7Charge0060_peak, w150D7Charge0061_peak, w150D7Charge0062_peak, w150D7Charge0063_peak, w150D7Charge0064_peak]


end Goldbach.DS7.Finite
