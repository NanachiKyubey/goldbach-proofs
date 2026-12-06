import Goldbach.DoubleSieve7Data150DegreeD5Page008
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0024
import Goldbach.DoubleSieve7Data150SamplesD5Part0025
import Goldbach.DoubleSieve7Data150SamplesD5Part0026

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0113 : Component → Lanes × Lanes
  | .rough => (⟨2512774987844404940000000, 0⟩, ⟨2512775703536613920000000, 0⟩)
  | .score .first => (⟨0, 154635462962932159652624⟩, ⟨0, 154635418919448326686118⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨850474576218313649313882, 0⟩, ⟨850474818451713408347376, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨921353676687934701658932, 0⟩, ⟨921353939109222445495776, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1440227388860373608660774, 0⟩, ⟨1440227799068023061276432, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0113_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0113 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0113_first hr
  · exact w150D5Samples0113_second hr
  · exact w150D5Samples0113_third hr
  · exact w150D5Samples0113_fourth hr
  · exact w150D5Samples0113_fifth hr

theorem w150D5Charge0113_checked :
    blockCheck w150D5Packet0113 w150D5Samples0113 MeshSide.shared 20000000 w150D5Charge0113 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0113_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0113 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0113 b :=
  blockPrices_sound w150D5Charge0113_checked w150D5Charge0113_columns hb

theorem w150D5Charge0113_peak :
    packetPeaks w150D5Packet0113 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0113_checked w150D5Charge0113_columns (by decide)

def w150D5Charge0114 : Component → Lanes × Lanes
  | .rough => (⟨25306713036578677700000000, 0⟩, ⟨25306729373096192000000000, 0⟩)
  | .score .first => (⟨0, 1557368533601527726822400⟩, ⟨0, 1557367528257140852054690⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨5158644388270076897888730, 0⟩, ⟨5158647718385855948620800, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨17433541543768685280753000, 0⟩, ⟨17433552797832235706880000, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨26753730642639817227943840, 0⟩, ⟨26753747913266333781606400, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0114_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0114 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0114_first hr
  · exact w150D5Samples0114_second hr
  · exact w150D5Samples0114_third hr
  · exact w150D5Samples0114_fourth hr
  · exact w150D5Samples0114_fifth hr

theorem w150D5Charge0114_checked :
    blockCheck w150D5Packet0114 w150D5Samples0114 MeshSide.shared 20000000 w150D5Charge0114 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0114_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0114 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0114 b :=
  blockPrices_sound w150D5Charge0114_checked w150D5Charge0114_columns hb

theorem w150D5Charge0114_peak :
    packetPeaks w150D5Packet0114 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0114_checked w150D5Charge0114_columns (by decide)

def w150D5Charge0115 : Component → Lanes × Lanes
  | .rough => (⟨407709394652954480000000, 0⟩, ⟨407709599734680840000000, 0⟩)
  | .score .first => (⟨3140257596415805836410, 23694614888351341788252⟩, ⟨3140259738069739298904, 23694603219557288649266⟩)
  | .residual .first => (⟨3140257596415805836410, 0⟩, ⟨3140259738069739298904, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨168820173579462601350734, 155531506923634626992448⟩, ⟨168820256717712238211748, 155531400851305786735920⟩)
  | .residual .third => (⟨158671658447721592572330, 0⟩, ⟨158671766661704366291352, 0⟩)
  | .score .fourth => (⟨172871236461576363696268, 0⟩, ⟨172871354359583168536620, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨426165279107593560003980, 0⟩, ⟨426165529015823992452396, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0115_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0115 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0115_first hr
  · exact w150D5Samples0115_second hr
  · exact w150D5Samples0115_third hr
  · exact w150D5Samples0115_fourth hr
  · exact w150D5Samples0115_fifth hr

theorem w150D5Charge0115_checked :
    blockCheck w150D5Packet0115 w150D5Samples0115 MeshSide.shared 20000000 w150D5Charge0115 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0115_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0115 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0115 b :=
  blockPrices_sound w150D5Charge0115_checked w150D5Charge0115_columns hb

theorem w150D5Charge0115_peak :
    packetPeaks w150D5Packet0115 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0115_checked w150D5Charge0115_columns (by decide)

def w150D5Charge0116 : Component → Lanes × Lanes
  | .rough => (⟨175073302379733140000000, 0⟩, ⟨175073315856488300000000, 0⟩)
  | .score .first => (⟨109806832427873841304, 10725154822715362973572⟩, ⟨109806962414937938062, 10725154051133601356962⟩)
  | .residual .first => (⟨109806832427873841304, 0⟩, ⟨109806962414937938062, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨52954163899909879166554, 5359238764807433238544⟩, ⟨52954167709502438119924, 5359232420658596861248⟩)
  | .residual .third => (⟨5469039253086470702552, 0⟩, ⟨5469045727222371176606, 0⟩)
  | .score .fourth => (⟨61911221850341232198106, 0⟩, ⟨61911232701905817851872, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨189015080282542282174324, 0⟩, ⟨189015102079816191353710, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0116_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0116 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0116_first hr
  · exact w150D5Samples0116_second hr
  · exact w150D5Samples0116_third hr
  · exact w150D5Samples0116_fourth hr
  · exact w150D5Samples0116_fifth hr

theorem w150D5Charge0116_checked :
    blockCheck w150D5Packet0116 w150D5Samples0116 MeshSide.shared 20000000 w150D5Charge0116 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0116_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0116 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0116 b :=
  blockPrices_sound w150D5Charge0116_checked w150D5Charge0116_columns hb

theorem w150D5Charge0116_peak :
    packetPeaks w150D5Packet0116 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0116_checked w150D5Charge0116_columns (by decide)

def w150D5Charge0117 : Component → Lanes × Lanes
  | .rough => (⟨15595949346039293000000000, 0⟩, ⟨15595969630411185620000000, 0⟩)
  | .score .first => (⟨8747057619181193782624, 955883595621308041801352⟩, ⟨8747063172899894102238, 955882349795538257214724⟩)
  | .residual .first => (⟨8747057619181193782624, 0⟩, ⟨8747063172899894102238, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨3166277086268482239726708, 433226557645702755415056⟩, ⟨3166281212957911326350184, 433226282579844979705088⟩)
  | .residual .third => (⟨441973340199026173487712, 0⟩, ⟨441973620818602649517294, 0⟩)
  | .score .fourth => (⟨4943518533333536210420464, 0⟩, ⟨4943524671385539967060618, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨17009315890696742792203360, 0⟩, ⟨17009337666090938559562474, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0117_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0117 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0117_first hr
  · exact w150D5Samples0117_second hr
  · exact w150D5Samples0117_third hr
  · exact w150D5Samples0117_fourth hr
  · exact w150D5Samples0117_fifth hr

theorem w150D5Charge0117_checked :
    blockCheck w150D5Packet0117 w150D5Samples0117 MeshSide.shared 20000000 w150D5Charge0117 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0117_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0117 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0117 b :=
  blockPrices_sound w150D5Charge0117_checked w150D5Charge0117_columns hb

theorem w150D5Charge0117_peak :
    packetPeaks w150D5Packet0117 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0117_checked w150D5Charge0117_columns (by decide)

def w150D5Charge0118 : Component → Lanes × Lanes
  | .rough => (⟨11315686489281554220000000, 0⟩, ⟨11315690791556441620000000, 0⟩)
  | .score .first => (⟨5222484497921414049855916, 2086376931696517320⟩, ⟨5222486483389042499203266, 2086376912537417460⟩)
  | .residual .first => (⟨5222484497921414049855916, 0⟩, ⟨5222486483389042499203266, 0⟩)
  | .score .second => (⟨0, 4584146643552000000⟩, ⟨0, 4584146601456000000⟩)
  | .residual .second => (⟨4584146601456000000, 0⟩, ⟨4584146643552000000, 0⟩)
  | .score .third => (⟨0, 12111581385608232737623970⟩, ⟨0, 12111576765625451804876656⟩)
  | .residual .third => (⟨17334061263546865854732572, 0⟩, ⟨17334067868997275236827236, 0⟩)
  | .score .fourth => (⟨27169064892947118873237572, 0⟩, ⟨27169075236568580811382732, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨17337267699123505104843732, 0⟩, ⟨17337274309688623585081280, 0⟩)
  | .residual .fifth => (⟨6788829542624320728, 0⟩, ⟨6788832123062415996, 0⟩)

private theorem w150D5Charge0118_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0118 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0118_first hr
  · exact w150D5Samples0118_second hr
  · exact w150D5Samples0118_third hr
  · exact w150D5Samples0118_fourth hr
  · exact w150D5Samples0118_fifth hr

theorem w150D5Charge0118_checked :
    blockCheck w150D5Packet0118 w150D5Samples0118 MeshSide.shared 20000000 w150D5Charge0118 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0118_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0118 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0118 b :=
  blockPrices_sound w150D5Charge0118_checked w150D5Charge0118_columns hb

theorem w150D5Charge0118_peak :
    packetPeaks w150D5Packet0118 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0118_checked w150D5Charge0118_columns (by decide)

def w150D5Charge0119 : Component → Lanes × Lanes
  | .rough => (⟨2188126431069020480000000, 0⟩, ⟨2188127899042122060000000, 0⟩)
  | .score .first => (⟨1032371271764613292179808, 0⟩, ⟨1032371991019014569418426, 0⟩)
  | .residual .first => (⟨1032371271764613292179808, 0⟩, ⟨1032371991019014569418426, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 2327518119055084192220232⟩, ⟨0, 2327516571920891043171392⟩)
  | .residual .third => (⟨3359887843685504335351200, 0⟩, ⟨3359890110074098761638658, 0⟩)
  | .score .fourth => (⟨2625753030158683217412288, 0⟩, ⟨2625754791727285897273236, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3787738576139808024746784, 0⟩, ⟨3787741158572189491352076, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0119_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0119 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0119_first hr
  · exact w150D5Samples0119_second hr
  · exact w150D5Samples0119_third hr
  · exact w150D5Samples0119_fourth hr
  · exact w150D5Samples0119_fifth hr

theorem w150D5Charge0119_checked :
    blockCheck w150D5Packet0119 w150D5Samples0119 MeshSide.shared 20000000 w150D5Charge0119 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0119_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0119 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0119 b :=
  blockPrices_sound w150D5Charge0119_checked w150D5Charge0119_columns hb

theorem w150D5Charge0119_peak :
    packetPeaks w150D5Packet0119 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0119_checked w150D5Charge0119_columns (by decide)

def w150D5Charge0120 : Component → Lanes × Lanes
  | .rough => (⟨2330038694024007300000000, 0⟩, ⟨2330040478135818380000000, 0⟩)
  | .score .first => (⟨584224730286226926205670, 0⟩, ⟨584225146749635010334002, 0⟩)
  | .residual .first => (⟨584224730286226926205670, 0⟩, ⟨584225146749635010334002, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 1355051839189657567475878⟩, ⟨0, 1355050785000080626335946⟩)
  | .residual .third => (⟨1939275515286307552541616, 0⟩, ⟨1939276985939292577809880, 0⟩)
  | .score .fourth => (⟨1864032353242422254404380, 0⟩, ⟨1864033780532941585491028, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2526111501746086930149706, 0⟩, ⟨2526113388138655774473490, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0120_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0120 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0120_first hr
  · exact w150D5Samples0120_second hr
  · exact w150D5Samples0120_third hr
  · exact w150D5Samples0120_fourth hr
  · exact w150D5Samples0120_fifth hr

theorem w150D5Charge0120_checked :
    blockCheck w150D5Packet0120 w150D5Samples0120 MeshSide.shared 20000000 w150D5Charge0120 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0120_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0120 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0120 b :=
  blockPrices_sound w150D5Charge0120_checked w150D5Charge0120_columns hb

theorem w150D5Charge0120_peak :
    packetPeaks w150D5Packet0120 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0120_checked w150D5Charge0120_columns (by decide)

def w150D5Charge0121 : Component → Lanes × Lanes
  | .rough => (⟨20706225957030184540000000, 0⟩, ⟨20706243990970314240000000, 0⟩)
  | .score .first => (⟨6806769842058820245223082, 0⟩, ⟨6806777121728752160737368, 0⟩)
  | .residual .first => (⟨6806769842058820245223082, 0⟩, ⟨6806777121728752160737368, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨70413126724450522574016, 5419980728872684541242470⟩, ⟨70413143013678929608872, 5419973260606446634966546⟩)
  | .residual .third => (⟨12156329975940816357615612, 0⟩, ⟨12156344707587757772370966, 0⟩)
  | .score .fourth => (⟨20495076349532228807783542, 0⟩, ⟨20495096541934538758532352, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨23473984071790527854393970, 0⟩, ⟨23474007166274229370710258, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0121_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0121 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0121_first hr
  · exact w150D5Samples0121_second hr
  · exact w150D5Samples0121_third hr
  · exact w150D5Samples0121_fourth hr
  · exact w150D5Samples0121_fifth hr

theorem w150D5Charge0121_checked :
    blockCheck w150D5Packet0121 w150D5Samples0121 MeshSide.shared 20000000 w150D5Charge0121 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0121_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0121 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0121 b :=
  blockPrices_sound w150D5Charge0121_checked w150D5Charge0121_columns hb

theorem w150D5Charge0121_peak :
    packetPeaks w150D5Packet0121 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0121_checked w150D5Charge0121_columns (by decide)

def w150D5Charge0122 : Component → Lanes × Lanes
  | .rough => (⟨14947962108121911480000000, 0⟩, ⟨14947980147335198300000000, 0⟩)
  | .score .first => (⟨4287869896837752088225492, 0⟩, ⟨4287874264930967159774570, 0⟩)
  | .residual .first => (⟨4287869896837752088225492, 0⟩, ⟨4287874264930967159774570, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 8402402505960254901480566⟩, ⟨0, 8402391931670626732202780⟩)
  | .residual .third => (⟨12690261828508378820428272, 0⟩, ⟨12690276770891222061255136, 0⟩)
  | .score .fourth => (⟨11958378655274794057146888, 0⟩, ⟨11958393086656247041118980, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨17042498216950389614856212, 0⟩, ⟨17042517533973676553920526, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0122_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0122 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0122_first hr
  · exact w150D5Samples0122_second hr
  · exact w150D5Samples0122_third hr
  · exact w150D5Samples0122_fourth hr
  · exact w150D5Samples0122_fifth hr

theorem w150D5Charge0122_checked :
    blockCheck w150D5Packet0122 w150D5Samples0122 MeshSide.shared 20000000 w150D5Charge0122 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0122_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0122 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0122 b :=
  blockPrices_sound w150D5Charge0122_checked w150D5Charge0122_columns hb

theorem w150D5Charge0122_peak :
    packetPeaks w150D5Packet0122 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0122_checked w150D5Charge0122_columns (by decide)

def w150D5Charge0123 : Component → Lanes × Lanes
  | .rough => (⟨8806051332008873400000000, 0⟩, ⟨8806053866971333240000000, 0⟩)
  | .score .first => (⟨0, 11447870027062733212⟩, ⟨0, 11447866731611535420⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 1016097092705127651497288⟩, ⟨0, 1016096800205442267907080⟩)
  | .residual .third => (⟨1016096800205442267907080, 0⟩, ⟨1016097092705127651497288, 0⟩)
  | .score .fourth => (⟨3522425816434348565324040, 0⟩, ⟨3522426830420853478799944, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5289553749331233208248840, 0⟩, ⟨5289555272013724862737224, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0123_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0123 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0123_first hr
  · exact w150D5Samples0123_second hr
  · exact w150D5Samples0123_third hr
  · exact w150D5Samples0123_fourth hr
  · exact w150D5Samples0123_fifth hr

theorem w150D5Charge0123_checked :
    blockCheck w150D5Packet0123 w150D5Samples0123 MeshSide.shared 20000000 w150D5Charge0123 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0123_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0123 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0123 b :=
  blockPrices_sound w150D5Charge0123_checked w150D5Charge0123_columns hb

theorem w150D5Charge0123_peak :
    packetPeaks w150D5Packet0123 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0123_checked w150D5Charge0123_columns (by decide)

def w150D5Charge0124 : Component → Lanes × Lanes
  | .rough => (⟨4781952573364572560000000, 0⟩, ⟨4781954011886294380000000, 0⟩)
  | .score .first => (⟨953663617325002873747766, 3139284850237601154690⟩, ⟨953663904948553712515140, 3139284759170992598790⟩)
  | .residual .first => (⟨953663617325002873747766, 0⟩, ⟨953663904948553712515140, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4918164496969618014822, 36686735223244863858360⟩, ⟨4918164639639237185442, 36686724158582566336884⟩)
  | .residual .third => (⟨990350341483585440084650, 0⟩, ⟨990350640171798576373500, 0⟩)
  | .score .fourth => (⟨1907342501529160090743536, 0⟩, ⟨1907343076780864011776628, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4344165453540797055518846, 0⟩, ⟨4344166763185407369771530, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0124_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0124 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0124_first hr
  · exact w150D5Samples0124_second hr
  · exact w150D5Samples0124_third hr
  · exact w150D5Samples0124_fourth hr
  · exact w150D5Samples0124_fifth hr

theorem w150D5Charge0124_checked :
    blockCheck w150D5Packet0124 w150D5Samples0124 MeshSide.shared 20000000 w150D5Charge0124 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0124_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0124 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0124 b :=
  blockPrices_sound w150D5Charge0124_checked w150D5Charge0124_columns hb

theorem w150D5Charge0124_peak :
    packetPeaks w150D5Packet0124 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0124_checked w150D5Charge0124_columns (by decide)

def w150D5Charge0125 : Component → Lanes × Lanes
  | .rough => (⟨4085006949788639420000000, 0⟩, ⟨4085008510135352260000000, 0⟩)
  | .score .first => (⟨2223560408650027670869650, 421221209301742739310⟩, ⟨2223561260694442485297100, 421221201253882778780⟩)
  | .residual .first => (⟨2223560408650027670869650, 0⟩, ⟨2223561260694442485297100, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨6423338243106824346988, 1440627000527927412590188⟩, ⟨6423338365831242077526, 1440626448495378847984002⟩)
  | .residual .third => (⟨3664186857145406518853652, 0⟩, ⟨3664188261222369897887288, 0⟩)
  | .score .fourth => (⟨4749873383043077023992594, 0⟩, ⟨4749875203143428111525904, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5436432895514833789746114, 0⟩, ⟨5436434976414305961873254, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0125_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0125 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0125_first hr
  · exact w150D5Samples0125_second hr
  · exact w150D5Samples0125_third hr
  · exact w150D5Samples0125_fourth hr
  · exact w150D5Samples0125_fifth hr

theorem w150D5Charge0125_checked :
    blockCheck w150D5Packet0125 w150D5Samples0125 MeshSide.shared 20000000 w150D5Charge0125 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0125_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0125 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0125 b :=
  blockPrices_sound w150D5Charge0125_checked w150D5Charge0125_columns hb

theorem w150D5Charge0125_peak :
    packetPeaks w150D5Packet0125 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0125_checked w150D5Charge0125_columns (by decide)

def w150D5Charge0126 : Component → Lanes × Lanes
  | .rough => (⟨23340063572243754080000000, 0⟩, ⟨23340082610675629960000000, 0⟩)
  | .score .first => (⟨7361066271624023566138864, 0⟩, ⟨7361072276027495406363668, 0⟩)
  | .residual .first => (⟨7361066271624023566138864, 0⟩, ⟨7361072276027495406363668, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2872587660179328930897632, 0⟩, ⟨2872590003341947427578984, 0⟩)
  | .residual .third => (⟨4488478611444694635241232, 0⟩, ⟨4488482272685547978784684, 0⟩)
  | .score .fourth => (⟨17894063520760473882377584, 0⟩, ⟨17894078116903636397232308, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨20567922209653933369161056, 0⟩, ⟨20567938986856986173516872, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0126_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0126 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0126_first hr
  · exact w150D5Samples0126_second hr
  · exact w150D5Samples0126_third hr
  · exact w150D5Samples0126_fourth hr
  · exact w150D5Samples0126_fifth hr

theorem w150D5Charge0126_checked :
    blockCheck w150D5Packet0126 w150D5Samples0126 MeshSide.shared 20000000 w150D5Charge0126 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0126_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0126 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0126 b :=
  blockPrices_sound w150D5Charge0126_checked w150D5Charge0126_columns hb

theorem w150D5Charge0126_peak :
    packetPeaks w150D5Packet0126 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0126_checked w150D5Charge0126_columns (by decide)

def w150D5Charge0127 : Component → Lanes × Lanes
  | .rough => (⟨8628418780804347560000000, 0⟩, ⟨8628425855822269200000000, 0⟩)
  | .score .first => (⟨908540638857509582537228, 0⟩, ⟨908541288919093816754576, 0⟩)
  | .residual .first => (⟨908540638857509582537228, 0⟩, ⟨908541288919093816754576, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4796334803979284235893818, 0⟩, ⟨4796338939293413024705914, 0⟩)
  | .residual .third => (⟨160609444493870873621050, 0⟩, ⟨160609490767699169257150, 0⟩)
  | .score .fourth => (⟨3189535792407555705885806, 0⟩, ⟨3189538394011923982579254, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4071642549480638630071042, 0⟩, ⟨4071645689885554890760978, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0127_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0127 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0127_first hr
  · exact w150D5Samples0127_second hr
  · exact w150D5Samples0127_third hr
  · exact w150D5Samples0127_fourth hr
  · exact w150D5Samples0127_fifth hr

theorem w150D5Charge0127_checked :
    blockCheck w150D5Packet0127 w150D5Samples0127 MeshSide.shared 20000000 w150D5Charge0127 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0127_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0127 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0127 b :=
  blockPrices_sound w150D5Charge0127_checked w150D5Charge0127_columns hb

theorem w150D5Charge0127_peak :
    packetPeaks w150D5Packet0127 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0127_checked w150D5Charge0127_columns (by decide)

def w150D5Charge0128 : Component → Lanes × Lanes
  | .rough => (⟨2334334182719306240000000, 0⟩, ⟨2334334797278914280000000, 0⟩)
  | .score .first => (⟨89267851842983314762284, 0⟩, ⟨89267874848742421363128, 0⟩)
  | .residual .first => (⟨89267851842983314762284, 0⟩, ⟨89267874848742421363128, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1291074301192820026329096, 0⟩, ⟨1291074640756523805197028, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨825584793662503111489614, 0⟩, ⟨825585014795061362178930, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1003151869012025806738404, 0⟩, ⟨1003152132808502818587528, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0128_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0128 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0128_first hr
  · exact w150D5Samples0128_second hr
  · exact w150D5Samples0128_third hr
  · exact w150D5Samples0128_fourth hr
  · exact w150D5Samples0128_fifth hr

theorem w150D5Charge0128_checked :
    blockCheck w150D5Packet0128 w150D5Samples0128 MeshSide.shared 20000000 w150D5Charge0128 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0128_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0128 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0128 b :=
  blockPrices_sound w150D5Charge0128_checked w150D5Charge0128_columns hb

theorem w150D5Charge0128_peak :
    packetPeaks w150D5Packet0128 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0128_checked w150D5Charge0128_columns (by decide)

def w150D5ChargePage008 : Component → Lanes × Lanes
  | .rough => (⟨147462087137951234540000000, 0⟩, ⟨147462200582444848600000000, 0⟩)
  | .score .first => (⟨29481816149216398483206098, 2705881402203332736182732⟩, ⟨29481838743129123813100448, 2705879094446887350292210⟩)
  | .residual .first => (⟨29481816149216398483206098, 0⟩, ⟨29481838743129123813100448, 0⟩)
  | .score .second => (⟨0, 4584146643552000000⟩, ⟨0, 4584146601456000000⟩)
  | .residual .second => (⟨4584146601456000000, 0⟩, ⟨4584146643552000000, 0⟩)
  | .score .third => (⟨18438921783052205425502980, 32704062710476358683635000⟩, ⟨18438936403633729026003798, 32704036203534709887083542⟩)
  | .residual .third => (⟨58405652519640706893139530, 0⟩, ⟨58405698634249719070687038, 0⟩)
  | .score .fourth => (⟨119734327301094439378524614, 0⟩, ⟨119734414068863848543716182, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨150698923073870848859460984, 0⟩, ⟨150699041387332792439036428, 0⟩)
  | .residual .fifth => (⟨6788829542624320728, 0⟩, ⟨6788832123062415996, 0⟩)

theorem w150D5ChargePage008_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page008.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage008 b := by
  have h1 := w150D5Charge0113_price hb
  have h2 := w150D5Charge0114_price hb
  have h3 := w150D5Charge0115_price hb
  have h4 := w150D5Charge0116_price hb
  have h5 := w150D5Charge0117_price hb
  have h6 := w150D5Charge0118_price hb
  have h7 := w150D5Charge0119_price hb
  have h8 := w150D5Charge0120_price hb
  have h9 := w150D5Charge0121_price hb
  have h10 := w150D5Charge0122_price hb
  have h11 := w150D5Charge0123_price hb
  have h12 := w150D5Charge0124_price hb
  have h13 := w150D5Charge0125_price hb
  have h14 := w150D5Charge0126_price hb
  have h15 := w150D5Charge0127_price hb
  have h16 := w150D5Charge0128_price hb
  simp only [w150D5Page008, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage008_peak :
    packetPeaks (w150D5Page008.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page008, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0113_peak, w150D5Charge0114_peak, w150D5Charge0115_peak, w150D5Charge0116_peak, w150D5Charge0117_peak, w150D5Charge0118_peak, w150D5Charge0119_peak, w150D5Charge0120_peak, w150D5Charge0121_peak, w150D5Charge0122_peak, w150D5Charge0123_peak, w150D5Charge0124_peak, w150D5Charge0125_peak, w150D5Charge0126_peak, w150D5Charge0127_peak, w150D5Charge0128_peak]


end Goldbach.DS7.Finite
