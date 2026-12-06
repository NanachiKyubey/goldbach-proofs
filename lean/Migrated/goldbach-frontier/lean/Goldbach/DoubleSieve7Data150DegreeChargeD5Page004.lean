import Goldbach.DoubleSieve7Data150DegreeD5Page004
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0010
import Goldbach.DoubleSieve7Data150SamplesD5Part0011
import Goldbach.DoubleSieve7Data150SamplesD5Part0012
import Goldbach.DoubleSieve7Data150SamplesD5Part0013

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0049 : Component → Lanes × Lanes
  | .rough => (⟨25917247708627681640000000, 0⟩, ⟨25917256094189524040000000, 0⟩)
  | .score .first => (⟨0, 6778396567148718698469196⟩, ⟨0, 6778394373989712993357436⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨6977687641969976414096380, 0⟩, ⟨6977689899610598462527180, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨3455689181853726245310220, 0⟩, ⟨3455690299946807282635420, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨11563060408672136909499084, 0⟩, ⟨11563064149916548137970524, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0049_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0049 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0049_first hr
  · exact w150D5Samples0049_second hr
  · exact w150D5Samples0049_third hr
  · exact w150D5Samples0049_fourth hr
  · exact w150D5Samples0049_fifth hr

theorem w150D5Charge0049_checked :
    blockCheck w150D5Packet0049 w150D5Samples0049 MeshSide.shared 20000000 w150D5Charge0049 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0049_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0049 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0049 b :=
  blockPrices_sound w150D5Charge0049_checked w150D5Charge0049_columns hb

theorem w150D5Charge0049_peak :
    packetPeaks w150D5Packet0049 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0049_checked w150D5Charge0049_columns (by decide)

def w150D5Charge0050 : Component → Lanes × Lanes
  | .rough => (⟨9432592156076540700000000, 0⟩, ⟨9432594040651355160000000, 0⟩)
  | .score .first => (⟨1157077724032427418859616, 36035291799784592430156⟩, ⟨1157077963697723221266776, 36035288590500692249394⟩)
  | .residual .first => (⟨1157077724032427418859616, 0⟩, ⟨1157077963697723221266776, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2580736584995309984384630, 0⟩, ⟨2580737096523824743659500, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨4108174358670987626988708, 0⟩, ⟨4108175178420405034196936, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3565875432076267359051834, 0⟩, ⟨3565876107425005408967124, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0050_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0050 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0050_first hr
  · exact w150D5Samples0050_second hr
  · exact w150D5Samples0050_third hr
  · exact w150D5Samples0050_fourth hr
  · exact w150D5Samples0050_fifth hr

theorem w150D5Charge0050_checked :
    blockCheck w150D5Packet0050 w150D5Samples0050 MeshSide.shared 20000000 w150D5Charge0050 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0050_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0050 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0050 b :=
  blockPrices_sound w150D5Charge0050_checked w150D5Charge0050_columns hb

theorem w150D5Charge0050_peak :
    packetPeaks w150D5Packet0050 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0050_checked w150D5Charge0050_columns (by decide)

def w150D5Charge0051 : Component → Lanes × Lanes
  | .rough => (⟨90553442353686266940000000, 0⟩, ⟨90553482971837158640000000, 0⟩)
  | .score .first => (⟨16696407905476668409197176, 14638657939099901302454496⟩, ⟨16696410310844143925890066, 14638644810267086646172896⟩)
  | .residual .first => (⟨16696407905476668409197176, 0⟩, ⟨16696410310844143925890066, 0⟩)
  | .score .second => (⟨0, 39685158851365227248000000⟩, ⟨0, 39685131330823086448000000⟩)
  | .residual .second => (⟨39685131330823086448000000, 0⟩, ⟨39685158851365227248000000, 0⟩)
  | .score .third => (⟨14732062563722209789933236, 6884487253744996953298496⟩, ⟨14732064758216362735559210, 6884481506187309089935540⟩)
  | .residual .third => (⟨8945697510129859025235960, 0⟩, ⟨8945703485767095260567976, 0⟩)
  | .score .fourth => (⟨121566647536768738381228204, 0⟩, ⟨121566707326070166222000460, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨100832770813457366075459470, 0⟩, ⟨100832810838187804937719340, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0051_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0051 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0051_first hr
  · exact w150D5Samples0051_second hr
  · exact w150D5Samples0051_third hr
  · exact w150D5Samples0051_fourth hr
  · exact w150D5Samples0051_fifth hr

theorem w150D5Charge0051_checked :
    blockCheck w150D5Packet0051 w150D5Samples0051 MeshSide.shared 20000000 w150D5Charge0051 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0051_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0051 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0051 b :=
  blockPrices_sound w150D5Charge0051_checked w150D5Charge0051_columns hb

theorem w150D5Charge0051_peak :
    packetPeaks w150D5Packet0051 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0051_checked w150D5Charge0051_columns (by decide)

def w150D5Charge0052 : Component → Lanes × Lanes
  | .rough => (⟨72076870341276902440000000, 0⟩, ⟨72076926676313077520000000, 0⟩)
  | .score .first => (⟨12774464199676339718952810, 12306107386778158950⟩, ⟨12774475207742899952542670, 12306105445342306470⟩)
  | .residual .first => (⟨12774464199676339718952810, 0⟩, ⟨12774475207742899952542670, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨23581517245328711179669496, 0⟩, ⟨23581536011199468278130252, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨34996759580143972987005536, 0⟩, ⟨34996788582619650629515276, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨57913491328867395494240256, 0⟩, ⟨57913539071045498509843428, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0052_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0052 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0052_first hr
  · exact w150D5Samples0052_second hr
  · exact w150D5Samples0052_third hr
  · exact w150D5Samples0052_fourth hr
  · exact w150D5Samples0052_fifth hr

theorem w150D5Charge0052_checked :
    blockCheck w150D5Packet0052 w150D5Samples0052 MeshSide.shared 20000000 w150D5Charge0052 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0052_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0052 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0052 b :=
  blockPrices_sound w150D5Charge0052_checked w150D5Charge0052_columns hb

theorem w150D5Charge0052_peak :
    packetPeaks w150D5Packet0052 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0052_checked w150D5Charge0052_columns (by decide)

def w150D5Charge0053 : Component → Lanes × Lanes
  | .rough => (⟨73412069895649795680000000, 0⟩, ⟨73412127552633249200000000, 0⟩)
  | .score .first => (⟨34531864494286777797559176, 0⟩, ⟨34531889903146322483139032, 0⟩)
  | .residual .first => (⟨34531864494286777797559176, 0⟩, ⟨34531889903146322483139032, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨30386145087952226689391964, 0⟩, ⟨30386168614444948837282456, 0⟩)
  | .residual .third => (⟨4145730964427006872768872, 0⟩, ⟨4145732846803942203089824, 0⟩)
  | .score .fourth => (⟨70671235511506849463980710, 0⟩, ⟨70671288140311164167952080, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨105565495117414650344665344, 0⟩, ⟨105565575707299763457752424, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0053_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0053 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0053_first hr
  · exact w150D5Samples0053_second hr
  · exact w150D5Samples0053_third hr
  · exact w150D5Samples0053_fourth hr
  · exact w150D5Samples0053_fifth hr

theorem w150D5Charge0053_checked :
    blockCheck w150D5Packet0053 w150D5Samples0053 MeshSide.shared 20000000 w150D5Charge0053 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0053_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0053 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0053 b :=
  blockPrices_sound w150D5Charge0053_checked w150D5Charge0053_columns hb

theorem w150D5Charge0053_peak :
    packetPeaks w150D5Packet0053 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0053_checked w150D5Charge0053_columns (by decide)

def w150D5Charge0054 : Component → Lanes × Lanes
  | .rough => (⟨29215703940906612480000000, 0⟩, ⟨29215732974958282340000000, 0⟩)
  | .score .first => (⟨516554356148392372221960, 161906081988057301131950⟩, ⟨516554681507401632665310, 161905955333485485150118⟩)
  | .residual .first => (⟨516554356148392372221960, 0⟩, ⟨516554681507401632665310, 0⟩)
  | .score .second => (⟨0, 21693637369798894608000000⟩, ⟨0, 21693615350920514608000000⟩)
  | .residual .second => (⟨21693615350920514608000000, 0⟩, ⟨21693637369798894608000000, 0⟩)
  | .score .third => (⟨733901768467404244384358, 1147295129348526789962340⟩, ⟨733902281493706588169908, 1147293964852620065687340⟩)
  | .residual .third => (⟨1263187701193272698760812, 0⟩, ⟨1263188938686475421936532, 0⟩)
  | .score .fourth => (⟨60661911958720203159296752, 41256014153235663903744⟩, ⟨60661973143335997580201322, 41255981882390338194432⟩)
  | .residual .fourth => (⟨41255981882390338194432, 0⟩, ⟨41256014153235663903744, 0⟩)
  | .score .fifth => (⟨53978291335792207133669020, 0⟩, ⟨53978345399519267954962710, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0054_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0054 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0054_first hr
  · exact w150D5Samples0054_second hr
  · exact w150D5Samples0054_third hr
  · exact w150D5Samples0054_fourth hr
  · exact w150D5Samples0054_fifth hr

theorem w150D5Charge0054_checked :
    blockCheck w150D5Packet0054 w150D5Samples0054 MeshSide.shared 20000000 w150D5Charge0054 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0054_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0054 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0054 b :=
  blockPrices_sound w150D5Charge0054_checked w150D5Charge0054_columns hb

theorem w150D5Charge0054_peak :
    packetPeaks w150D5Packet0054 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0054_checked w150D5Charge0054_columns (by decide)

def w150D5Charge0055 : Component → Lanes × Lanes
  | .rough => (⟨51004630067825811400000000, 0⟩, ⟨51004656187602125680000000, 0⟩)
  | .score .first => (⟨3791800638997437957154020, 0⟩, ⟨3791802547994532167338424, 0⟩)
  | .residual .first => (⟨3791800638997437957154020, 0⟩, ⟨3791802547994532167338424, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨17152125262935899110157316, 0⟩, ⟨17152134035916632750794832, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨15154933460206079012390232, 0⟩, ⟨15154941168282958730913288, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨46248619346936068852949820, 0⟩, ⟨46248642951735810542683440, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0055_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0055 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0055_first hr
  · exact w150D5Samples0055_second hr
  · exact w150D5Samples0055_third hr
  · exact w150D5Samples0055_fourth hr
  · exact w150D5Samples0055_fifth hr

theorem w150D5Charge0055_checked :
    blockCheck w150D5Packet0055 w150D5Samples0055 MeshSide.shared 20000000 w150D5Charge0055 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0055_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0055 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0055 b :=
  blockPrices_sound w150D5Charge0055_checked w150D5Charge0055_columns hb

theorem w150D5Charge0055_peak :
    packetPeaks w150D5Packet0055 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0055_checked w150D5Charge0055_columns (by decide)

def w150D5Charge0056 : Component → Lanes × Lanes
  | .rough => (⟨849349657631591080000000, 0⟩, ⟨849349736540663780000000, 0⟩)
  | .score .first => (⟨20713391026378929225792, 185450049881658632481840⟩, ⟨20713404240790423131874, 185450037068775578695836⟩)
  | .residual .first => (⟨20713391026378929225792, 0⟩, ⟨20713404240790423131874, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨245548879974666092319580, 0⟩, ⟨245548906893615456674698, 0⟩)
  | .residual .third => (⟨169775633975656170240, 0⟩, ⟨169775742286511024280, 0⟩)
  | .score .fourth => (⟨48185206867004659341952, 181195509195850047741720⟩, ⟨48185233279196242832220, 181195496276074861768020⟩)
  | .residual .fourth => (⟨181195496276074861768020, 0⟩, ⟨181195509195850047741720, 0⟩)
  | .score .fifth => (⟨502308028640353768695084, 0⟩, ⟨502308104842598524204470, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0056_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0056 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0056_first hr
  · exact w150D5Samples0056_second hr
  · exact w150D5Samples0056_third hr
  · exact w150D5Samples0056_fourth hr
  · exact w150D5Samples0056_fifth hr

theorem w150D5Charge0056_checked :
    blockCheck w150D5Packet0056 w150D5Samples0056 MeshSide.shared 20000000 w150D5Charge0056 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0056_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0056 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0056 b :=
  blockPrices_sound w150D5Charge0056_checked w150D5Charge0056_columns hb

theorem w150D5Charge0056_peak :
    packetPeaks w150D5Packet0056 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0056_checked w150D5Charge0056_columns (by decide)

def w150D5Charge0057 : Component → Lanes × Lanes
  | .rough => (⟨55461998373844700000000, 0⟩, ⟨55462018350416820000000, 0⟩)
  | .score .first => (⟨2515574887903573758162, 26526414020816631489696⟩, ⟨2515575133101973778176, 26526400883315416984128⟩)
  | .residual .first => (⟨2515574887903573758162, 0⟩, ⟨2515575133101973778176, 0⟩)
  | .score .second => (⟨0, 90947497334234544000000⟩, ⟨0, 90947452291476192000000⟩)
  | .residual .second => (⟨90947452291476192000000, 0⟩, ⟨90947497334234544000000, 0⟩)
  | .score .third => (⟨7054072674112550234510, 36583085117711839916736⟩, ⟨7054073183059128248920, 36583066999532549374848⟩)
  | .residual .third => (⟨36583066999532549374848, 0⟩, ⟨36583085117711839916736, 0⟩)
  | .score .fourth => (⟨74981278613155724820710, 0⟩, ⟨74981312977304857053600, 0⟩)
  | .residual .fourth => (⟨22736787283325471769840, 0⟩, ⟨22736798543977524137880, 0⟩)
  | .score .fifth => (⟨92907913763123170980306, 0⟩, ⟨92907949270906232216094, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0057_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0057 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0057_first hr
  · exact w150D5Samples0057_second hr
  · exact w150D5Samples0057_third hr
  · exact w150D5Samples0057_fourth hr
  · exact w150D5Samples0057_fifth hr

theorem w150D5Charge0057_checked :
    blockCheck w150D5Packet0057 w150D5Samples0057 MeshSide.shared 20000000 w150D5Charge0057 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0057_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0057 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0057 b :=
  blockPrices_sound w150D5Charge0057_checked w150D5Charge0057_columns hb

theorem w150D5Charge0057_peak :
    packetPeaks w150D5Packet0057 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0057_checked w150D5Charge0057_columns (by decide)

def w150D5Charge0058 : Component → Lanes × Lanes
  | .rough => (⟨19860911283970050620000000, 0⟩, ⟨19860922164811307520000000, 0⟩)
  | .score .first => (⟨0, 18944203856402672018081184⟩, ⟨0, 18944193477740979992247716⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 47666213195547138048000000⟩, ⟨0, 47666187081528121488000000⟩)
  | .residual .second => (⟨47666187081528121488000000, 0⟩, ⟨47666213195547138048000000, 0⟩)
  | .score .third => (⟨0, 19784531606428425051562988⟩, ⟨0, 19784520767426292476095866⟩)
  | .residual .third => (⟨19784520767426292476095866, 0⟩, ⟨19784531606428425051562988, 0⟩)
  | .score .fourth => (⟨47665594598200868048509418, 0⟩, ⟨47665620712209096749659158, 0⟩)
  | .residual .fourth => (⟨632203633598016375742, 0⟩, ⟨632203666147479635482, 0⟩)
  | .score .fifth => (⟨38010641686517426300401854, 0⟩, ⟨38010662510758744412985316, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0058_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0058 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0058_first hr
  · exact w150D5Samples0058_second hr
  · exact w150D5Samples0058_third hr
  · exact w150D5Samples0058_fourth hr
  · exact w150D5Samples0058_fifth hr

theorem w150D5Charge0058_checked :
    blockCheck w150D5Packet0058 w150D5Samples0058 MeshSide.shared 20000000 w150D5Charge0058 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0058_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0058 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0058 b :=
  blockPrices_sound w150D5Charge0058_checked w150D5Charge0058_columns hb

theorem w150D5Charge0058_peak :
    packetPeaks w150D5Packet0058 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0058_checked w150D5Charge0058_columns (by decide)

def w150D5Charge0059 : Component → Lanes × Lanes
  | .rough => (⟨71982022245907024700000000, 0⟩, ⟨71982088752916483880000000, 0⟩)
  | .score .first => (⟨9879919337196869947996914, 48241323211277536796088896⟩, ⟨9879928000684648740742044, 48241277678351004960719448⟩)
  | .residual .first => (⟨9879919337196869947996914, 0⟩, ⟨9879928000684648740742044, 0⟩)
  | .score .second => (⟨0, 121381184406009101568000000⟩, ⟨0, 121381069839488450784000000⟩)
  | .residual .second => (⟨121381069839488450784000000, 0⟩, ⟨121381184406009101568000000, 0⟩)
  | .score .third => (⟨0, 73269655095923839657196302⟩, ⟨0, 73269587472903811331765664⟩)
  | .residual .third => (⟨83149506810100681279762578, 0⟩, ⟨83149583096608488397938346, 0⟩)
  | .score .fourth => (⟨163901330338871832091348692, 0⟩, ⟨163901475035290336750429448, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨129932580631764573686702064, 0⟩, ⟨129932701050045648645026504, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0059_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0059 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0059_first hr
  · exact w150D5Samples0059_second hr
  · exact w150D5Samples0059_third hr
  · exact w150D5Samples0059_fourth hr
  · exact w150D5Samples0059_fifth hr

theorem w150D5Charge0059_checked :
    blockCheck w150D5Packet0059 w150D5Samples0059 MeshSide.shared 20000000 w150D5Charge0059 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0059_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0059 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0059 b :=
  blockPrices_sound w150D5Charge0059_checked w150D5Charge0059_columns hb

theorem w150D5Charge0059_peak :
    packetPeaks w150D5Packet0059 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0059_checked w150D5Charge0059_columns (by decide)

def w150D5Charge0060 : Component → Lanes × Lanes
  | .rough => (⟨43105284108347915140000000, 0⟩, ⟨43105317945242317640000000, 0⟩)
  | .score .first => (⟨19447453505939055182512898, 0⟩, ⟨19447470148233183183352996, 0⟩)
  | .residual .first => (⟨19447453505939055182512898, 0⟩, ⟨19447470148233183183352996, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4083841341402701376877052, 6821983538867862223797332⟩, ⟨4083843040233919511181192, 6821975724601247696354448⟩)
  | .residual .third => (⟨22185587889137601501990294, 0⟩, ⟨22185610646867125895969136, 0⟩)
  | .score .fourth => (⟨42077695995106125646565432, 0⟩, ⟨42077731391704917024330412, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨45266706294978703949702384, 0⟩, ⟨45266745696946249525958908, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0060_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0060 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0060_first hr
  · exact w150D5Samples0060_second hr
  · exact w150D5Samples0060_third hr
  · exact w150D5Samples0060_fourth hr
  · exact w150D5Samples0060_fifth hr

theorem w150D5Charge0060_checked :
    blockCheck w150D5Packet0060 w150D5Samples0060 MeshSide.shared 20000000 w150D5Charge0060 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0060_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0060 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0060 b :=
  blockPrices_sound w150D5Charge0060_checked w150D5Charge0060_columns hb

theorem w150D5Charge0060_peak :
    packetPeaks w150D5Packet0060 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0060_checked w150D5Charge0060_columns (by decide)

def w150D5Charge0061 : Component → Lanes × Lanes
  | .rough => (⟨32300779081633174180000000, 0⟩, ⟨32300819599684318980000000, 0⟩)
  | .score .first => (⟨13749760235079362652921506, 0⟩, ⟨13749778247475577890819618, 0⟩)
  | .residual .first => (⟨13749760235079362652921506, 0⟩, ⟨13749778247475577890819618, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 26847973787358042244030558⟩, ⟨0, 26847938224931325237701818⟩)
  | .residual .third => (⟨40597698460010687890623324, 0⟩, ⟨40597752034833620134850176, 0⟩)
  | .score .fourth => (⟨34706081305055955389542382, 0⟩, ⟨34706126283354098835485940, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨46809477289696436640812330, 0⟩, ⟨46809537635769246982818238, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0061_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0061 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0061_first hr
  · exact w150D5Samples0061_second hr
  · exact w150D5Samples0061_third hr
  · exact w150D5Samples0061_fourth hr
  · exact w150D5Samples0061_fifth hr

theorem w150D5Charge0061_checked :
    blockCheck w150D5Packet0061 w150D5Samples0061 MeshSide.shared 20000000 w150D5Charge0061 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0061_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0061 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0061 b :=
  blockPrices_sound w150D5Charge0061_checked w150D5Charge0061_columns hb

theorem w150D5Charge0061_peak :
    packetPeaks w150D5Packet0061 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0061_checked w150D5Charge0061_columns (by decide)

def w150D5Charge0062 : Component → Lanes × Lanes
  | .rough => (⟨36378125458492357320000000, 0⟩, ⟨36378162018619943700000000, 0⟩)
  | .score .first => (⟨9183198870678614258084806, 22589876710630052190⟩, ⟨9183211027040488233267648, 22589864200777764810⟩)
  | .residual .first => (⟨9183198870678614258084806, 0⟩, ⟨9183211027040488233267648, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 11412942791514743016170700⟩, ⟨0, 11412929021520506207766954⟩)
  | .residual .third => (⟨20596127892199120465851760, 0⟩, ⟨20596153818555231249438348, 0⟩)
  | .score .fourth => (⟨25921030148779398253337150, 0⟩, ⟨25921059823682533139457252, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨38802560616728231041773334, 0⟩, ⟨38802605106331222136586192, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0062_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0062 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0062_first hr
  · exact w150D5Samples0062_second hr
  · exact w150D5Samples0062_third hr
  · exact w150D5Samples0062_fourth hr
  · exact w150D5Samples0062_fifth hr

theorem w150D5Charge0062_checked :
    blockCheck w150D5Packet0062 w150D5Samples0062 MeshSide.shared 20000000 w150D5Charge0062 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0062_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0062 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0062 b :=
  blockPrices_sound w150D5Charge0062_checked w150D5Charge0062_columns hb

theorem w150D5Charge0062_peak :
    packetPeaks w150D5Packet0062 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0062_checked w150D5Charge0062_columns (by decide)

def w150D5Charge0063 : Component → Lanes × Lanes
  | .rough => (⟨30958662496923040320000000, 0⟩, ⟨30958677852092774280000000, 0⟩)
  | .score .first => (⟨5952767046401458951355350, 275679652921152999370506⟩, ⟨5952770079572491117996950, 275679609259145398153454⟩)
  | .residual .first => (⟨5952767046401458951355350, 0⟩, ⟨5952770079572491117996950, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1118710993996728888397158, 0⟩, ⟨1118711412360608735385882, 0⟩)
  | .residual .third => (⟨5265949491757137989517610, 0⟩, ⟨5265952174967371271876970, 0⟩)
  | .score .fourth => (⟨15874219246761619366613806, 0⟩, ⟨15874227335305502793171414, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨27631410816020428149620078, 0⟩, ⟨27631424846917490376923802, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0063_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0063 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0063_first hr
  · exact w150D5Samples0063_second hr
  · exact w150D5Samples0063_third hr
  · exact w150D5Samples0063_fourth hr
  · exact w150D5Samples0063_fifth hr

theorem w150D5Charge0063_checked :
    blockCheck w150D5Packet0063 w150D5Samples0063 MeshSide.shared 20000000 w150D5Charge0063 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0063_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0063 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0063 b :=
  blockPrices_sound w150D5Charge0063_checked w150D5Charge0063_columns hb

theorem w150D5Charge0063_peak :
    packetPeaks w150D5Packet0063 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0063_checked w150D5Charge0063_columns (by decide)

def w150D5Charge0064 : Component → Lanes × Lanes
  | .rough => (⟨68378814494869842480000000, 0⟩, ⟨68378846493735929140000000, 0⟩)
  | .score .first => (⟨37170577890926124493402440, 75442272324541396812108⟩, ⟨37170593389060349550612050, 75442154721083696145024⟩)
  | .residual .first => (⟨37170577890926124493402440, 0⟩, ⟨37170593389060349550612050, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨30686563159734588674773992, 0⟩, ⟨30686579962629774697297086, 0⟩)
  | .residual .third => (⟨11897746476165039986819568, 0⟩, ⟨11897750754517470994854716, 0⟩)
  | .score .fourth => (⟨64813809148049443910003904, 0⟩, ⟨64813836571720573521650508, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨46607223061787289021603720, 0⟩, ⟨46607242053047882128462030, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0064_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0064 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0064_first hr
  · exact w150D5Samples0064_second hr
  · exact w150D5Samples0064_third hr
  · exact w150D5Samples0064_fourth hr
  · exact w150D5Samples0064_fifth hr

theorem w150D5Charge0064_checked :
    blockCheck w150D5Packet0064 w150D5Samples0064 MeshSide.shared 20000000 w150D5Charge0064 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0064_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0064 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0064 b :=
  blockPrices_sound w150D5Charge0064_checked w150D5Charge0064_columns hb

theorem w150D5Charge0064_peak :
    packetPeaks w150D5Packet0064 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0064_checked w150D5Charge0064_columns (by decide)

def w150D5ChargePage004 : Component → Lanes × Lanes
  | .rough => (⟨655481967290198451820000000, 0⟩, ⟨655482423080178928320000000, 0⟩)
  | .score .first => (⟨164875075170753811663202626, 89363656232848937777021168⟩, ⟨164875190486373654496543634, 89363584682174736979946730⟩)
  | .residual .first => (⟨164875075170753811663202626, 0⟩, ⟨164875190486373654496543634, 0⟩)
  | .score .second => (⟨0, 230517141320054596016000000⟩, ⟨0, 230516951055051649520000000⟩)
  | .residual .second => (⟨230516951055051649520000000, 0⟩, ⟨230517141320054596016000000, 0⟩)
  | .score .third => (⟨132285894603154534994619672, 146205452288304147775935452⟩, ⟨132285970092706519924911116, 146205309749422644654682478⟩)
  | .residual .third => (⟨217868506805180208392971732, 0⟩, ⟨217868712264895244233026028, 0⟩)
  | .score .fourth => (⟨705698278854175959966283808, 222451523349085711645464⟩, ⟨705698807538510709561484734, 222451478158465199962452⟩)
  | .residual .fourth => (⟨245820469075388688108034, 0⟩, ⟨245820525559210715418826, 0⟩)
  | .score .fifth => (⟨753323420123112657899825982, 0⟩, ⟨753323989179059687915080544, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D5ChargePage004_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page004.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage004 b := by
  have h1 := w150D5Charge0049_price hb
  have h2 := w150D5Charge0050_price hb
  have h3 := w150D5Charge0051_price hb
  have h4 := w150D5Charge0052_price hb
  have h5 := w150D5Charge0053_price hb
  have h6 := w150D5Charge0054_price hb
  have h7 := w150D5Charge0055_price hb
  have h8 := w150D5Charge0056_price hb
  have h9 := w150D5Charge0057_price hb
  have h10 := w150D5Charge0058_price hb
  have h11 := w150D5Charge0059_price hb
  have h12 := w150D5Charge0060_price hb
  have h13 := w150D5Charge0061_price hb
  have h14 := w150D5Charge0062_price hb
  have h15 := w150D5Charge0063_price hb
  have h16 := w150D5Charge0064_price hb
  simp only [w150D5Page004, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage004_peak :
    packetPeaks (w150D5Page004.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page004, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0049_peak, w150D5Charge0050_peak, w150D5Charge0051_peak, w150D5Charge0052_peak, w150D5Charge0053_peak, w150D5Charge0054_peak, w150D5Charge0055_peak, w150D5Charge0056_peak, w150D5Charge0057_peak, w150D5Charge0058_peak, w150D5Charge0059_peak, w150D5Charge0060_peak, w150D5Charge0061_peak, w150D5Charge0062_peak, w150D5Charge0063_peak, w150D5Charge0064_peak]


end Goldbach.DS7.Finite
