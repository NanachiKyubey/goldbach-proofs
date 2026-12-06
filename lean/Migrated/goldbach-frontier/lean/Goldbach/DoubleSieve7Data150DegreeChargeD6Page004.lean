import Goldbach.DoubleSieve7Data150DegreeD6Page004
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0010
import Goldbach.DoubleSieve7Data150SamplesD6Part0011
import Goldbach.DoubleSieve7Data150SamplesD6Part0012
import Goldbach.DoubleSieve7Data150SamplesD6Part0013
import Goldbach.DoubleSieve7Data150SamplesD6Part0014
import Goldbach.DoubleSieve7Data150SamplesD6Part0015

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0049 : Component → Lanes × Lanes
  | .rough => (⟨7292950883977360000000, 0⟩, ⟨7292951654450360000000, 0⟩)
  | .score .first => (⟨0, 71246562202440189899780⟩, ⟨0, 71246554675508006508280⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 87515419853404320000000⟩, ⟨0, 87515410607728320000000⟩)
  | .residual .second => (⟨87515410607728320000000, 0⟩, ⟨87515419853404320000000, 0⟩)
  | .score .third => (⟨0, 41177162432454293832132⟩, ⟨0, 41177158082241461767032⟩)
  | .residual .third => (⟨41177158082241461767032, 0⟩, ⟨41177162432454293832132, 0⟩)
  | .score .fourth => (⟨8751586277068312659632, 0⟩, ⟨8751587201640689592232, 0⟩)
  | .residual .fourth => (⟨78763824330660007340368, 0⟩, ⟨78763832651763630407768, 0⟩)
  | .score .fifth => (⟨41233348080917242132624, 0⟩, ⟨41233352437066337520824, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0049_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0049 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0049_first hr
  · exact w150D6Samples0049_second hr
  · exact w150D6Samples0049_third hr
  · exact w150D6Samples0049_fourth hr
  · exact w150D6Samples0049_fifth hr

theorem w150D6Charge0049_checked :
    blockCheck w150D6Packet0049 w150D6Samples0049 MeshSide.shared 20000000 w150D6Charge0049 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0049_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0049 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0049 b :=
  blockPrices_sound w150D6Charge0049_checked w150D6Charge0049_columns hb

theorem w150D6Charge0049_peak :
    packetPeaks w150D6Packet0049 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0049_checked w150D6Charge0049_columns (by decide)

def w150D6Charge0050 : Component → Lanes × Lanes
  | .rough => (⟨8777963952897940000000, 0⟩, ⟨8777967451849740000000, 0⟩)
  | .score .first => (⟨0, 85754031248455020673770⟩, ⟨0, 85753997066370883324870⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 105335609422196880000000⟩, ⟨0, 105335567434775280000000⟩)
  | .residual .second => (⟨105335567434775280000000, 0⟩, ⟨105335609422196880000000, 0⟩)
  | .score .third => (⟨0, 49291706260458785573730⟩, ⟨0, 49291686612481586847630⟩)
  | .residual .third => (⟨49291686612481586847630, 0⟩, ⟨49291706260458785573730, 0⟩)
  | .score .fourth => (⟨11704006067974962870630, 0⟩, ⟨11704010733265606406730, 0⟩)
  | .residual .fourth => (⟨93631561366800317129370, 0⟩, ⟨93631598688931273593270, 0⟩)
  | .score .fifth => (⟨49291607610806010766170, 0⟩, ⟨49291627258751718926070, 0⟩)
  | .residual .fifth => (⟨79001675576081460, 0⟩, ⟨79001707066647660, 0⟩)

private theorem w150D6Charge0050_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0050 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0050_first hr
  · exact w150D6Samples0050_second hr
  · exact w150D6Samples0050_third hr
  · exact w150D6Samples0050_fourth hr
  · exact w150D6Samples0050_fifth hr

theorem w150D6Charge0050_checked :
    blockCheck w150D6Packet0050 w150D6Samples0050 MeshSide.shared 20000000 w150D6Charge0050 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0050_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0050 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0050 b :=
  blockPrices_sound w150D6Charge0050_checked w150D6Charge0050_columns hb

theorem w150D6Charge0050_peak :
    packetPeaks w150D6Packet0050 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0050_checked w150D6Charge0050_columns (by decide)

def w150D6Charge0051 : Component → Lanes × Lanes
  | .rough => (⟨25571975215881600000000, 0⟩, ⟨25572001140241760000000, 0⟩)
  | .score .first => (⟨0, 180776808809822841275708⟩, ⟨0, 180776625669053256840840⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 306864013682901120000000⟩, ⟨0, 306863702590579200000000⟩)
  | .residual .second => (⟨306863702590579200000000, 0⟩, ⟨306864013682901120000000, 0⟩)
  | .score .third => (⟨0, 100666491397772554284594⟩, ⟨0, 100666392137737690018284⟩)
  | .residual .third => (⟨100666392137737690018284, 0⟩, ⟨100666491397772554284594, 0⟩)
  | .score .fourth => (⟨194974988674007755321920, 0⟩, ⟨194975183034304464010512, 0⟩)
  | .residual .fourth => (⟨111888713916571444678080, 0⟩, ⟨111888830648596655989488, 0⟩)
  | .score .fifth => (⟨113691428494101983062692, 0⟩, ⟨113691540447566752835206, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0051_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0051 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0051_first hr
  · exact w150D6Samples0051_second hr
  · exact w150D6Samples0051_third hr
  · exact w150D6Samples0051_fourth hr
  · exact w150D6Samples0051_fifth hr

theorem w150D6Charge0051_checked :
    blockCheck w150D6Packet0051 w150D6Samples0051 MeshSide.shared 20000000 w150D6Charge0051 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0051_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0051 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0051 b :=
  blockPrices_sound w150D6Charge0051_checked w150D6Charge0051_columns hb

theorem w150D6Charge0051_peak :
    packetPeaks w150D6Packet0051 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0051_checked w150D6Charge0051_columns (by decide)

def w150D6Charge0052 : Component → Lanes × Lanes
  | .rough => (⟨42404052404946680000000, 0⟩, ⟨42404056898968380000000, 0⟩)
  | .score .first => (⟨0, 312731259353686046341162⟩, ⟨0, 312731226157262562000116⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 508848682787620560000000⟩, ⟨0, 508848628859360160000000⟩)
  | .residual .second => (⟨508848628859360160000000, 0⟩, ⟨508848682787620560000000, 0⟩)
  | .score .third => (⟨0, 166192590324615745416772⟩, ⟨0, 166192572577801288203458⟩)
  | .residual .third => (⟨166192572577801288203458, 0⟩, ⟨166192590324615745416772, 0⟩)
  | .score .fourth => (⟨289319728580462533272230, 0⟩, ⟨289319759259972177736612, 0⟩)
  | .residual .fourth => (⟨219528900278897626727770, 0⟩, ⟨219528923527648382263388, 0⟩)
  | .score .fifth => (⟨185027921268797336274590, 0⟩, ⟨185027941011694458815744, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0052_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0052 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0052_first hr
  · exact w150D6Samples0052_second hr
  · exact w150D6Samples0052_third hr
  · exact w150D6Samples0052_fourth hr
  · exact w150D6Samples0052_fifth hr

theorem w150D6Charge0052_checked :
    blockCheck w150D6Packet0052 w150D6Samples0052 MeshSide.shared 20000000 w150D6Charge0052 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0052_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0052 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0052 b :=
  blockPrices_sound w150D6Charge0052_checked w150D6Charge0052_columns hb

theorem w150D6Charge0052_peak :
    packetPeaks w150D6Packet0052 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0052_checked w150D6Charge0052_columns (by decide)

def w150D6Charge0053 : Component → Lanes × Lanes
  | .rough => (⟨67212099096678400000000, 0⟩, ⟨67212111254990000000000, 0⟩)
  | .score .first => (⟨0, 499184250511007877410040⟩, ⟨0, 499184160246294673308600⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 806545335059880000000000⟩, ⟨0, 806545189160140800000000⟩)
  | .residual .second => (⟨806545189160140800000000, 0⟩, ⟨806545335059880000000000, 0⟩)
  | .score .third => (⟨0, 228819871036189127330406⟩, ⟨0, 228819830408919568973400⟩)
  | .residual .third => (⟨228819830408919568973400, 0⟩, ⟨228819871036189127330406, 0⟩)
  | .score .fourth => (⟨404724236482180714109604, 0⟩, ⟨404724308799020832169110, 0⟩)
  | .residual .fourth => (⟨401820952677960085890396, 0⟩, ⟨401821026260859167830890, 0⟩)
  | .score .fifth => (⟨251280716078255893032152, 0⟩, ⟨251280760634149837129498, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0053_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0053 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0053_first hr
  · exact w150D6Samples0053_second hr
  · exact w150D6Samples0053_third hr
  · exact w150D6Samples0053_fourth hr
  · exact w150D6Samples0053_fifth hr

theorem w150D6Charge0053_checked :
    blockCheck w150D6Packet0053 w150D6Samples0053 MeshSide.shared 20000000 w150D6Charge0053 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0053_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0053 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0053 b :=
  blockPrices_sound w150D6Charge0053_checked w150D6Charge0053_columns hb

theorem w150D6Charge0053_peak :
    packetPeaks w150D6Packet0053 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0053_checked w150D6Charge0053_columns (by decide)

def w150D6Charge0054 : Component → Lanes × Lanes
  | .rough => (⟨379777752634509540000000, 0⟩, ⟨379778012578207400000000, 0⟩)
  | .score .first => (⟨0, 2973955976558105763631300⟩, ⟨0, 2973953940997625125838730⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4557336150938488800000000⟩, ⟨0, 4557333031614114480000000⟩)
  | .residual .second => (⟨4557333031614114480000000, 0⟩, ⟨4557336150938488800000000, 0⟩)
  | .score .third => (⟨0, 1486042434046990226124372⟩, ⟨0, 1486041418444010245904796⟩)
  | .residual .third => (⟨1486041418444010245904796, 0⟩, ⟨1486042434046990226124372, 0⟩)
  | .score .fourth => (⟨2159206243241211729317994, 0⟩, ⟨2159207717164701798316512, 0⟩)
  | .residual .fourth => (⟨2398126788372902750682006, 0⟩, ⟨2398128433773787001683488, 0⟩)
  | .score .fifth => (⟨1627884804249092052320160, 0⟩, ⟨1627885915252467066732292, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0054_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0054 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0054_first hr
  · exact w150D6Samples0054_second hr
  · exact w150D6Samples0054_third hr
  · exact w150D6Samples0054_fourth hr
  · exact w150D6Samples0054_fifth hr

theorem w150D6Charge0054_checked :
    blockCheck w150D6Packet0054 w150D6Samples0054 MeshSide.shared 20000000 w150D6Charge0054 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0054_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0054 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0054 b :=
  blockPrices_sound w150D6Charge0054_checked w150D6Charge0054_columns hb

theorem w150D6Charge0054_peak :
    packetPeaks w150D6Packet0054 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0054_checked w150D6Charge0054_columns (by decide)

def w150D6Charge0055 : Component → Lanes × Lanes
  | .rough => (⟨41343625590378700000000, 0⟩, ⟨41343634257175980000000, 0⟩)
  | .score .first => (⟨0, 322837026752895794202610⟩, ⟨0, 322836959081883252587510⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 496123611086111760000000⟩, ⟨0, 496123507084544400000000⟩)
  | .residual .second => (⟨496123507084544400000000, 0⟩, ⟨496123611086111760000000, 0⟩)
  | .score .third => (⟨0, 143396920759108281312064⟩, ⟨0, 143396890773880054570090⟩)
  | .residual .third => (⟨143396890773880054570090, 0⟩, ⟨143396920759108281312064, 0⟩)
  | .score .fourth => (⟨215816635253339275220296, 0⟩, ⟨215816680448636380193660, 0⟩)
  | .residual .fourth => (⟨280306871831205124779704, 0⟩, ⟨280306930637475379806340, 0⟩)
  | .score .fifth => (⟨157091031162812344002778, 0⟩, ⟨157091064032683102028092, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0055_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0055 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0055_first hr
  · exact w150D6Samples0055_second hr
  · exact w150D6Samples0055_third hr
  · exact w150D6Samples0055_fourth hr
  · exact w150D6Samples0055_fifth hr

theorem w150D6Charge0055_checked :
    blockCheck w150D6Packet0055 w150D6Samples0055 MeshSide.shared 20000000 w150D6Charge0055 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0055_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0055 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0055 b :=
  blockPrices_sound w150D6Charge0055_checked w150D6Charge0055_columns hb

theorem w150D6Charge0055_peak :
    packetPeaks w150D6Packet0055 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0055_checked w150D6Charge0055_columns (by decide)

def w150D6Charge0056 : Component → Lanes × Lanes
  | .rough => (⟨226596566864022180000000, 0⟩, ⟨226596869332623440000000, 0⟩)
  | .score .first => (⟨0, 1769199810196150700929400⟩, ⟨0, 1769197448612808814730550⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2719162431991481280000000⟩, ⟨0, 2719158802368266160000000⟩)
  | .residual .second => (⟨2719158802368266160000000, 0⟩, ⟨2719162431991481280000000, 0⟩)
  | .score .third => (⟨0, 766072781661443744480216⟩, ⟨0, 766071759083491035165102⟩)
  | .residual .third => (⟨766071759083491035165102, 0⟩, ⟨766072781661443744480216, 0⟩)
  | .score .fourth => (⟨1138019826745274562637002, 0⟩, ⟨1138021345811825153185416, 0⟩)
  | .residual .fourth => (⟨1581138975622991597362998, 0⟩, ⟨1581141086179656126814584, 0⟩)
  | .score .fifth => (⟨823576076242841399872422, 0⟩, ⟨823577175579460925342776, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0056_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0056 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0056_first hr
  · exact w150D6Samples0056_second hr
  · exact w150D6Samples0056_third hr
  · exact w150D6Samples0056_fourth hr
  · exact w150D6Samples0056_fifth hr

theorem w150D6Charge0056_checked :
    blockCheck w150D6Packet0056 w150D6Samples0056 MeshSide.shared 20000000 w150D6Charge0056 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0056_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0056 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0056 b :=
  blockPrices_sound w150D6Charge0056_checked w150D6Charge0056_columns hb

theorem w150D6Charge0056_peak :
    packetPeaks w150D6Packet0056 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0056_checked w150D6Charge0056_columns (by decide)

def w150D6Charge0057 : Component → Lanes × Lanes
  | .rough => (⟨60804187123872880000000, 0⟩, ⟨60804227104564180000000, 0⟩)
  | .score .first => (⟨0, 474741011953737986775550⟩, ⟨0, 474740699796594475493800⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 729650725254770160000000⟩, ⟨0, 729650245486474560000000⟩)
  | .residual .second => (⟨729650245486474560000000, 0⟩, ⟨729650725254770160000000, 0⟩)
  | .score .third => (⟨0, 201121959581085624493460⟩, ⟨0, 201121827337072953557360⟩)
  | .residual .third => (⟨201121827337072953557360, 0⟩, ⟨201121959581085624493460, 0⟩)
  | .score .fourth => (⟨293887309793299745819200, 0⟩, ⟨293887503033574233761200, 0⟩)
  | .residual .fourth => (⟨435762935693174814180800, 0⟩, ⟨435763222221195926238800, 0⟩)
  | .score .fifth => (⟨211677616634338657144000, 0⟩, ⟨211677755819119279834000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0057_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0057 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0057_first hr
  · exact w150D6Samples0057_second hr
  · exact w150D6Samples0057_third hr
  · exact w150D6Samples0057_fourth hr
  · exact w150D6Samples0057_fifth hr

theorem w150D6Charge0057_checked :
    blockCheck w150D6Packet0057 w150D6Samples0057 MeshSide.shared 20000000 w150D6Charge0057 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0057_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0057 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0057 b :=
  blockPrices_sound w150D6Charge0057_checked w150D6Charge0057_columns hb

theorem w150D6Charge0057_peak :
    packetPeaks w150D6Packet0057 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0057_checked w150D6Charge0057_columns (by decide)

def w150D6Charge0058 : Component → Lanes × Lanes
  | .rough => (⟨425552814614294720000000, 0⟩, ⟨425552912689588420000000, 0⟩)
  | .score .first => (⟨0, 3489536054374479760900942⟩, ⟨0, 3489535250156571236903072⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5106634952275061040000000⟩, ⟨0, 5106633775371536640000000⟩)
  | .residual .second => (⟨5106633775371536640000000, 0⟩, ⟨5106634952275061040000000, 0⟩)
  | .score .third => (⟨0, 1612925663855624337704612⟩, ⟨0, 1612925289215306605763622⟩)
  | .residual .third => (⟨1612925289215306605763622, 0⟩, ⟨1612925663855624337704612, 0⟩)
  | .score .fourth => (⟨2035840575911865632073270, 0⟩, ⟨2035841052641658948692690, 0⟩)
  | .residual .fourth => (⟨3070793199459671007926730, 0⟩, ⟨3070793899633402091307310, 0⟩)
  | .score .fifth => (⟨1789546452180264523292218, 0⟩, ⟨1789546870725302126773668, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0058_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0058 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0058_first hr
  · exact w150D6Samples0058_second hr
  · exact w150D6Samples0058_third hr
  · exact w150D6Samples0058_fourth hr
  · exact w150D6Samples0058_fifth hr

theorem w150D6Charge0058_checked :
    blockCheck w150D6Packet0058 w150D6Samples0058 MeshSide.shared 20000000 w150D6Charge0058 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0058_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0058 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0058 b :=
  blockPrices_sound w150D6Charge0058_checked w150D6Charge0058_columns hb

theorem w150D6Charge0058_peak :
    packetPeaks w150D6Packet0058 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0058_checked w150D6Charge0058_columns (by decide)

def w150D6Charge0059 : Component → Lanes × Lanes
  | .rough => (⟨517495636091440820000000, 0⟩, ⟨517495689036297560000000, 0⟩)
  | .score .first => (⟨0, 4243467289325654077117556⟩, ⟨0, 4243466855177558790348182⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6209948268435570720000000⟩, ⟨0, 6209947633097289840000000⟩)
  | .residual .second => (⟨6209947633097289840000000, 0⟩, ⟨6209948268435570720000000, 0⟩)
  | .score .third => (⟨0, 1906774965736922715527200⟩, ⟨0, 1906774770655244674188400⟩)
  | .residual .third => (⟨1906774770655244674188400, 0⟩, ⟨1906774965736922715527200, 0⟩)
  | .score .fourth => (⟨2334483827143984719892678, 0⟩, ⟨2334484065984475672642324, 0⟩)
  | .residual .fourth => (⟨3875463805953305120107322, 0⟩, ⟨3875464202451095047357676, 0⟩)
  | .score .fifth => (⟨2061621263874306652383096, 0⟩, ⟨2061621474798292973063568, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0059_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0059 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0059_first hr
  · exact w150D6Samples0059_second hr
  · exact w150D6Samples0059_third hr
  · exact w150D6Samples0059_fourth hr
  · exact w150D6Samples0059_fifth hr

theorem w150D6Charge0059_checked :
    blockCheck w150D6Packet0059 w150D6Samples0059 MeshSide.shared 20000000 w150D6Charge0059 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0059_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0059 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0059 b :=
  blockPrices_sound w150D6Charge0059_checked w150D6Charge0059_columns hb

theorem w150D6Charge0059_peak :
    packetPeaks w150D6Packet0059 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0059_checked w150D6Charge0059_columns (by decide)

def w150D6Charge0060 : Component → Lanes × Lanes
  | .rough => (⟨833728950069628140000000, 0⟩, ⟨833729424544053200000000, 0⟩)
  | .score .first => (⟨0, 6836585533281301414671320⟩, ⟨0, 6836581642588596103103514⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10004753094528638400000000⟩, ⟨0, 10004747400835537680000000⟩)
  | .residual .second => (⟨10004747400835537680000000, 0⟩, ⟨10004753094528638400000000, 0⟩)
  | .score .third => (⟨0, 3011049750479045980492920⟩, ⟨0, 3011048036894210028582834⟩)
  | .residual .third => (⟨3011048036894210028582834, 0⟩, ⟨3011049750479045980492920, 0⟩)
  | .score .fourth => (⟨3603567446130498765924060, 0⟩, ⟨3603569496917618518582800, 0⟩)
  | .residual .fourth => (⟨6401179954705038914075940, 0⟩, ⟨6401183597611019881417200, 0⟩)
  | .score .fifth => (⟨3193677864119072197980486, 0⟩, ⟨3193679681638385013248680, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0060_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0060 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0060_first hr
  · exact w150D6Samples0060_second hr
  · exact w150D6Samples0060_third hr
  · exact w150D6Samples0060_fourth hr
  · exact w150D6Samples0060_fifth hr

theorem w150D6Charge0060_checked :
    blockCheck w150D6Packet0060 w150D6Samples0060 MeshSide.shared 20000000 w150D6Charge0060 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0060_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0060 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0060 b :=
  blockPrices_sound w150D6Charge0060_checked w150D6Charge0060_columns hb

theorem w150D6Charge0060_peak :
    packetPeaks w150D6Packet0060 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0060_checked w150D6Charge0060_columns (by decide)

def w150D6Charge0061 : Component → Lanes × Lanes
  | .rough => (⟨417726970092016660000000, 0⟩, ⟨417727182534618680000000, 0⟩)
  | .score .first => (⟨0, 3425365027192504102555268⟩, ⟨0, 3425363285162084081284966⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5012726190415424160000000⟩, ⟨0, 5012723641104199920000000⟩)
  | .residual .second => (⟨5012723641104199920000000, 0⟩, ⟨5012726190415424160000000, 0⟩)
  | .score .third => (⟨0, 1478113516219978529068616⟩, ⟨0, 1478112764499011841246892⟩)
  | .residual .third => (⟨1478112764499011841246892, 0⟩, ⟨1478113516219978529068616, 0⟩)
  | .score .fourth => (⟨1726607636332833150646066, 0⟩, ⟨1726608514430359028253068, 0⟩)
  | .residual .fourth => (⟨3286116004771366769353934, 0⟩, ⟨3286117675985065131746932, 0⟩)
  | .score .fifth => (⟨1536127020286967188601020, 0⟩, ⟨1536127801512132399041960, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0061_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0061 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0061_first hr
  · exact w150D6Samples0061_second hr
  · exact w150D6Samples0061_third hr
  · exact w150D6Samples0061_fourth hr
  · exact w150D6Samples0061_fifth hr

theorem w150D6Charge0061_checked :
    blockCheck w150D6Packet0061 w150D6Samples0061 MeshSide.shared 20000000 w150D6Charge0061 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0061_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0061 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0061 b :=
  blockPrices_sound w150D6Charge0061_checked w150D6Charge0061_columns hb

theorem w150D6Charge0061_peak :
    packetPeaks w150D6Packet0061 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0061_checked w150D6Charge0061_columns (by decide)

def w150D6Charge0062 : Component → Lanes × Lanes
  | .rough => (⟨83096448723761140000000, 0⟩, ⟨83096468828499580000000, 0⟩)
  | .score .first => (⟨0, 631076329438047988173246⟩, ⟨0, 631076178660893377743958⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 997157625941994960000000⟩, ⟨0, 997157384685133680000000⟩)
  | .residual .second => (⟨997157384685133680000000, 0⟩, ⟨997157625941994960000000, 0⟩)
  | .score .third => (⟨0, 300476839630871007048800⟩, ⟨0, 300476772676399063633334⟩)
  | .residual .third => (⟨300476772676399063633334, 0⟩, ⟨300476839630871007048800, 0⟩)
  | .score .fourth => (⟨483202796247010621109066, 0⟩, ⟨483202910153788626270102, 0⟩)
  | .residual .fourth => (⟨513954588438123058890934, 0⟩, ⟨513954715788206333729898, 0⟩)
  | .score .fifth => (⟨325639076731232536604598, 0⟩, ⟨325639148766783966202052, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0062_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0062 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0062_first hr
  · exact w150D6Samples0062_second hr
  · exact w150D6Samples0062_third hr
  · exact w150D6Samples0062_fourth hr
  · exact w150D6Samples0062_fifth hr

theorem w150D6Charge0062_checked :
    blockCheck w150D6Packet0062 w150D6Samples0062 MeshSide.shared 20000000 w150D6Charge0062 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0062_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0062 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0062 b :=
  blockPrices_sound w150D6Charge0062_checked w150D6Charge0062_columns hb

theorem w150D6Charge0062_peak :
    packetPeaks w150D6Packet0062 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0062_checked w150D6Charge0062_columns (by decide)

def w150D6Charge0063 : Component → Lanes × Lanes
  | .rough => (⟨131689008912002260000000, 0⟩, ⟨131689065531846340000000, 0⟩)
  | .score .first => (⟨0, 1031227376295611257190330⟩, ⟨0, 1031226932918380041550370⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1580268786382156080000000⟩, ⟨0, 1580268106944027120000000⟩)
  | .residual .second => (⟨1580268106944027120000000, 0⟩, ⟨1580268786382156080000000, 0⟩)
  | .score .third => (⟨0, 512068480230169516683708⟩, ⟨0, 512068260065819562333612⟩)
  | .residual .third => (⟨512068260065819562333612, 0⟩, ⟨512068480230169516683708, 0⟩)
  | .score .fourth => (⟨740385751717416663037314, 0⟩, ⟨740386070047140363107226, 0⟩)
  | .residual .fourth => (⟨839882355226610456962686, 0⟩, ⟨839882716335015716892774, 0⟩)
  | .score .fifth => (⟨557719387530641788982048, 0⟩, ⟨557719627322747624323232, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0063_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0063 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0063_first hr
  · exact w150D6Samples0063_second hr
  · exact w150D6Samples0063_third hr
  · exact w150D6Samples0063_fourth hr
  · exact w150D6Samples0063_fifth hr

theorem w150D6Charge0063_checked :
    blockCheck w150D6Packet0063 w150D6Samples0063 MeshSide.shared 20000000 w150D6Charge0063 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0063_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0063 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0063 b :=
  blockPrices_sound w150D6Charge0063_checked w150D6Charge0063_columns hb

theorem w150D6Charge0063_peak :
    packetPeaks w150D6Packet0063 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0063_checked w150D6Charge0063_columns (by decide)

def w150D6Charge0064 : Component → Lanes × Lanes
  | .rough => (⟨2549830405166500000000, 0⟩, ⟨2549830530462960000000, 0⟩)
  | .score .first => (⟨0, 19967147897270820362520⟩, ⟨0, 19967146916102496454250⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 30597966365555520000000⟩, ⟨0, 30597964861998000000000⟩)
  | .residual .second => (⟨30597964861998000000000, 0⟩, ⟨30597966365555520000000, 0⟩)
  | .score .third => (⟨0, 9728596122741701630328⟩, ⟨0, 9728595644686928818450⟩)
  | .residual .third => (⟨9728595644686928818450, 0⟩, ⟨9728596122741701630328, 0⟩)
  | .score .fourth => (⟨13854095533607351110000, 0⟩, ⟨13854096214385619086400, 0⟩)
  | .residual .fourth => (⟨16743869328390648890000, 0⟩, ⟨16743870151169900913600, 0⟩)
  | .score .fifth => (⟨10408093829766777003850, 0⟩, ⟨10408094341211502729624, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0064_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0064 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0064_first hr
  · exact w150D6Samples0064_second hr
  · exact w150D6Samples0064_third hr
  · exact w150D6Samples0064_fourth hr
  · exact w150D6Samples0064_fifth hr

theorem w150D6Charge0064_checked :
    blockCheck w150D6Packet0064 w150D6Samples0064 MeshSide.shared 20000000 w150D6Charge0064 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0064_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0064 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0064 b :=
  blockPrices_sound w150D6Charge0064_checked w150D6Charge0064_columns hb

theorem w150D6Charge0064_peak :
    packetPeaks w150D6Packet0064 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0064_checked w150D6Charge0064_columns (by decide)

def w150D6ChargePage004 : Component → Lanes × Lanes
  | .rough => (⟨3271620832675475520000000, 0⟩, ⟨3271622405368437980000000, 0⟩)
  | .score .first => (⟨0, 26367651495391171642110502⟩, ⟨0, 26367638903883587178021608⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 39259468864421255760000000⟩, ⟨0, 39259449992105706240000000⟩)
  | .residual .second => (⟨39259449992105706240000000, 0⟩, ⟨39259468864421255760000000, 0⟩)
  | .score .third => (⟨0, 12013919729775472171003930⟩, ⟨0, 12013914025108314589574296⟩)
  | .residual .third => (⟨12013914025108314589574296, 0⟩, ⟨12013919729775472171003930, 0⟩)
  | .score .fourth => (⟨15654346690132036495020962, 0⟩, ⟨15654354301876368112006594, 0⟩)
  | .residual .fourth => (⟨23605103301973669744979038, 0⟩, ⟨23605114562544887647993406, 0⟩)
  | .score .fifth => (⟨12935493708374214583454904, 0⟩, ⟨12935499831577815084547286, 0⟩)
  | .residual .fifth => (⟨79001675576081460, 0⟩, ⟨79001707066647660, 0⟩)

theorem w150D6ChargePage004_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page004.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage004 b := by
  have h1 := w150D6Charge0049_price hb
  have h2 := w150D6Charge0050_price hb
  have h3 := w150D6Charge0051_price hb
  have h4 := w150D6Charge0052_price hb
  have h5 := w150D6Charge0053_price hb
  have h6 := w150D6Charge0054_price hb
  have h7 := w150D6Charge0055_price hb
  have h8 := w150D6Charge0056_price hb
  have h9 := w150D6Charge0057_price hb
  have h10 := w150D6Charge0058_price hb
  have h11 := w150D6Charge0059_price hb
  have h12 := w150D6Charge0060_price hb
  have h13 := w150D6Charge0061_price hb
  have h14 := w150D6Charge0062_price hb
  have h15 := w150D6Charge0063_price hb
  have h16 := w150D6Charge0064_price hb
  simp only [w150D6Page004, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage004_peak :
    packetPeaks (w150D6Page004.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page004, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0049_peak, w150D6Charge0050_peak, w150D6Charge0051_peak, w150D6Charge0052_peak, w150D6Charge0053_peak, w150D6Charge0054_peak, w150D6Charge0055_peak, w150D6Charge0056_peak, w150D6Charge0057_peak, w150D6Charge0058_peak, w150D6Charge0059_peak, w150D6Charge0060_peak, w150D6Charge0061_peak, w150D6Charge0062_peak, w150D6Charge0063_peak, w150D6Charge0064_peak]


end Goldbach.DS7.Finite
