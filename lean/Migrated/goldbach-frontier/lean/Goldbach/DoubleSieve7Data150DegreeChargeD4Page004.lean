import Goldbach.DoubleSieve7Data150DegreeD4Page004
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD4Part0014
import Goldbach.DoubleSieve7Data150SamplesD4Part0015
import Goldbach.DoubleSieve7Data150SamplesD4Part0016
import Goldbach.DoubleSieve7Data150SamplesD4Part0017
import Goldbach.DoubleSieve7Data150SamplesD4Part0018
import Goldbach.DoubleSieve7Data150SamplesD4Part0019

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Charge0049 : Component → Lanes × Lanes
  | .rough => (⟨2615248310556916640000000, 0⟩, ⟨2615249708649759260000000, 0⟩)
  | .score .first => (⟨463356220132651820518548, 974813358430817860⟩, ⟨463356264543542230267626, 974812807018738876⟩)
  | .residual .first => (⟨463356220132651820518548, 0⟩, ⟨463356264543542230267626, 0⟩)
  | .score .second => (⟨476437082297243196000000, 0⟩, ⟨476437129156711596000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨433590453372771943993506, 971699160804926636⟩, ⟨433590495048961099970702, 971698487023660382⟩)
  | .residual .third => (⟨29766738458366900185424, 0⟩, ⟨29766741193741935223560, 0⟩)
  | .score .fourth => (⟨2519830618541308197875956, 355188119065401294889116⟩, ⟨2519832170372582509368472, 355188085736996888437300⟩)
  | .residual .fourth => (⟨355188085736996888437300, 0⟩, ⟨355188119065401294889116, 0⟩)
  | .score .fifth => (⟨2663578048421022994693734, 0⟩, ⟨2663579132757614605938730, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0049_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0049 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0049_first hr
  · exact w150D4Samples0049_second hr
  · exact w150D4Samples0049_third hr
  · exact w150D4Samples0049_fourth hr
  · exact w150D4Samples0049_fifth hr

theorem w150D4Charge0049_checked :
    blockCheck w150D4Packet0049 w150D4Samples0049 MeshSide.shared 20000000 w150D4Charge0049 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0049_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0049 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0049 b :=
  blockPrices_sound w150D4Charge0049_checked w150D4Charge0049_columns hb

theorem w150D4Charge0049_peak :
    packetPeaks w150D4Packet0049 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0049_checked w150D4Charge0049_columns (by decide)

def w150D4Charge0050 : Component → Lanes × Lanes
  | .rough => (⟨64679211584879508280000000, 0⟩, ⟨64679254319531212060000000, 0⟩)
  | .score .first => (⟨1114723746477725750327612, 25001941376139839200⟩, ⟨1114724551349955407689548, 25001924953715947624⟩)
  | .residual .first => (⟨1114723746477725750327612, 0⟩, ⟨1114724551349955407689548, 0⟩)
  | .score .second => (⟨1782256441519610352000000, 0⟩, ⟨1782257785295620404000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1111009710308475166436454, 18375629175241939740⟩, ⟨1111010515101954141116908, 18375618993616247760⟩)
  | .residual .third => (⟨3732415786916503375194, 0⟩, ⟨3732415875848938872868, 0⟩)
  | .score .fourth => (⟨31964259788519642448482288, 51706589547422526060006⟩, ⟨31964276565295468092566878, 51706588455593491810576⟩)
  | .residual .fourth => (⟨51706588455593491810576, 0⟩, ⟨51706589547422526060006, 0⟩)
  | .score .fifth => (⟨50814523536651404720905124, 0⟩, ⟨50814562575473546099990048, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0050_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0050 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0050_first hr
  · exact w150D4Samples0050_second hr
  · exact w150D4Samples0050_third hr
  · exact w150D4Samples0050_fourth hr
  · exact w150D4Samples0050_fifth hr

theorem w150D4Charge0050_checked :
    blockCheck w150D4Packet0050 w150D4Samples0050 MeshSide.shared 20000000 w150D4Charge0050 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0050_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0050 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0050 b :=
  blockPrices_sound w150D4Charge0050_checked w150D4Charge0050_columns hb

theorem w150D4Charge0050_peak :
    packetPeaks w150D4Packet0050 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0050_checked w150D4Charge0050_columns (by decide)

def w150D4Charge0051 : Component → Lanes × Lanes
  | .rough => (⟨41737387800337588200000000, 0⟩, ⟨41737393308501627600000000, 0⟩)
  | .score .first => (⟨3682586931440069219134082, 13605086399417654656⟩, ⟨3682587272961295821671308, 13605084482608158860⟩)
  | .residual .first => (⟨3682586931440069219134082, 0⟩, ⟨3682587272961295821671308, 0⟩)
  | .score .second => (⟨6179047221397863888000000, 0⟩, ⟨6179047794308507392000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨3682586272494422047801870, 10202861055904045004⟩, ⟨3682586614015585867533296, 10202859618306236842⟩)
  | .residual .third => (⟨10864344396935347526, 0⟩, ⟨10864345897366809888, 0⟩)
  | .score .fourth => (⟨18577011579493904297890656, 0⟩, ⟨18577014170247183104082388, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨27990591289140452782541604, 0⟩, ⟨27990595090882660275371838, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0051_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0051 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0051_first hr
  · exact w150D4Samples0051_second hr
  · exact w150D4Samples0051_third hr
  · exact w150D4Samples0051_fourth hr
  · exact w150D4Samples0051_fifth hr

theorem w150D4Charge0051_checked :
    blockCheck w150D4Packet0051 w150D4Samples0051 MeshSide.shared 20000000 w150D4Charge0051 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0051_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0051 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0051 b :=
  blockPrices_sound w150D4Charge0051_checked w150D4Charge0051_columns hb

theorem w150D4Charge0051_peak :
    packetPeaks w150D4Packet0051 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0051_checked w150D4Charge0051_columns (by decide)

def w150D4Charge0052 : Component → Lanes × Lanes
  | .rough => (⟨99835056770983727280000000, 0⟩, ⟨99835077015313002680000000, 0⟩)
  | .score .first => (⟨48072004926352702151257902, 0⟩, ⟨48072014603144181948883592, 0⟩)
  | .residual .first => (⟨48072004926352702151257902, 0⟩, ⟨48072014603144181948883592, 0⟩)
  | .score .second => (⟨79868045416786981824000000, 0⟩, ⟨79868061612250402144000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨48071998684147480990318164, 0⟩, ⟨48072008360937109928601280, 0⟩)
  | .residual .third => (⟨8397327829737425384, 0⟩, ⟨8397329781849811528, 0⟩)
  | .score .fourth => (⟨29950517031295118184, 0⟩, ⟨29950523104593900804, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨31036303611622774953572272, 0⟩, ⟨31036309905094857051284890, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0052_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0052 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0052_first hr
  · exact w150D4Samples0052_second hr
  · exact w150D4Samples0052_third hr
  · exact w150D4Samples0052_fourth hr
  · exact w150D4Samples0052_fifth hr

theorem w150D4Charge0052_checked :
    blockCheck w150D4Packet0052 w150D4Samples0052 MeshSide.shared 20000000 w150D4Charge0052 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0052_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0052 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0052 b :=
  blockPrices_sound w150D4Charge0052_checked w150D4Charge0052_columns hb

theorem w150D4Charge0052_peak :
    packetPeaks w150D4Packet0052 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0052_checked w150D4Charge0052_columns (by decide)

def w150D4Charge0053 : Component → Lanes × Lanes
  | .rough => (⟨31967227279979525320000000, 0⟩, ⟨31967235637539998720000000, 0⟩)
  | .score .first => (⟨813754237516634787701428, 12195278729880426392⟩, ⟨813754499707027682094980, 12195275567481995728⟩)
  | .residual .first => (⟨813754237516634787701428, 0⟩, ⟨813754499707027682094980, 0⟩)
  | .score .second => (⟨1193226160258103664000000, 0⟩, ⟨1193226521682971312000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨813754226102078506652254, 15244098412350532990⟩, ⟨813754488292502716033698, 15244094459352494660⟩)
  | .residual .third => (⟨15350890631004106208, 0⟩, ⟨15350894609280352818, 0⟩)
  | .score .fourth => (⟨29749050394123427014178712, 0⟩, ⟨29749057880917690733255428, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3466358180932896789881034, 3748301779434420⟩, ⟨3466359107718815182961708, 3748301714428074⟩)
  | .residual .fifth => (⟨4373160194788284, 0⟩, ⟨4373160272257590, 0⟩)

private theorem w150D4Charge0053_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0053 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0053_first hr
  · exact w150D4Samples0053_second hr
  · exact w150D4Samples0053_third hr
  · exact w150D4Samples0053_fourth hr
  · exact w150D4Samples0053_fifth hr

theorem w150D4Charge0053_checked :
    blockCheck w150D4Packet0053 w150D4Samples0053 MeshSide.shared 20000000 w150D4Charge0053 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0053_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0053 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0053 b :=
  blockPrices_sound w150D4Charge0053_checked w150D4Charge0053_columns hb

theorem w150D4Charge0053_peak :
    packetPeaks w150D4Packet0053 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0053_checked w150D4Charge0053_columns (by decide)

def w150D4Charge0054 : Component → Lanes × Lanes
  | .rough => (⟨6538872995716691820000000, 0⟩, ⟨6538876540287338940000000, 0⟩)
  | .score .first => (⟨3179348015790804074667506, 8843845632253216⟩, ⟨3179349722251811975377562, 8843845410505704⟩)
  | .residual .first => (⟨3179348015790804074667506, 0⟩, ⟨3179349722251811975377562, 0⟩)
  | .score .second => (⟨5213410705752342048000000, 0⟩, ⟨5213413540965364720000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨3179346859114447404772966, 8843845632253216⟩, ⟨3179348565574777382184500, 8843845410505704⟩)
  | .residual .third => (⟨1221067258361800324, 0⟩, ⟨1221067947494187140, 0⟩)
  | .score .fourth => (⟨17687690821011408000000, 0⟩, ⟨17687691264506432000000, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨351127281322680125054202, 5587886240071944⟩, ⟨351127472072937426865402, 5587886128211436⟩)
  | .residual .fifth => (⟨5587886128211436, 0⟩, ⟨5587886240071944, 0⟩)

private theorem w150D4Charge0054_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0054 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0054_first hr
  · exact w150D4Samples0054_second hr
  · exact w150D4Samples0054_third hr
  · exact w150D4Samples0054_fourth hr
  · exact w150D4Samples0054_fifth hr

theorem w150D4Charge0054_checked :
    blockCheck w150D4Packet0054 w150D4Samples0054 MeshSide.shared 20000000 w150D4Charge0054 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0054_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0054 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0054 b :=
  blockPrices_sound w150D4Charge0054_checked w150D4Charge0054_columns hb

theorem w150D4Charge0054_peak :
    packetPeaks w150D4Packet0054 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0054_checked w150D4Charge0054_columns (by decide)

def w150D4Charge0055 : Component → Lanes × Lanes
  | .rough => (⟨69491454714842426200000000, 0⟩, ⟨69491466485919958280000000, 0⟩)
  | .score .first => (⟨40619307295441516514886008, 0⟩, ⟨40619313620547733279534246, 0⟩)
  | .residual .first => (⟨40619307295441516514886008, 0⟩, ⟨40619313620547733279534246, 0⟩)
  | .score .second => (⟨55593163771873940960000000, 0⟩, ⟨55593173188735966624000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨40619303232311451956211784, 0⟩, ⟨40619309557416362469617258, 0⟩)
  | .residual .third => (⟨4755609412345624488, 0⟩, ⟨4755610817437266188, 0⟩)
  | .score .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3691511220367392335304820, 280351352621917446⟩, ⟨3691511823073787844138442, 280351179249909564⟩)
  | .residual .fifth => (⟨280351179249909564, 0⟩, ⟨280351352621917446, 0⟩)

private theorem w150D4Charge0055_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0055 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0055_first hr
  · exact w150D4Samples0055_second hr
  · exact w150D4Samples0055_third hr
  · exact w150D4Samples0055_fourth hr
  · exact w150D4Samples0055_fifth hr

theorem w150D4Charge0055_checked :
    blockCheck w150D4Packet0055 w150D4Samples0055 MeshSide.shared 20000000 w150D4Charge0055 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0055_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0055 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0055 b :=
  blockPrices_sound w150D4Charge0055_checked w150D4Charge0055_columns hb

theorem w150D4Charge0055_peak :
    packetPeaks w150D4Packet0055 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0055_checked w150D4Charge0055_columns (by decide)

def w150D4Charge0056 : Component → Lanes × Lanes
  | .rough => (⟨89075701353471677940000000, 0⟩, ⟨89075733218987966580000000, 0⟩)
  | .score .first => (⟨3647038955548898765308, 20799561967342103723303238⟩, ⟨3647039545084747688840, 20799558296489824503916768⟩)
  | .residual .first => (⟨3647038955548898765308, 0⟩, ⟨3647039545084747688840, 0⟩)
  | .score .second => (⟨0, 34889539572103401424000000⟩, ⟨0, 34889533414551690176000000⟩)
  | .residual .second => (⟨34889533414551690176000000, 0⟩, ⟨34889539572103401424000000, 0⟩)
  | .score .third => (⟨3647050808475879238896, 20799548090108694191450678⟩, ⟨3647051398013644162080, 20799544419258397995069300⟩)
  | .residual .third => (⟨20799544419258397995069300, 0⟩, ⟨20799548090108694191450678, 0⟩)
  | .score .fourth => (⟨45199264253372106296118670, 0⟩, ⟨45199271298198929661631400, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨33101897473226203501185664, 5871311064709191414⟩, ⟨33101902203595816749189440, 5871304485336811416⟩)
  | .residual .fifth => (⟨10232496162155772688, 0⟩, ⟨10232503511222116592, 0⟩)

private theorem w150D4Charge0056_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0056 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0056_first hr
  · exact w150D4Samples0056_second hr
  · exact w150D4Samples0056_third hr
  · exact w150D4Samples0056_fourth hr
  · exact w150D4Samples0056_fifth hr

theorem w150D4Charge0056_checked :
    blockCheck w150D4Packet0056 w150D4Samples0056 MeshSide.shared 20000000 w150D4Charge0056 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0056_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0056 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0056 b :=
  blockPrices_sound w150D4Charge0056_checked w150D4Charge0056_columns hb

theorem w150D4Charge0056_peak :
    packetPeaks w150D4Packet0056 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0056_checked w150D4Charge0056_columns (by decide)

def w150D4Charge0057 : Component → Lanes × Lanes
  | .rough => (⟨1077328355470862378340000000, 0⟩, ⟨1077329455774196441500000000, 0⟩)
  | .score .first => (⟨141669519080337739111348760, 62648914119712642288377156⟩, ⟨141669625915870058288812172, 62648816740549515683352932⟩)
  | .residual .first => (⟨141669519080337739111348760, 0⟩, ⟨141669625915870058288812172, 0⟩)
  | .score .second => (⟨237662853221968740976000000, 105087972496105224736000000⟩, ⟨237663032439048623392000000, 105087809151008098912000000⟩)
  | .residual .second => (⟨105087809151008098912000000, 0⟩, ⟨105087972496105224736000000, 0⟩)
  | .score .third => (⟨141669519113412088711361916, 62648785526347265017883674⟩, ⟨141669625948944420498153356, 62648688147312371111804918⟩)
  | .residual .third => (⟨62648688147312371111804918, 0⟩, ⟨62648785526347265017883674, 0⟩)
  | .score .fourth => (⟨650418879030363845430628332, 0⟩, ⟨650419620088070413698226168, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨329163571237148815243820304, 0⟩, ⟨329163901335575585212489104, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0057_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0057 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0057_first hr
  · exact w150D4Samples0057_second hr
  · exact w150D4Samples0057_third hr
  · exact w150D4Samples0057_fourth hr
  · exact w150D4Samples0057_fifth hr

theorem w150D4Charge0057_checked :
    blockCheck w150D4Packet0057 w150D4Samples0057 MeshSide.shared 20000000 w150D4Charge0057 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0057_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0057 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0057 b :=
  blockPrices_sound w150D4Charge0057_checked w150D4Charge0057_columns hb

theorem w150D4Charge0057_peak :
    packetPeaks w150D4Packet0057 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0057_checked w150D4Charge0057_columns (by decide)

def w150D4Charge0058 : Component → Lanes × Lanes
  | .rough => (⟨952489474428551381140000000, 0⟩, ⟨952489949547502971200000000, 0⟩)
  | .score .first => (⟨450816096316364411781276036, 0⟩, ⟨450816322186556340919104310, 0⟩)
  | .residual .first => (⟨450816096316364411781276036, 0⟩, ⟨450816322186556340919104310, 0⟩)
  | .score .second => (⟨761991579542841104912000000, 0⟩, ⟨761991959638002376960000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨450816059182278299084404692, 0⟩, ⟨450816285052458622774267240, 0⟩)
  | .residual .third => (⟨68228936663952979226, 0⟩, ⟨68228966650983594102, 0⟩)
  | .score .fourth => (⟨476244737214275690570, 0⟩, ⟨476244974773751485600, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨32970804153134077478713556, 0⟩, ⟨32970820599566634349276480, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0058_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0058 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0058_first hr
  · exact w150D4Samples0058_second hr
  · exact w150D4Samples0058_third hr
  · exact w150D4Samples0058_fourth hr
  · exact w150D4Samples0058_fifth hr

theorem w150D4Charge0058_checked :
    blockCheck w150D4Packet0058 w150D4Samples0058 MeshSide.shared 20000000 w150D4Charge0058 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0058_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0058 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0058 b :=
  blockPrices_sound w150D4Charge0058_checked w150D4Charge0058_columns hb

theorem w150D4Charge0058_peak :
    packetPeaks w150D4Packet0058 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0058_checked w150D4Charge0058_columns (by decide)

def w150D4Charge0059 : Component → Lanes × Lanes
  | .rough => (⟨410465613192347493380000000, 0⟩, ⟨410465798963092869720000000, 0⟩)
  | .score .first => (⟨301799026256223792867309702, 0⟩, ⟨301799158417477551126268114, 0⟩)
  | .residual .first => (⟨301799026256223792867309702, 0⟩, ⟨301799158417477551126268114, 0⟩)
  | .score .second => (⟨440935568288052618032000000, 0⟩, ⟨440935761841262175408000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨301799065770583440402876932, 0⟩, ⟨301799197931856978077785468, 0⟩)
  | .residual .third => (⟨12068799684699777294, 0⟩, ⟨12068802849214698610, 0⟩)
  | .score .fourth => (⟨177092037162630090858, 0⟩, ⟨177092118813849464952, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨9337911435648950101910988, 0⟩, ⟨9337915921804056461738772, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0059_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0059 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0059_first hr
  · exact w150D4Samples0059_second hr
  · exact w150D4Samples0059_third hr
  · exact w150D4Samples0059_fourth hr
  · exact w150D4Samples0059_fifth hr

theorem w150D4Charge0059_checked :
    blockCheck w150D4Packet0059 w150D4Samples0059 MeshSide.shared 20000000 w150D4Charge0059 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0059_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0059 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0059 b :=
  blockPrices_sound w150D4Charge0059_checked w150D4Charge0059_columns hb

theorem w150D4Charge0059_peak :
    packetPeaks w150D4Packet0059 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0059_checked w150D4Charge0059_columns (by decide)

def w150D4Charge0060 : Component → Lanes × Lanes
  | .rough => (⟨708643554954627532240000000, 0⟩, ⟨708643937393990417380000000, 0⟩)
  | .score .first => (⟨279483699628517704597747114, 107059649924142749648⟩, ⟨279483802228444982724352476, 107059558023649296168⟩)
  | .residual .first => (⟨279483699628517704597747114, 0⟩, ⟨279483802228444982724352476, 0⟩)
  | .score .second => (⟨467196134821731887760000000, 0⟩, ⟨467196306751065539392000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨279483686195269701880507426, 80294652509102429426⟩, ⟨279483788795190868453303544, 80294583583732451264⟩)
  | .residual .third => (⟨94594634446898508052, 0⟩, ⟨94594709594622267524, 0⟩)
  | .score .fourth => (⟨377181840169265870713394204, 1454553824636877101669788⟩, ⟨377182105466220791662795002, 1454553412704518505134532⟩)
  | .residual .fourth => (⟨1454553412704518505134532, 0⟩, ⟨1454553824636877101669788, 0⟩)
  | .score .fifth => (⟨87219811555356745031283576, 0⟩, ⟨87219869607740326636007112, 0⟩)
  | .residual .fifth => (⟨14300050863166056788, 0⟩, ⟨14300057085519838098, 0⟩)

private theorem w150D4Charge0060_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0060 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0060_first hr
  · exact w150D4Samples0060_second hr
  · exact w150D4Samples0060_third hr
  · exact w150D4Samples0060_fourth hr
  · exact w150D4Samples0060_fifth hr

theorem w150D4Charge0060_checked :
    blockCheck w150D4Packet0060 w150D4Samples0060 MeshSide.shared 20000000 w150D4Charge0060 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0060_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0060 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0060 b :=
  blockPrices_sound w150D4Charge0060_checked w150D4Charge0060_columns hb

theorem w150D4Charge0060_peak :
    packetPeaks w150D4Packet0060 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0060_checked w150D4Charge0060_columns (by decide)

def w150D4Charge0061 : Component → Lanes × Lanes
  | .rough => (⟨303568042272479186860000000, 0⟩, ⟨303568201735144931860000000, 0⟩)
  | .score .first => (⟨152823210076059783439180878, 0⟩, ⟨152823289389636552380981044, 0⟩)
  | .residual .first => (⟨152823210076059783439180878, 0⟩, ⟨152823289389636552380981044, 0⟩)
  | .score .second => (⟨242854433817983349488000000, 0⟩, ⟨242854561388115945488000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨152823226969657283238032620, 0⟩, ⟨152823306283247097301671256, 0⟩)
  | .residual .third => (⟨7624122566872342932, 0⟩, ⟨7624124181123230770, 0⟩)
  | .score .fourth => (⟨91070412681743756058, 0⟩, ⟨91070460520543479558, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨9378702506992628584745264, 0⟩, ⟨9378704450530108656639972, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0061_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0061 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0061_first hr
  · exact w150D4Samples0061_second hr
  · exact w150D4Samples0061_third hr
  · exact w150D4Samples0061_fourth hr
  · exact w150D4Samples0061_fifth hr

theorem w150D4Charge0061_checked :
    blockCheck w150D4Packet0061 w150D4Samples0061 MeshSide.shared 20000000 w150D4Charge0061 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0061_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0061 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0061 b :=
  blockPrices_sound w150D4Charge0061_checked w150D4Charge0061_columns hb

theorem w150D4Charge0061_peak :
    packetPeaks w150D4Packet0061 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0061_checked w150D4Charge0061_columns (by decide)

def w150D4Charge0062 : Component → Lanes × Lanes
  | .rough => (⟨1316695305001892020680000000, 0⟩, ⟨1316696307215207849360000000, 0⟩)
  | .score .first => (⟨767851356682064452752425368, 0⟩, ⟨767851948215047139963307172, 0⟩)
  | .residual .first => (⟨767851356682064452752425368, 0⟩, ⟨767851948215047139963307172, 0⟩)
  | .score .second => (⟨1053356244001513616544000000, 0⟩, ⟨1053357045772166279488000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨767851459013421408594830832, 0⟩, ⟨767852050546493965119220724, 0⟩)
  | .residual .third => (⟨18449642818212080618, 0⟩, ⟨18449649417455814610, 0⟩)
  | .score .fourth => (⟨395008591500567606204, 0⟩, ⟨395008892164562354808, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨89353150253372800710567000, 0⟩, ⟨89353209762313987542395400, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0062_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0062 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0062_first hr
  · exact w150D4Samples0062_second hr
  · exact w150D4Samples0062_third hr
  · exact w150D4Samples0062_fourth hr
  · exact w150D4Samples0062_fifth hr

theorem w150D4Charge0062_checked :
    blockCheck w150D4Packet0062 w150D4Samples0062 MeshSide.shared 20000000 w150D4Charge0062 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0062_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0062 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0062 b :=
  blockPrices_sound w150D4Charge0062_checked w150D4Charge0062_columns hb

theorem w150D4Charge0062_peak :
    packetPeaks w150D4Packet0062 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0062_checked w150D4Charge0062_columns (by decide)

def w150D4Charge0063 : Component → Lanes × Lanes
  | .rough => (⟨353145975014330436560000000, 0⟩, ⟨353146026000400233640000000, 0⟩)
  | .score .first => (⟨48630394676572349967521948, 0⟩, ⟨48630400764796595313514220, 0⟩)
  | .residual .first => (⟨48630394676572349967521948, 0⟩, ⟨48630400764796595313514220, 0⟩)
  | .score .second => (⟨72768394144378333632000000, 0⟩, ⟨72768403254516604480000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨48630403777602882019237992, 0⟩, ⟨48630409865828266786589880, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨92299718602228193412, 0⟩, ⟨92299732189898206752, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4214916462399672988360, 0⟩, ⟨4214917015848493615400, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0063_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0063 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0063_first hr
  · exact w150D4Samples0063_second hr
  · exact w150D4Samples0063_third hr
  · exact w150D4Samples0063_fourth hr
  · exact w150D4Samples0063_fifth hr

theorem w150D4Charge0063_checked :
    blockCheck w150D4Packet0063 w150D4Samples0063 MeshSide.shared 20000000 w150D4Charge0063 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0063_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0063 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0063 b :=
  blockPrices_sound w150D4Charge0063_checked w150D4Charge0063_columns hb

theorem w150D4Charge0063_peak :
    packetPeaks w150D4Packet0063 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0063_checked w150D4Charge0063_columns (by decide)

def w150D4Charge0064 : Component → Lanes × Lanes
  | .rough => (⟨318775144354934391980000000, 0⟩, ⟨318775202632625273820000000, 0⟩)
  | .score .first => (⟨354755368925302614303843878, 0⟩, ⟨354755441005881995932436282, 0⟩)
  | .residual .first => (⟨354755368925302614303843878, 0⟩, ⟨354755441005881995932436282, 0⟩)
  | .score .second => (⟨441156974681684603600000000, 0⟩, ⟨441157061592749347296000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨354755411470461588871557256, 0⟩, ⟨354755483551053234330880096, 0⟩)
  | .residual .third => (⟨4747765221587686596, 0⟩, ⟨4747765372017864528, 0⟩)
  | .score .fourth => (⟨0, 484580192741415140000000⟩, ⟨0, 484580174292014188000000⟩)
  | .residual .fourth => (⟨484580174292014188000000, 0⟩, ⟨484580192741415140000000, 0⟩)
  | .score .fifth => (⟨6973467141802554163576, 0⟩, ⟨6973469748769611849808, 0⟩)
  | .residual .fifth => (⟨4747765221587686596, 0⟩, ⟨4747765372017864528, 0⟩)

private theorem w150D4Charge0064_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0064 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0064_first hr
  · exact w150D4Samples0064_second hr
  · exact w150D4Samples0064_third hr
  · exact w150D4Samples0064_fourth hr
  · exact w150D4Samples0064_fifth hr

theorem w150D4Charge0064_checked :
    blockCheck w150D4Packet0064 w150D4Samples0064 MeshSide.shared 20000000 w150D4Charge0064 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0064_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0064 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0064 b :=
  blockPrices_sound w150D4Charge0064_checked w150D4Charge0064_columns hb

theorem w150D4Charge0064_peak :
    packetPeaks w150D4Packet0064 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0064_checked w150D4Charge0064_columns (by decide)

def w150D4ChargePage004 : Component → Lanes × Lanes
  | .rough => (⟨5847051625500792882860000000, 0⟩, ⟨5847055165496891852600000000, 0⟩)
  | .score .first => (⟨2595777400053550502037912078, 83448634932668379655421366⟩, ⟨2595778735697761849741983492, 83448533882539020071912660⟩)
  | .residual .first => (⟨2595777400053550502037912078, 0⟩, ⟨2595778735697761849741983492, 0⟩)
  | .score .second => (⟨3868227769320040340876000000, 139977512068208626160000000⟩, ⟨3868229750249322436096000000, 139977342565559789088000000⟩)
  | .residual .second => (⟨139977342565559789088000000, 0⟩, ⟨139977512068208626160000000, 0⟩)
  | .score .third => (⟨2595744067981346296698235560, 83448458714240118245461364⟩, ⟨2595745403622858720591091286, 83448357664269756548470830⟩)
  | .residual .third => (⟨83481978023956983118113484, 0⟩, ⟨83482079076792668929328486, 0⟩)
  | .score .fourth => (⟨1155629085190515308547024104, 2346028725991116062618910⟩, ⟨1155630126997289133092818210, 2346028261189123073382408⟩)
  | .residual .fourth => (⟨2346028261189123073382408, 0⟩, ⟨2346028725991116062618910, 0⟩)
  | .score .fifth => (⟨710551030166943047581331078, 6160998605350615224⟩, ⟨710551557374965352199752546, 6160991852429360490⟩)
  | .residual .fifth => (⟨29570624472482425356, 0⟩, ⟨29570638367894066198, 0⟩)

theorem w150D4ChargePage004_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D4Page004.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4ChargePage004 b := by
  have h1 := w150D4Charge0049_price hb
  have h2 := w150D4Charge0050_price hb
  have h3 := w150D4Charge0051_price hb
  have h4 := w150D4Charge0052_price hb
  have h5 := w150D4Charge0053_price hb
  have h6 := w150D4Charge0054_price hb
  have h7 := w150D4Charge0055_price hb
  have h8 := w150D4Charge0056_price hb
  have h9 := w150D4Charge0057_price hb
  have h10 := w150D4Charge0058_price hb
  have h11 := w150D4Charge0059_price hb
  have h12 := w150D4Charge0060_price hb
  have h13 := w150D4Charge0061_price hb
  have h14 := w150D4Charge0062_price hb
  have h15 := w150D4Charge0063_price hb
  have h16 := w150D4Charge0064_price hb
  simp only [w150D4Page004, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D4ChargePage004_peak :
    packetPeaks (w150D4Page004.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D4Page004, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D4Charge0049_peak, w150D4Charge0050_peak, w150D4Charge0051_peak, w150D4Charge0052_peak, w150D4Charge0053_peak, w150D4Charge0054_peak, w150D4Charge0055_peak, w150D4Charge0056_peak, w150D4Charge0057_peak, w150D4Charge0058_peak, w150D4Charge0059_peak, w150D4Charge0060_peak, w150D4Charge0061_peak, w150D4Charge0062_peak, w150D4Charge0063_peak, w150D4Charge0064_peak]


end Goldbach.DS7.Finite
