import Goldbach.DoubleSieve7Data150DegreeD6Page030
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0110
import Goldbach.DoubleSieve7Data150SamplesD6Part0111
import Goldbach.DoubleSieve7Data150SamplesD6Part0112

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0465 : Component → Lanes × Lanes
  | .rough => (⟨188743763951060000000, 0⟩, ⟨188743853911080000000, 0⟩)
  | .score .first => (⟨0, 1819201143133370038848⟩, ⟨0, 1819200276056811893536⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2264926246932960000000⟩, ⟨0, 2264925167412720000000⟩)
  | .residual .second => (⟨2264925167412720000000, 0⟩, ⟨2264926246932960000000, 0⟩)
  | .score .third => (⟨235202852703849467940, 0⟩, ⟨235202964807438430920, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 1006633881234298202964⟩, ⟨0, 1006633401447527868298⟩)
  | .residual .fourth => (⟨3271558568860247868298, 0⟩, ⟨3271560128167258202964, 0⟩)
  | .score .fifth => (⟨1044896141255731394890, 0⟩, ⟨1044896639279484856020, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0465_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0465 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0465_first hr
  · exact w150D6Samples0465_second hr
  · exact w150D6Samples0465_third hr
  · exact w150D6Samples0465_fourth hr
  · exact w150D6Samples0465_fifth hr

theorem w150D6Charge0465_checked :
    blockCheck w150D6Packet0465 w150D6Samples0465 MeshSide.shared 20000000 w150D6Charge0465 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0465_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0465 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0465 b :=
  blockPrices_sound w150D6Charge0465_checked w150D6Charge0465_columns hb

theorem w150D6Charge0465_peak :
    packetPeaks w150D6Packet0465 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0465_checked w150D6Charge0465_columns (by decide)

def w150D6Charge0466 : Component → Lanes × Lanes
  | .rough => (⟨538362350253040000000, 0⟩, ⟨538362433603440000000, 0⟩)
  | .score .first => (⟨0, 5188987796619040481664⟩, ⟨0, 5188986993249077335424⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6460349203241280000000⟩, ⟨0, 6460348203036480000000⟩)
  | .residual .second => (⟨6460348203036480000000, 0⟩, ⟨6460349203241280000000, 0⟩)
  | .score .third => (⟨795117207119724406632, 0⟩, ⟨795117330221455478952, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 2871266294606265546552⟩, ⟨0, 2871265850070801658232⟩)
  | .residual .fourth => (⟨9331614053107281658232, 0⟩, ⟨9331615497847545546552, 0⟩)
  | .score .fifth => (⟨2841965909848160158664, 0⟩, ⟨2841966349847345207304, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0466_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0466 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0466_first hr
  · exact w150D6Samples0466_second hr
  · exact w150D6Samples0466_third hr
  · exact w150D6Samples0466_fourth hr
  · exact w150D6Samples0466_fifth hr

theorem w150D6Charge0466_checked :
    blockCheck w150D6Packet0466 w150D6Samples0466 MeshSide.shared 20000000 w150D6Charge0466 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0466_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0466 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0466 b :=
  blockPrices_sound w150D6Charge0466_checked w150D6Charge0466_columns hb

theorem w150D6Charge0466_peak :
    packetPeaks w150D6Packet0466 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0466_checked w150D6Charge0466_columns (by decide)

def w150D6Charge0467 : Component → Lanes × Lanes
  | .rough => (⟨8598858328380000000, 0⟩, ⟨8598858418780000000, 0⟩)
  | .score .first => (⟨0, 82879801068681423968⟩, ⟨0, 82879800197364133728⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 103186301025360000000⟩, ⟨0, 103186299940560000000⟩)
  | .residual .second => (⟨103186299940560000000, 0⟩, ⟨103186301025360000000, 0⟩)
  | .score .third => (⟨8731106189812985886, 0⟩, ⟨8731106281603310766, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 45860577946864719374⟩, ⟨0, 45860577464731389054⟩)
  | .residual .fourth => (⟨149046877405291389054, 0⟩, ⟨149046878972224719374, 0⟩)
  | .score .fifth => (⟨49814939603518496682, 0⟩, ⟨49814940127224129242, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0467_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0467 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0467_first hr
  · exact w150D6Samples0467_second hr
  · exact w150D6Samples0467_third hr
  · exact w150D6Samples0467_fourth hr
  · exact w150D6Samples0467_fifth hr

theorem w150D6Charge0467_checked :
    blockCheck w150D6Packet0467 w150D6Samples0467 MeshSide.shared 20000000 w150D6Charge0467 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0467_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0467 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0467 b :=
  blockPrices_sound w150D6Charge0467_checked w150D6Charge0467_columns hb

theorem w150D6Charge0467_peak :
    packetPeaks w150D6Packet0467 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0467_checked w150D6Charge0467_columns (by decide)

def w150D6Charge0468 : Component → Lanes × Lanes
  | .rough => (⟨9981654929006060000000, 0⟩, ⟨9981658180582560000000, 0⟩)
  | .score .first => (⟨0, 93597282094607118709632⟩, ⟨0, 93597251604810992978832⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 119779898166990720000000⟩, ⟨0, 119779859148072720000000⟩)
  | .residual .second => (⟨119779859148072720000000, 0⟩, ⟨119779898166990720000000, 0⟩)
  | .score .third => (⟨17966929962101755870306, 0⟩, ⟨17966935814923523145456, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 26617738512123192362400⟩, ⟨0, 26617729841257944989900⟩)
  | .residual .fourth => (⟨146397588989330664989900, 0⟩, ⟨146397636679113912362400, 0⟩)
  | .score .fifth => (⟨47697567656318824849380, 0⟩, ⟨47697583194051916358880, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0468_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0468 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0468_first hr
  · exact w150D6Samples0468_second hr
  · exact w150D6Samples0468_third hr
  · exact w150D6Samples0468_fourth hr
  · exact w150D6Samples0468_fifth hr

theorem w150D6Charge0468_checked :
    blockCheck w150D6Packet0468 w150D6Samples0468 MeshSide.shared 20000000 w150D6Charge0468 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0468_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0468 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0468 b :=
  blockPrices_sound w150D6Charge0468_checked w150D6Charge0468_columns hb

theorem w150D6Charge0468_peak :
    packetPeaks w150D6Packet0468 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0468_checked w150D6Charge0468_columns (by decide)

def w150D6Charge0469 : Component → Lanes × Lanes
  | .rough => (⟨994254677254000000000, 0⟩, ⟨994255060168220000000, 0⟩)
  | .score .first => (⟨0, 9453075256243168688408⟩, ⟨0, 9453071615611017685600⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 11931060722018640000000⟩, ⟨0, 11931056127048000000000⟩)
  | .residual .second => (⟨11931056127048000000000, 0⟩, ⟨11931060722018640000000, 0⟩)
  | .score .third => (⟨940712869778259395200, 0⟩, ⟨940713232072089151136, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨9544846492445883606400, 0⟩, ⟨9544850168423008269152, 0⟩)
  | .residual .fourth => (⟨2386209634602116393600, 0⟩, ⟨2386210553595631730848, 0⟩)
  | .score .fifth => (⟨21025105858593968674600, 0⟩, ⟨21025113955927775035178, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0469_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0469 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0469_first hr
  · exact w150D6Samples0469_second hr
  · exact w150D6Samples0469_third hr
  · exact w150D6Samples0469_fourth hr
  · exact w150D6Samples0469_fifth hr

theorem w150D6Charge0469_checked :
    blockCheck w150D6Packet0469 w150D6Samples0469 MeshSide.shared 20000000 w150D6Charge0469 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0469_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0469 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0469 b :=
  blockPrices_sound w150D6Charge0469_checked w150D6Charge0469_columns hb

theorem w150D6Charge0469_peak :
    packetPeaks w150D6Packet0469 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0469_checked w150D6Charge0469_columns (by decide)

def w150D6Charge0470 : Component → Lanes × Lanes
  | .rough => (⟨1518461023943480000000, 0⟩, ⟨1518461783136000000000, 0⟩)
  | .score .first => (⟨0, 14437073629059727910400⟩, ⟨0, 14437066410887738599472⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 18221541397632000000000⟩, ⟨0, 18221532287321760000000⟩)
  | .residual .second => (⟨18221532287321760000000, 0⟩, ⟨18221541397632000000000, 0⟩)
  | .score .third => (⟨1787104263223614988988, 0⟩, ⟨1787105156731033161600, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨4251693296579382309568, 0⟩, ⟨4251695422319653017600, 0⟩)
  | .residual .fourth => (⟨13969838990742377690432, 0⟩, ⟨13969845975312346982400, 0⟩)
  | .score .fifth => (⟨19964708536045406873024, 0⟩, ⟨19964718517900156876800, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0470_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0470 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0470_first hr
  · exact w150D6Samples0470_second hr
  · exact w150D6Samples0470_third hr
  · exact w150D6Samples0470_fourth hr
  · exact w150D6Samples0470_fifth hr

theorem w150D6Charge0470_checked :
    blockCheck w150D6Packet0470 w150D6Samples0470 MeshSide.shared 20000000 w150D6Charge0470 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0470_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0470 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0470 b :=
  blockPrices_sound w150D6Charge0470_checked w150D6Charge0470_columns hb

theorem w150D6Charge0470_peak :
    packetPeaks w150D6Packet0470 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0470_checked w150D6Charge0470_columns (by decide)

def w150D6Charge0471 : Component → Lanes × Lanes
  | .rough => (⟨2386972952994700000000, 0⟩, ⟨2386974747645240000000, 0⟩)
  | .score .first => (⟨0, 22694631215077556825136⟩, ⟨0, 22694614152085078409080⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 28643696971742880000000⟩, ⟨0, 28643675435936400000000⟩)
  | .residual .second => (⟨28643675435936400000000, 0⟩, ⟨28643696971742880000000, 0⟩)
  | .score .third => (⟨3360111750071431456780, 0⟩, ⟨3360114276378384017976, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 9547895171421363767616⟩, ⟨0, 9547887992822075208480⟩)
  | .residual .fourth => (⟨38191563428758475208480, 0⟩, ⟨38191592143164243767616, 0⟩)
  | .score .fifth => (⟨12291425294654056398190, 0⟩, ⟨12291434535987526367148, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0471_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0471 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0471_first hr
  · exact w150D6Samples0471_second hr
  · exact w150D6Samples0471_third hr
  · exact w150D6Samples0471_fourth hr
  · exact w150D6Samples0471_fifth hr

theorem w150D6Charge0471_checked :
    blockCheck w150D6Packet0471 w150D6Samples0471 MeshSide.shared 20000000 w150D6Charge0471 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0471_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0471 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0471 b :=
  blockPrices_sound w150D6Charge0471_checked w150D6Charge0471_columns hb

theorem w150D6Charge0471_peak :
    packetPeaks w150D6Packet0471 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0471_checked w150D6Charge0471_columns (by decide)

def w150D6Charge0472 : Component → Lanes × Lanes
  | .rough => (⟨3875597424664420000000, 0⟩, ⟨3875600097213460000000, 0⟩)
  | .score .first => (⟨0, 36848029092116063673544⟩, ⟨0, 36848003682331177242088⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 46507201166561520000000⟩, ⟨0, 46507169095973040000000⟩)
  | .residual .second => (⟨46507169095973040000000, 0⟩, ⟨46507201166561520000000, 0⟩)
  | .score .third => (⟨6349998566944164200614, 0⟩, ⟨6350002945800044867182, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 15502394187893684458464⟩, ⟨0, 15502383497701800536928⟩)
  | .residual .fourth => (⟨62009552593674840536928, 0⟩, ⟨62009595354455204458464, 0⟩)
  | .score .fifth => (⟨19190159394613678616236, 0⟩, ⟨19190172627835927431868, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0472_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0472 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0472_first hr
  · exact w150D6Samples0472_second hr
  · exact w150D6Samples0472_third hr
  · exact w150D6Samples0472_fourth hr
  · exact w150D6Samples0472_fifth hr

theorem w150D6Charge0472_checked :
    blockCheck w150D6Packet0472 w150D6Samples0472 MeshSide.shared 20000000 w150D6Charge0472 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0472_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0472 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0472 b :=
  blockPrices_sound w150D6Charge0472_checked w150D6Charge0472_columns hb

theorem w150D6Charge0472_peak :
    packetPeaks w150D6Packet0472 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0472_checked w150D6Charge0472_columns (by decide)

def w150D6Charge0473 : Component → Lanes × Lanes
  | .rough => (⟨29988237159020000000, 0⟩, ⟨29988238377740000000, 0⟩)
  | .score .first => (⟨0, 289040604008446795744⟩, ⟨0, 289040592261855999712⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 359858860532880000000⟩, ⟨0, 359858845908240000000⟩)
  | .residual .second => (⟨359858845908240000000, 0⟩, ⟨359858860532880000000, 0⟩)
  | .score .third => (⟨23529082752633545808, 0⟩, ⟨23529083708853932496, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨247902806496528977164, 0⟩, ⟨247902816571282845868, 0⟩)
  | .residual .fourth => (⟨111956039411711022836, 0⟩, ⟨111956043961597154132, 0⟩)
  | .score .fifth => (⟨639337601786054711554, 0⟩, ⟨639337627768693101298, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0473_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0473 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0473_first hr
  · exact w150D6Samples0473_second hr
  · exact w150D6Samples0473_third hr
  · exact w150D6Samples0473_fourth hr
  · exact w150D6Samples0473_fifth hr

theorem w150D6Charge0473_checked :
    blockCheck w150D6Packet0473 w150D6Samples0473 MeshSide.shared 20000000 w150D6Charge0473 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0473_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0473 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0473 b :=
  blockPrices_sound w150D6Charge0473_checked w150D6Charge0473_columns hb

theorem w150D6Charge0473_peak :
    packetPeaks w150D6Packet0473 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0473_checked w150D6Charge0473_columns (by decide)

def w150D6Charge0474 : Component → Lanes × Lanes
  | .rough => (⟨78740904313500000000, 0⟩, ⟨78740907982660000000, 0⟩)
  | .score .first => (⟨0, 758941532903633806496⟩, ⟨0, 758941497538561365600⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 944890895791920000000⟩, ⟨0, 944890851762000000000⟩)
  | .residual .second => (⟨944890851762000000000, 0⟩, ⟨944890895791920000000, 0⟩)
  | .score .third => (⟨79951915799570335950, 0⟩, ⟨79951919525160916002, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨115486780395853280700, 0⟩, ⟨115486785777293573412, 0⟩)
  | .residual .fourth => (⟨829404071366146719300, 0⟩, ⟨829404110014626426588, 0⟩)
  | .score .fifth => (⟨1048907712345580401600, 0⟩, ⟨1048907761222466632256, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0474_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0474 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0474_first hr
  · exact w150D6Samples0474_second hr
  · exact w150D6Samples0474_third hr
  · exact w150D6Samples0474_fourth hr
  · exact w150D6Samples0474_fifth hr

theorem w150D6Charge0474_checked :
    blockCheck w150D6Packet0474 w150D6Samples0474 MeshSide.shared 20000000 w150D6Charge0474 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0474_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0474 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0474 b :=
  blockPrices_sound w150D6Charge0474_checked w150D6Charge0474_columns hb

theorem w150D6Charge0474_peak :
    packetPeaks w150D6Packet0474 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0474_checked w150D6Charge0474_columns (by decide)

def w150D6Charge0475 : Component → Lanes × Lanes
  | .rough => (⟨238705926203200000000, 0⟩, ⟨238705967593160000000, 0⟩)
  | .score .first => (⟨0, 2300759257161387455296⟩, ⟨0, 2300758858225681809920⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2864471611117920000000⟩, ⟨0, 2864471114438400000000⟩)
  | .residual .second => (⟨2864471114438400000000, 0⟩, ⟨2864471611117920000000, 0⟩)
  | .score .third => (⟨297463151232191476800, 0⟩, ⟨297463202810248740840, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 1273098127814369690488⟩, ⟨0, 1273097907067979821760⟩)
  | .residual .fourth => (⟨4137569021506379821760, 0⟩, ⟨4137569738932289690488, 0⟩)
  | .score .fifth => (⟨1270486153917612749600, 0⟩, ⟨1270486374211142648980, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0475_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0475 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0475_first hr
  · exact w150D6Samples0475_second hr
  · exact w150D6Samples0475_third hr
  · exact w150D6Samples0475_fourth hr
  · exact w150D6Samples0475_fifth hr

theorem w150D6Charge0475_checked :
    blockCheck w150D6Packet0475 w150D6Samples0475 MeshSide.shared 20000000 w150D6Charge0475 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0475_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0475 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0475 b :=
  blockPrices_sound w150D6Charge0475_checked w150D6Charge0475_columns hb

theorem w150D6Charge0475_peak :
    packetPeaks w150D6Packet0475 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0475_checked w150D6Charge0475_columns (by decide)

def w150D6Charge0476 : Component → Lanes × Lanes
  | .rough => (⟨234846500670740000000, 0⟩, ⟨234846604469840000000, 0⟩)
  | .score .first => (⟨0, 2263560918459359077504⟩, ⟨0, 2263559917995304416544⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2818159253638080000000⟩, ⟨0, 2818158008048880000000⟩)
  | .residual .second => (⟨2818158008048880000000, 0⟩, ⟨2818159253638080000000, 0⟩)
  | .score .third => (⟨346849094531578180542, 0⟩, ⟨346849247834368494072, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 1252514863741019812912⟩, ⟨0, 1252514310145978971532⟩)
  | .residual .fourth => (⟨4070672318194858971532, 0⟩, ⟨4070674117379099812912, 0⟩)
  | .score .fifth => (⟨1203482306227139727964, 0⟩, ⟨1203482838150672314224, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0476_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0476 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0476_first hr
  · exact w150D6Samples0476_second hr
  · exact w150D6Samples0476_third hr
  · exact w150D6Samples0476_fourth hr
  · exact w150D6Samples0476_fifth hr

theorem w150D6Charge0476_checked :
    blockCheck w150D6Packet0476 w150D6Samples0476 MeshSide.shared 20000000 w150D6Charge0476 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0476_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0476 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0476 b :=
  blockPrices_sound w150D6Charge0476_checked w150D6Charge0476_columns hb

theorem w150D6Charge0476_peak :
    packetPeaks w150D6Packet0476 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0476_checked w150D6Charge0476_columns (by decide)

def w150D6Charge0477 : Component → Lanes × Lanes
  | .rough => (⟨27656771749520000000, 0⟩, ⟨27656772391320000000, 0⟩)
  | .score .first => (⟨0, 266568849300767558592⟩, ⟨0, 266568843114800336512⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 331881268695840000000⟩, ⟨0, 331881260994240000000⟩)
  | .residual .second => (⟨331881260994240000000, 0⟩, ⟨331881268695840000000, 0⟩)
  | .score .third => (⟨28082124601996092744, 0⟩, ⟨28082125253666784204, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 147502743679988999976⟩, ⟨0, 147502740257056650736⟩)
  | .residual .fourth => (⟨479384001251296650736, 0⟩, ⟨479384012375828999976, 0⟩)
  | .score .fifth => (⟨152671807491104988448, 0⟩, ⟨152671811033990142768, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0477_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0477 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0477_first hr
  · exact w150D6Samples0477_second hr
  · exact w150D6Samples0477_third hr
  · exact w150D6Samples0477_fourth hr
  · exact w150D6Samples0477_fifth hr

theorem w150D6Charge0477_checked :
    blockCheck w150D6Packet0477 w150D6Samples0477 MeshSide.shared 20000000 w150D6Charge0477 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0477_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0477 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0477 b :=
  blockPrices_sound w150D6Charge0477_checked w150D6Charge0477_columns hb

theorem w150D6Charge0477_peak :
    packetPeaks w150D6Packet0477 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0477_checked w150D6Charge0477_columns (by decide)

def w150D6Charge0478 : Component → Lanes × Lanes
  | .rough => (⟨80027461271673640000000, 0⟩, ⟨80027510355477420000000, 0⟩)
  | .score .first => (⟨0, 752258933457031241005164⟩, ⟨0, 752258472069069557029288⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 960330124265729040000000⟩, ⟨0, 960329535260083680000000⟩)
  | .residual .second => (⟨960329535260083680000000, 0⟩, ⟨960330124265729040000000, 0⟩)
  | .score .third => (⟨0, 409987449790453758521988⟩, ⟨0, 409987198330131571954296⟩)
  | .residual .third => (⟨409987198330131571954296, 0⟩, ⟨409987449790453758521988, 0⟩)
  | .score .fourth => (⟨342339897286978445221292, 0⟩, ⟨342340107256707304370826, 0⟩)
  | .residual .fourth => (⟨617989637973105234778708, 0⟩, ⟨617990017009021735629174, 0⟩)
  | .score .fifth => (⟨443788085040349407753900, 0⟩, ⟨443788357232006370045450, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0478_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0478 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0478_first hr
  · exact w150D6Samples0478_second hr
  · exact w150D6Samples0478_third hr
  · exact w150D6Samples0478_fourth hr
  · exact w150D6Samples0478_fifth hr

theorem w150D6Charge0478_checked :
    blockCheck w150D6Packet0478 w150D6Samples0478 MeshSide.shared 20000000 w150D6Charge0478 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0478_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0478 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0478 b :=
  blockPrices_sound w150D6Charge0478_checked w150D6Charge0478_columns hb

theorem w150D6Charge0478_peak :
    packetPeaks w150D6Packet0478 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0478_checked w150D6Charge0478_columns (by decide)

def w150D6Charge0479 : Component → Lanes × Lanes
  | .rough => (⟨144772559432791860000000, 0⟩, ⟨144772680789800540000000, 0⟩)
  | .score .first => (⟨0, 1360863807469384393162268⟩, ⟨0, 1360862666712993101725812⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1737272169477606480000000⟩, ⟨0, 1737270713193502320000000⟩)
  | .residual .second => (⟨1737270713193502320000000, 0⟩, ⟨1737272169477606480000000, 0⟩)
  | .score .third => (⟨0, 714398137124429382734692⟩, ⟨0, 714397538273731481634828⟩)
  | .residual .third => (⟨714397538273731481634828, 0⟩, ⟨714398137124429382734692, 0⟩)
  | .score .fourth => (⟨665954135322241137979650, 0⟩, ⟨665954693564784458501350, 0⟩)
  | .residual .fourth => (⟨1071316577871261182020350, 0⟩, ⟨1071317475912822021498650, 0⟩)
  | .score .fifth => (⟨790801372332434931983316, 0⟩, ⟨790802035229391249560124, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0479_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0479 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0479_first hr
  · exact w150D6Samples0479_second hr
  · exact w150D6Samples0479_third hr
  · exact w150D6Samples0479_fourth hr
  · exact w150D6Samples0479_fifth hr

theorem w150D6Charge0479_checked :
    blockCheck w150D6Packet0479 w150D6Samples0479 MeshSide.shared 20000000 w150D6Charge0479 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0479_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0479 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0479 b :=
  blockPrices_sound w150D6Charge0479_checked w150D6Charge0479_columns hb

theorem w150D6Charge0479_peak :
    packetPeaks w150D6Packet0479 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0479_checked w150D6Charge0479_columns (by decide)

def w150D6Charge0480 : Component → Lanes × Lanes
  | .rough => (⟨8912103467652240000000, 0⟩, ⟨8912109348163720000000, 0⟩)
  | .score .first => (⟨0, 83773865303598230287624⟩, ⟨0, 83773810026765620139408⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 106945312177964640000000⟩, ⟨0, 106945241611826880000000⟩)
  | .residual .second => (⟨106945241611826880000000, 0⟩, ⟨106945312177964640000000, 0⟩)
  | .score .third => (⟨0, 47337052023473569819960⟩, ⟨0, 47337020788883981806320⟩)
  | .residual .third => (⟨47337020788883981806320, 0⟩, ⟨47337052023473569819960, 0⟩)
  | .score .fourth => (⟨35252343059509905915144, 0⟩, ⟨35252366320214722772132, 0⟩)
  | .residual .fourth => (⟨71692898552316974084856, 0⟩, ⟨71692945857749917227868, 0⟩)
  | .score .fifth => (⟨50161991823005243554656, 0⟩, ⟨50162024921607593214768, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0480_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0480 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0480_first hr
  · exact w150D6Samples0480_second hr
  · exact w150D6Samples0480_third hr
  · exact w150D6Samples0480_fourth hr
  · exact w150D6Samples0480_fifth hr

theorem w150D6Charge0480_checked :
    blockCheck w150D6Packet0480 w150D6Samples0480 MeshSide.shared 20000000 w150D6Charge0480 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0480_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0480 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0480 b :=
  blockPrices_sound w150D6Charge0480_checked w150D6Charge0480_columns hb

theorem w150D6Charge0480_peak :
    packetPeaks w150D6Packet0480 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0480_checked w150D6Charge0480_columns (by decide)

def w150D6ChargePage030 : Component → Lanes × Lanes
  | .rough => (⟨253814708492608860000000, 0⟩, ⟨253814893998935180000000, 0⟩)
  | .score .first => (⟨0, 2386896637419772186900288⟩, ⟨0, 2386894893053193741100556⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3045778727987222160000000⟩, ⟨0, 3045776501911306320000000⟩)
  | .residual .second => (⟨3045776501911306320000000, 0⟩, ⟨3045778727987222160000000, 0⟩)
  | .score .third => (⟨32219783947050582404190, 1171722638938356711076640⟩, ⟨32219798406347870431602, 1171721757392747035395444⟩)
  | .residual .third => (⟨1171721757392747035395444, 0⟩, ⟨1171722638938356711076640, 0⟩)
  | .score .fourth => (⟨1057706305044647137289918, 58264904360461047560746⟩, ⟨1057707102334797723350340, 58264876118235897094920⟩)
  | .residual .fourth => (⟨2046335072984895079805002, 0⟩, ⟨2046336530012885484210406, 0⟩)
  | .score .fifth => (⟨1413171978508490421332704, 0⟩, ⟨1413173004556349533922308, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage030_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page030.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage030 b := by
  have h1 := w150D6Charge0465_price hb
  have h2 := w150D6Charge0466_price hb
  have h3 := w150D6Charge0467_price hb
  have h4 := w150D6Charge0468_price hb
  have h5 := w150D6Charge0469_price hb
  have h6 := w150D6Charge0470_price hb
  have h7 := w150D6Charge0471_price hb
  have h8 := w150D6Charge0472_price hb
  have h9 := w150D6Charge0473_price hb
  have h10 := w150D6Charge0474_price hb
  have h11 := w150D6Charge0475_price hb
  have h12 := w150D6Charge0476_price hb
  have h13 := w150D6Charge0477_price hb
  have h14 := w150D6Charge0478_price hb
  have h15 := w150D6Charge0479_price hb
  have h16 := w150D6Charge0480_price hb
  simp only [w150D6Page030, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage030_peak :
    packetPeaks (w150D6Page030.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page030, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0465_peak, w150D6Charge0466_peak, w150D6Charge0467_peak, w150D6Charge0468_peak, w150D6Charge0469_peak, w150D6Charge0470_peak, w150D6Charge0471_peak, w150D6Charge0472_peak, w150D6Charge0473_peak, w150D6Charge0474_peak, w150D6Charge0475_peak, w150D6Charge0476_peak, w150D6Charge0477_peak, w150D6Charge0478_peak, w150D6Charge0479_peak, w150D6Charge0480_peak]


end Goldbach.DS7.Finite
