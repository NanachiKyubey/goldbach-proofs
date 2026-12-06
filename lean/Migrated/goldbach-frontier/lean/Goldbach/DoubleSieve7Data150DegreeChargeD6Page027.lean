import Goldbach.DoubleSieve7Data150DegreeD6Page027
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0095
import Goldbach.DoubleSieve7Data150SamplesD6Part0096
import Goldbach.DoubleSieve7Data150SamplesD6Part0097
import Goldbach.DoubleSieve7Data150SamplesD6Part0098
import Goldbach.DoubleSieve7Data150SamplesD6Part0099
import Goldbach.DoubleSieve7Data150SamplesD6Part0100
import Goldbach.DoubleSieve7Data150SamplesD6Part0101

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0417 : Component → Lanes × Lanes
  | .rough => (⟨4523365352927920000000, 0⟩, ⟨4523366416219720000000, 0⟩)
  | .score .first => (⟨0, 40640727918159379084428⟩, ⟨0, 40640718364886713297608⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 54280396994636640000000⟩, ⟨0, 54280384235135040000000⟩)
  | .residual .second => (⟨54280384235135040000000, 0⟩, ⟨54280396994636640000000, 0⟩)
  | .score .third => (⟨0, 19032952585408617453008⟩, ⟨0, 19032948111399538443488⟩)
  | .residual .third => (⟨19032948111399538443488, 0⟩, ⟨19032952585408617453008, 0⟩)
  | .score .fourth => (⟨17490376036311465088536, 0⟩, ⟨17490380147713478257476, 0⟩)
  | .residual .fourth => (⟨36790008198823574911464, 0⟩, ⟨36790016846923161742524, 0⟩)
  | .score .fifth => (⟨20080831833731890976272, 0⟩, ⟨20080836554063361032152, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0417_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0417 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0417_first hr
  · exact w150D6Samples0417_second hr
  · exact w150D6Samples0417_third hr
  · exact w150D6Samples0417_fourth hr
  · exact w150D6Samples0417_fifth hr

theorem w150D6Charge0417_checked :
    blockCheck w150D6Packet0417 w150D6Samples0417 MeshSide.shared 20000000 w150D6Charge0417 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0417_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0417 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0417 b :=
  blockPrices_sound w150D6Charge0417_checked w150D6Charge0417_columns hb

theorem w150D6Charge0417_peak :
    packetPeaks w150D6Packet0417 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0417_checked w150D6Charge0417_columns (by decide)

def w150D6Charge0418 : Component → Lanes × Lanes
  | .rough => (⟨91316536986460000000, 0⟩, ⟨91316549213420000000, 0⟩)
  | .score .first => (⟨0, 820444485262222679058⟩, ⟨0, 820444375407634546554⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1095798590561040000000⟩, ⟨0, 1095798443837520000000⟩)
  | .residual .second => (⟨1095798443837520000000, 0⟩, ⟨1095798590561040000000, 0⟩)
  | .score .third => (⟨0, 384232315385730165688⟩, ⟨0, 384232263938394590744⟩)
  | .residual .third => (⟨384232263938394590744, 0⟩, ⟨384232315385730165688, 0⟩)
  | .score .fourth => (⟨353091215414007343518, 0⟩, ⟨353091262691667115686, 0⟩)
  | .residual .fourth => (⟨742707228423512656482, 0⟩, ⟨742707327869372884314, 0⟩)
  | .score .fifth => (⟨405386671159985311636, 0⟩, ⟨405386725439820885572, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0418_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0418 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0418_first hr
  · exact w150D6Samples0418_second hr
  · exact w150D6Samples0418_third hr
  · exact w150D6Samples0418_fourth hr
  · exact w150D6Samples0418_fifth hr

theorem w150D6Charge0418_checked :
    blockCheck w150D6Packet0418 w150D6Samples0418 MeshSide.shared 20000000 w150D6Charge0418 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0418_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0418 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0418 b :=
  blockPrices_sound w150D6Charge0418_checked w150D6Charge0418_columns hb

theorem w150D6Charge0418_peak :
    packetPeaks w150D6Packet0418 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0418_checked w150D6Charge0418_columns (by decide)

def w150D6Charge0419 : Component → Lanes × Lanes
  | .rough => (⟨6363839335534880000000, 0⟩, ⟨6363847558026820000000, 0⟩)
  | .score .first => (⟨0, 58841141918584413365606⟩, ⟨0, 58841065892122315651504⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 76366170696321840000000⟩, ⟨0, 76366072026418560000000⟩)
  | .residual .second => (⟨76366072026418560000000, 0⟩, ⟨76366170696321840000000, 0⟩)
  | .score .third => (⟨0, 26777138460058241617448⟩, ⟨0, 26777103862308506650432⟩)
  | .residual .third => (⟨26777103862308506650432, 0⟩, ⟨26777138460058241617448, 0⟩)
  | .score .fourth => (⟨21637096378542140083696, 0⟩, ⟨21637124335069826779694, 0⟩)
  | .residual .fourth => (⟨54728975647876419916304, 0⟩, ⟨54729046361252013220306, 0⟩)
  | .score .fifth => (⟨28706883411791173410464, 0⟩, ⟨28706920502940875751796, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0419_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0419 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0419_first hr
  · exact w150D6Samples0419_second hr
  · exact w150D6Samples0419_third hr
  · exact w150D6Samples0419_fourth hr
  · exact w150D6Samples0419_fifth hr

theorem w150D6Charge0419_checked :
    blockCheck w150D6Packet0419 w150D6Samples0419 MeshSide.shared 20000000 w150D6Charge0419 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0419_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0419 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0419 b :=
  blockPrices_sound w150D6Charge0419_checked w150D6Charge0419_columns hb

theorem w150D6Charge0419_peak :
    packetPeaks w150D6Packet0419 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0419_checked w150D6Charge0419_columns (by decide)

def w150D6Charge0420 : Component → Lanes × Lanes
  | .rough => (⟨12873042410667720000000, 0⟩, ⟨12873055667275940000000, 0⟩)
  | .score .first => (⟨0, 119026310504345471021302⟩, ⟨0, 119026187931647347820076⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 154476668007311280000000⟩, ⟨0, 154476508928012640000000⟩)
  | .residual .second => (⟨154476508928012640000000, 0⟩, ⟨154476668007311280000000, 0⟩)
  | .score .third => (⟨0, 54165909988196570544616⟩, ⟨0, 54165854208413887040208⟩)
  | .residual .third => (⟨54165854208413887040208, 0⟩, ⟨54165909988196570544616, 0⟩)
  | .score .fourth => (⟨43768430445654399473724, 0⟩, ⟨43768475518211166748798, 0⟩)
  | .residual .fourth => (⟨110708078482358240526276, 0⟩, ⟨110708192489100113251202, 0⟩)
  | .score .fifth => (⟨58069493611284141387816, 0⟩, ⟨58069553411019260776532, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0420_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0420 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0420_first hr
  · exact w150D6Samples0420_second hr
  · exact w150D6Samples0420_third hr
  · exact w150D6Samples0420_fourth hr
  · exact w150D6Samples0420_fifth hr

theorem w150D6Charge0420_checked :
    blockCheck w150D6Packet0420 w150D6Samples0420 MeshSide.shared 20000000 w150D6Charge0420 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0420_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0420 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0420 b :=
  blockPrices_sound w150D6Charge0420_checked w150D6Charge0420_columns hb

theorem w150D6Charge0420_peak :
    packetPeaks w150D6Packet0420 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0420_checked w150D6Charge0420_columns (by decide)

def w150D6Charge0421 : Component → Lanes × Lanes
  | .rough => (⟨5966248904160660000000, 0⟩, ⟨5966255425330300000000, 0⟩)
  | .score .first => (⟨0, 55164942120837783586490⟩, ⟨0, 55164881825070990992478⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 71595065103963600000000⟩, ⟨0, 71594986849927920000000⟩)
  | .residual .second => (⟨71594986849927920000000, 0⟩, ⟨71595065103963600000000, 0⟩)
  | .score .third => (⟨0, 25104191474642772120920⟩, ⟨0, 25104164035540754103624⟩)
  | .residual .third => (⟨25104164035540754103624, 0⟩, ⟨25104191474642772120920, 0⟩)
  | .score .fourth => (⟨20285286248013901876422, 0⟩, ⟨20285308420034369713010, 0⟩)
  | .residual .fourth => (⟨51309700601914018123578, 0⟩, ⟨51309756683929230286990, 0⟩)
  | .score .fifth => (⟨26913377705986898466948, 0⟩, ⟨26913407122577527755340, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0421_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0421 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0421_first hr
  · exact w150D6Samples0421_second hr
  · exact w150D6Samples0421_third hr
  · exact w150D6Samples0421_fourth hr
  · exact w150D6Samples0421_fifth hr

theorem w150D6Charge0421_checked :
    blockCheck w150D6Packet0421 w150D6Samples0421 MeshSide.shared 20000000 w150D6Charge0421 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0421_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0421 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0421 b :=
  blockPrices_sound w150D6Charge0421_checked w150D6Charge0421_columns hb

theorem w150D6Charge0421_peak :
    packetPeaks w150D6Packet0421 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0421_checked w150D6Charge0421_columns (by decide)

def w150D6Charge0422 : Component → Lanes × Lanes
  | .rough => (⟨271118940541820000000, 0⟩, ⟨271119231331340000000, 0⟩)
  | .score .first => (⟨0, 2506811331063889391122⟩, ⟨0, 2506808642377955490106⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3253430775976080000000⟩, ⟨0, 3253427286501840000000⟩)
  | .residual .second => (⟨3253427286501840000000, 0⟩, ⟨3253430775976080000000, 0⟩)
  | .score .third => (⟨0, 1140787413643646525176⟩, ⟨0, 1140786190089630063448⟩)
  | .residual .third => (⟨1140786190089630063448, 0⟩, ⟨1140787413643646525176, 0⟩)
  | .score .fourth => (⟨921806214339089630194, 0⟩, ⟨921807203025405919978, 0⟩)
  | .residual .fourth => (⟨2331621072162750369806, 0⟩, ⟨2331623572950674080022, 0⟩)
  | .score .fifth => (⟨1223000677186048318796, 0⟩, ⟨1223001988919485930652, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0422_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0422 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0422_first hr
  · exact w150D6Samples0422_second hr
  · exact w150D6Samples0422_third hr
  · exact w150D6Samples0422_fourth hr
  · exact w150D6Samples0422_fifth hr

theorem w150D6Charge0422_checked :
    blockCheck w150D6Packet0422 w150D6Samples0422 MeshSide.shared 20000000 w150D6Charge0422 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0422_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0422 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0422 b :=
  blockPrices_sound w150D6Charge0422_checked w150D6Charge0422_columns hb

theorem w150D6Charge0422_peak :
    packetPeaks w150D6Packet0422 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0422_checked w150D6Charge0422_columns (by decide)

def w150D6Charge0423 : Component → Lanes × Lanes
  | .rough => (⟨527458063942020000000, 0⟩, ⟨527458738773600000000, 0⟩)
  | .score .first => (⟨0, 5014917710023918767120⟩, ⟨0, 5014911293929932545334⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6329504865283200000000⟩, ⟨0, 6329496767304240000000⟩)
  | .residual .second => (⟨6329496767304240000000, 0⟩, ⟨6329504865283200000000, 0⟩)
  | .score .third => (⟨0, 2219386236286217135040⟩, ⟨0, 2219383396799807362728⟩)
  | .residual .third => (⟨2219383396799807362728, 0⟩, ⟨2219386236286217135040, 0⟩)
  | .score .fourth => (⟨1547213890029491341002, 0⟩, ⟨1547215869540025701360, 0⟩)
  | .residual .fourth => (⟨4782282877274748658998, 0⟩, ⟨4782288995743174298640, 0⟩)
  | .score .fifth => (⟨2417086599717521548380, 0⟩, ⟨2417089692146058698400, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0423_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0423 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0423_first hr
  · exact w150D6Samples0423_second hr
  · exact w150D6Samples0423_third hr
  · exact w150D6Samples0423_fourth hr
  · exact w150D6Samples0423_fifth hr

theorem w150D6Charge0423_checked :
    blockCheck w150D6Packet0423 w150D6Samples0423 MeshSide.shared 20000000 w150D6Charge0423 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0423_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0423 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0423 b :=
  blockPrices_sound w150D6Charge0423_checked w150D6Charge0423_columns hb

theorem w150D6Charge0423_peak :
    packetPeaks w150D6Packet0423 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0423_checked w150D6Charge0423_columns (by decide)

def w150D6Charge0424 : Component → Lanes × Lanes
  | .rough => (⟨256810813019360000000, 0⟩, ⟨256811118387180000000, 0⟩)
  | .score .first => (⟨0, 2441682222813100608306⟩, ⟨0, 2441679319468486108112⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3081733420646160000000⟩, ⟨0, 3081729756232320000000⟩)
  | .residual .second => (⟨3081729756232320000000, 0⟩, ⟨3081733420646160000000, 0⟩)
  | .score .third => (⟨0, 1080583218317711092152⟩, ⟨0, 1080581933422634202304⟩)
  | .residual .third => (⟨1080581933422634202304, 0⟩, ⟨1080583218317711092152, 0⟩)
  | .score .fourth => (⟨753313455943290764336, 0⟩, ⟨753314351690962419918, 0⟩)
  | .residual .fourth => (⟨2328416300289029235664, 0⟩, ⟨2328419068955197580082, 0⟩)
  | .score .fifth => (⟨1176840430066664567840, 0⟩, ⟨1176841829420501706420, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0424_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0424 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0424_first hr
  · exact w150D6Samples0424_second hr
  · exact w150D6Samples0424_third hr
  · exact w150D6Samples0424_fourth hr
  · exact w150D6Samples0424_fifth hr

theorem w150D6Charge0424_checked :
    blockCheck w150D6Packet0424 w150D6Samples0424 MeshSide.shared 20000000 w150D6Charge0424 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0424_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0424 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0424 b :=
  blockPrices_sound w150D6Charge0424_checked w150D6Charge0424_columns hb

theorem w150D6Charge0424_peak :
    packetPeaks w150D6Packet0424 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0424_checked w150D6Charge0424_columns (by decide)

def w150D6Charge0425 : Component → Lanes × Lanes
  | .rough => (⟨270815076455820000000, 0⟩, ⟨270815183783140000000, 0⟩)
  | .score .first => (⟨0, 2574828629164853693638⟩, ⟨0, 2574827608729247509794⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3249782205397680000000⟩, ⟨0, 3249780917469840000000⟩)
  | .residual .second => (⟨3249780917469840000000, 0⟩, ⟨3249782205397680000000, 0⟩)
  | .score .third => (⟨0, 1139508073869656558696⟩, ⟨0, 1139507622268878573048⟩)
  | .residual .third => (⟨1139507622268878573048, 0⟩, ⟨1139508073869656558696, 0⟩)
  | .score .fourth => (⟨794392723452422684382, 0⟩, ⟨794393038279954265914, 0⟩)
  | .residual .fourth => (⟨2455388194017417315618, 0⟩, ⟨2455389167117725734086, 0⟩)
  | .score .fifth => (⟨1241015233345247810580, 0⟩, ⟨1241015725174730929660, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0425_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0425 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0425_first hr
  · exact w150D6Samples0425_second hr
  · exact w150D6Samples0425_third hr
  · exact w150D6Samples0425_fourth hr
  · exact w150D6Samples0425_fifth hr

theorem w150D6Charge0425_checked :
    blockCheck w150D6Packet0425 w150D6Samples0425 MeshSide.shared 20000000 w150D6Charge0425 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0425_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0425 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0425 b :=
  blockPrices_sound w150D6Charge0425_checked w150D6Charge0425_columns hb

theorem w150D6Charge0425_peak :
    packetPeaks w150D6Packet0425 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0425_checked w150D6Charge0425_columns (by decide)

def w150D6Charge0426 : Component → Lanes × Lanes
  | .rough => (⟨7558888438400000000, 0⟩, ⟨7558888460300000000, 0⟩)
  | .score .first => (⟨0, 73844558463347716530⟩, ⟨0, 73844558249401467840⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 90706661523600000000⟩, ⟨0, 90706661260800000000⟩)
  | .residual .second => (⟨90706661260800000000, 0⟩, ⟨90706661523600000000, 0⟩)
  | .score .third => (⟨0, 31805507762405852920⟩, ⟨0, 31805507670257301760⟩)
  | .residual .third => (⟨31805507670257301760, 0⟩, ⟨31805507762405852920, 0⟩)
  | .score .fourth => (⟨18645309800457662400, 0⟩, ⟨18645309854477812050, 0⟩)
  | .residual .fourth => (⟨72061351460342337600, 0⟩, ⟨72061351669122187950, 0⟩)
  | .score .fifth => (⟨35179824192935127680, 0⟩, ⟨35179824294859922060, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0426_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0426 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0426_first hr
  · exact w150D6Samples0426_second hr
  · exact w150D6Samples0426_third hr
  · exact w150D6Samples0426_fourth hr
  · exact w150D6Samples0426_fifth hr

theorem w150D6Charge0426_checked :
    blockCheck w150D6Packet0426 w150D6Samples0426 MeshSide.shared 20000000 w150D6Charge0426 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0426_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0426 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0426 b :=
  blockPrices_sound w150D6Charge0426_checked w150D6Charge0426_columns hb

theorem w150D6Charge0426_peak :
    packetPeaks w150D6Packet0426 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0426_checked w150D6Charge0426_columns (by decide)

def w150D6Charge0427 : Component → Lanes × Lanes
  | .rough => (⟨44897230940428720000000, 0⟩, ⟨44897261634940520000000, 0⟩)
  | .score .first => (⟨0, 371614851051625609668744⟩, ⟨0, 371614596681037713192220⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 538767139619286240000000⟩, ⟨0, 538766771285144640000000⟩)
  | .residual .second => (⟨538766771285144640000000, 0⟩, ⟨538767139619286240000000, 0⟩)
  | .score .third => (⟨0, 257162067576674661252032⟩, ⟨0, 257161884876409453615082⟩)
  | .residual .third => (⟨257161884876409453615082, 0⟩, ⟨257162067576674661252032, 0⟩)
  | .score .fourth => (⟨342789661342547960174392, 0⟩, ⟨342789909264658554462228, 0⟩)
  | .residual .fourth => (⟨195977109942596679825608, 0⟩, ⟨195977230354627685537772, 0⟩)
  | .score .fifth => (⟨259938601484090059978424, 0⟩, ⟨259938784820576591215678, 0⟩)
  | .residual .fifth => (⟨108322827759107568, 0⟩, ⟨108322999493517504, 0⟩)

private theorem w150D6Charge0427_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0427 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0427_first hr
  · exact w150D6Samples0427_second hr
  · exact w150D6Samples0427_third hr
  · exact w150D6Samples0427_fourth hr
  · exact w150D6Samples0427_fifth hr

theorem w150D6Charge0427_checked :
    blockCheck w150D6Packet0427 w150D6Samples0427 MeshSide.shared 20000000 w150D6Charge0427 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0427_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0427 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0427 b :=
  blockPrices_sound w150D6Charge0427_checked w150D6Charge0427_columns hb

theorem w150D6Charge0427_peak :
    packetPeaks w150D6Packet0427 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0427_checked w150D6Charge0427_columns (by decide)

def w150D6Charge0428 : Component → Lanes × Lanes
  | .rough => (⟨879405466854368180000000, 0⟩, ⟨879405968286362480000000, 0⟩)
  | .score .first => (⟨0, 7275668700542747106385216⟩, ⟨0, 7275664552704955729064826⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10552871619436349760000000⟩, ⟨0, 10552865602252418160000000⟩)
  | .residual .second => (⟨10552865602252418160000000, 0⟩, ⟨10552871619436349760000000, 0⟩)
  | .score .third => (⟨0, 4851145481292223633137014⟩, ⟨0, 4851142698763804919299896⟩)
  | .residual .third => (⟨4851142698763804919299896, 0⟩, ⟨4851145481292223633137014, 0⟩)
  | .score .fourth => (⟨6795249760651582533803286, 0⟩, ⟨6795253545264084824447548, 0⟩)
  | .residual .fourth => (⟨3757615841600835626196714, 0⟩, ⟨3757618074172264935552452, 0⟩)
  | .score .fifth => (⟨4918206936773723034071562, 0⟩, ⟨4918209760382298102193514, 0⟩)
  | .residual .fifth => (⟨1139879282708465280, 0⟩, ⟨1139879712781244448, 0⟩)

private theorem w150D6Charge0428_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0428 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0428_first hr
  · exact w150D6Samples0428_second hr
  · exact w150D6Samples0428_third hr
  · exact w150D6Samples0428_fourth hr
  · exact w150D6Samples0428_fifth hr

theorem w150D6Charge0428_checked :
    blockCheck w150D6Packet0428 w150D6Samples0428 MeshSide.shared 20000000 w150D6Charge0428 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0428_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0428 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0428 b :=
  blockPrices_sound w150D6Charge0428_checked w150D6Charge0428_columns hb

theorem w150D6Charge0428_peak :
    packetPeaks w150D6Packet0428 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0428_checked w150D6Charge0428_columns (by decide)

def w150D6Charge0429 : Component → Lanes × Lanes
  | .rough => (⟨1253194152832466300000000, 0⟩, ⟨1253194594393059180000000, 0⟩)
  | .score .first => (⟨0, 10375795553149402164624226⟩, ⟨0, 10375791897622802887349130⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 15038335132716710160000000⟩, ⟨0, 15038329833989595600000000⟩)
  | .residual .second => (⟨15038329833989595600000000, 0⟩, ⟨15038335132716710160000000, 0⟩)
  | .score .third => (⟨0, 6884407887168517063288166⟩, ⟨0, 6884405472724633866388866⟩)
  | .residual .third => (⟨6884405472724633866388866, 0⟩, ⟨6884407887168517063288166, 0⟩)
  | .score .fourth => (⟨10379931255401332151575746, 0⟩, ⟨10379934903031221013375666, 0⟩)
  | .residual .fourth => (⟨4658398578588263448424254, 0⟩, ⟨4658400229685489146624334, 0⟩)
  | .score .fifth => (⟨6949231368270334676176482, 0⟩, ⟨6949233807022938347188142, 0⟩)
  | .residual .fifth => (⟨4004216489278431792, 0⟩, ⟨4004217786564154800, 0⟩)

private theorem w150D6Charge0429_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0429 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0429_first hr
  · exact w150D6Samples0429_second hr
  · exact w150D6Samples0429_third hr
  · exact w150D6Samples0429_fourth hr
  · exact w150D6Samples0429_fifth hr

theorem w150D6Charge0429_checked :
    blockCheck w150D6Packet0429 w150D6Samples0429 MeshSide.shared 20000000 w150D6Charge0429 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0429_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0429 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0429 b :=
  blockPrices_sound w150D6Charge0429_checked w150D6Charge0429_columns hb

theorem w150D6Charge0429_peak :
    packetPeaks w150D6Packet0429 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0429_checked w150D6Charge0429_columns (by decide)

def w150D6Charge0430 : Component → Lanes × Lanes
  | .rough => (⟨903334786241480120000000, 0⟩, ⟨903335119682648440000000, 0⟩)
  | .score .first => (⟨0, 7449044756186612672547428⟩, ⟨0, 7449042006577821592415044⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10840021436191781280000000⟩, ⟨0, 10840017434897761440000000⟩)
  | .residual .second => (⟨10840017434897761440000000, 0⟩, ⟨10840021436191781280000000, 0⟩)
  | .score .third => (⟨0, 4319337808762318489262038⟩, ⟨0, 4319336167810358261652824⟩)
  | .residual .third => (⟨4319336167810358261652824, 0⟩, ⟨4319337808762318489262038, 0⟩)
  | .score .fourth => (⟨6142499598619660280517916, 0⟩, ⟨6142501779220227628405592, 0⟩)
  | .residual .fourth => (⟨4697517836278101159482084, 0⟩, ⟨4697519656971553651594408, 0⟩)
  | .score .fifth => (⟨4487373240078297655503056, 0⟩, ⟨4487374943056517196363022, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0430_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0430 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0430_first hr
  · exact w150D6Samples0430_second hr
  · exact w150D6Samples0430_third hr
  · exact w150D6Samples0430_fourth hr
  · exact w150D6Samples0430_fifth hr

theorem w150D6Charge0430_checked :
    blockCheck w150D6Packet0430 w150D6Samples0430 MeshSide.shared 20000000 w150D6Charge0430 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0430_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0430 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0430 b :=
  blockPrices_sound w150D6Charge0430_checked w150D6Charge0430_columns hb

theorem w150D6Charge0430_peak :
    packetPeaks w150D6Packet0430 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0430_checked w150D6Charge0430_columns (by decide)

def w150D6Charge0431 : Component → Lanes × Lanes
  | .rough => (⟨1232373980868145860000000, 0⟩, ⟨1232374348234770500000000, 0⟩)
  | .score .first => (⟨0, 10190793956187196199906850⟩, ⟨0, 10190790918345988738319202⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 14788492178817246000000000⟩, ⟨0, 14788487770417750320000000⟩)
  | .residual .second => (⟨14788487770417750320000000, 0⟩, ⟨14788492178817246000000000, 0⟩)
  | .score .third => (⟨0, 6209276376090486005530050⟩, ⟨0, 6209274525126201485465346⟩)
  | .residual .third => (⟨6209274525126201485465346, 0⟩, ⟨6209276376090486005530050, 0⟩)
  | .score .fourth => (⟨10187632097358227506850850, 0⟩, ⟨10187635134257800836161250, 0⟩)
  | .residual .fourth => (⟨4600855673059522813149150, 0⟩, ⟨4600857044559445163838750, 0⟩)
  | .score .fifth => (⟨6323892329878629998876748, 0⟩, ⟨6323894215010104600221900, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0431_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0431 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0431_first hr
  · exact w150D6Samples0431_second hr
  · exact w150D6Samples0431_third hr
  · exact w150D6Samples0431_fourth hr
  · exact w150D6Samples0431_fifth hr

theorem w150D6Charge0431_checked :
    blockCheck w150D6Packet0431 w150D6Samples0431 MeshSide.shared 20000000 w150D6Charge0431 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0431_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0431 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0431 b :=
  blockPrices_sound w150D6Charge0431_checked w150D6Charge0431_columns hb

theorem w150D6Charge0431_peak :
    packetPeaks w150D6Packet0431 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0431_checked w150D6Charge0431_columns (by decide)

def w150D6Charge0432 : Component → Lanes × Lanes
  | .rough => (⟨985060969310481740000000, 0⟩, ⟨985061301318993640000000, 0⟩)
  | .score .first => (⟨0, 8168436339206017712191228⟩, ⟨0, 8168433586087617975720098⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 11820735615827923680000000⟩, ⟨0, 11820731631725780880000000⟩)
  | .residual .second => (⟨11820731631725780880000000, 0⟩, ⟨11820735615827923680000000, 0⟩)
  | .score .third => (⟨0, 5463306010825267656032576⟩, ⟨0, 5463304169453470510347616⟩)
  | .residual .third => (⟨5463304169453470510347616, 0⟩, ⟨5463306010825267656032576, 0⟩)
  | .score .fourth => (⟨9128237395132785101810150, 0⟩, ⟨9128240471746932091462900, 0⟩)
  | .residual .fourth => (⟨2692494236592995778189850, 0⟩, ⟨2692495144080991588537100, 0⟩)
  | .score .fifth => (⟨5463297077014491474879088, 0⟩, ⟨5463298918383898159278368, 0⟩)
  | .residual .fifth => (⟨7092438979035468528, 0⟩, ⟨7092441369496754208, 0⟩)

private theorem w150D6Charge0432_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0432 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0432_first hr
  · exact w150D6Samples0432_second hr
  · exact w150D6Samples0432_third hr
  · exact w150D6Samples0432_fourth hr
  · exact w150D6Samples0432_fifth hr

theorem w150D6Charge0432_checked :
    blockCheck w150D6Packet0432 w150D6Samples0432 MeshSide.shared 20000000 w150D6Charge0432 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0432_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0432 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0432 b :=
  blockPrices_sound w150D6Charge0432_checked w150D6Charge0432_columns hb

theorem w150D6Charge0432_peak :
    packetPeaks w150D6Packet0432 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0432_checked w150D6Charge0432_columns (by decide)

def w150D6ChargePage027 : Component → Lanes × Lanes
  | .rough => (⟨5329418161370045980000000, 0⟩, ⟨5329420198327576520000000, 0⟩)
  | .score .first => (⟨0, 44118459807722319845237292⟩, ⟨0, 44118442927832114661489926⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 63953042379930918240000000⟩, ⟨0, 63953017936440551760000000⟩)
  | .residual .second => (⟨63953017936440551760000000, 0⟩, ⟨63953042379930918240000000, 0⟩)
  | .score .third => (⟨0, 28115712126989059077567540⟩, ⟨0, 28115701285886730785101414⟩)
  | .residual .third => (⟨28115701285886730785101414, 0⟩, ⟨28115712126989059077567540, 0⟩)
  | .score .fourth => (⟨43083909420423636200680550, 0⟩, ⟨43083925498241036283049068, 0⟩)
  | .residual .fourth => (⟨20869108516016915559319450, 0⟩, ⟨20869116881689881956950932, 0⟩)
  | .score .fifth => (⟨28542208649498029406411772, 0⟩, ⟨28542219662052329479849208, 0⟩)
  | .residual .fifth => (⟨12344857578781473168, 0⟩, ⟨12344861868335670960, 0⟩)

theorem w150D6ChargePage027_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page027.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage027 b := by
  have h1 := w150D6Charge0417_price hb
  have h2 := w150D6Charge0418_price hb
  have h3 := w150D6Charge0419_price hb
  have h4 := w150D6Charge0420_price hb
  have h5 := w150D6Charge0421_price hb
  have h6 := w150D6Charge0422_price hb
  have h7 := w150D6Charge0423_price hb
  have h8 := w150D6Charge0424_price hb
  have h9 := w150D6Charge0425_price hb
  have h10 := w150D6Charge0426_price hb
  have h11 := w150D6Charge0427_price hb
  have h12 := w150D6Charge0428_price hb
  have h13 := w150D6Charge0429_price hb
  have h14 := w150D6Charge0430_price hb
  have h15 := w150D6Charge0431_price hb
  have h16 := w150D6Charge0432_price hb
  simp only [w150D6Page027, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage027_peak :
    packetPeaks (w150D6Page027.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page027, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0417_peak, w150D6Charge0418_peak, w150D6Charge0419_peak, w150D6Charge0420_peak, w150D6Charge0421_peak, w150D6Charge0422_peak, w150D6Charge0423_peak, w150D6Charge0424_peak, w150D6Charge0425_peak, w150D6Charge0426_peak, w150D6Charge0427_peak, w150D6Charge0428_peak, w150D6Charge0429_peak, w150D6Charge0430_peak, w150D6Charge0431_peak, w150D6Charge0432_peak]


end Goldbach.DS7.Finite
