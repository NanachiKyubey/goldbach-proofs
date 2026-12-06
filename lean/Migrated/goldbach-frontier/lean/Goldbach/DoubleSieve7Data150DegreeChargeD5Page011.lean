import Goldbach.DoubleSieve7Data150DegreeD5Page011
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0031
import Goldbach.DoubleSieve7Data150SamplesD5Part0032
import Goldbach.DoubleSieve7Data150SamplesD5Part0033
import Goldbach.DoubleSieve7Data150SamplesD5Part0034

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0161 : Component → Lanes × Lanes
  | .rough => (⟨87272124173380480000000, 0⟩, ⟨87272159807795700000000, 0⟩)
  | .score .first => (⟨26504506982145762882176, 0⟩, ⟨26504518000922968601538, 0⟩)
  | .residual .first => (⟨26504506982145762882176, 0⟩, ⟨26504518000922968601538, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨11505709897378179803728, 0⟩, ⟨11505714188969615426856, 0⟩)
  | .residual .third => (⟨17208067493902185941200, 0⟩, ⟨17208074697152725611450, 0⟩)
  | .score .fourth => (⟨33141546088839121394624, 0⟩, ⟨33141559961799566134410, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨76446821262161090013680, 0⟩, ⟨76446852875977373579982, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0161_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0161 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0161_first hr
  · exact w150D5Samples0161_second hr
  · exact w150D5Samples0161_third hr
  · exact w150D5Samples0161_fourth hr
  · exact w150D5Samples0161_fifth hr

theorem w150D5Charge0161_checked :
    blockCheck w150D5Packet0161 w150D5Samples0161 MeshSide.shared 20000000 w150D5Charge0161 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0161_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0161 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0161 b :=
  blockPrices_sound w150D5Charge0161_checked w150D5Charge0161_columns hb

theorem w150D5Charge0161_peak :
    packetPeaks w150D5Packet0161 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0161_checked w150D5Charge0161_columns (by decide)

def w150D5Charge0162 : Component → Lanes × Lanes
  | .rough => (⟨650181383508271620000000, 0⟩, ⟨650181476318346000000000, 0⟩)
  | .score .first => (⟨75020008609611605984784, 0⟩, ⟨75020019318334980187200, 0⟩)
  | .residual .first => (⟨75020008609611605984784, 0⟩, ⟨75020019318334980187200, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨379949774298719110864786, 0⟩, ⟨379949822815680449913152, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨238400707528210938362160, 0⟩, ⟨238400741558695291128000, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨322334710873007279998758, 0⟩, ⟨322334769097736920490676, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0162_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0162 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0162_first hr
  · exact w150D5Samples0162_second hr
  · exact w150D5Samples0162_third hr
  · exact w150D5Samples0162_fourth hr
  · exact w150D5Samples0162_fifth hr

theorem w150D5Charge0162_checked :
    blockCheck w150D5Packet0162 w150D5Samples0162 MeshSide.shared 20000000 w150D5Charge0162 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0162_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0162 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0162 b :=
  blockPrices_sound w150D5Charge0162_checked w150D5Charge0162_columns hb

theorem w150D5Charge0162_peak :
    packetPeaks w150D5Packet0162 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0162_checked w150D5Charge0162_columns (by decide)

def w150D5Charge0163 : Component → Lanes × Lanes
  | .rough => (⟨1650344393357028340000000, 0⟩, ⟨1650344920189795800000000, 0⟩)
  | .score .first => (⟨0, 101561731285003976593260⟩, ⟨0, 101561698863873516935098⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨241201628881234413056182, 0⟩, ⟨241201705879055092700340, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨591085942481898815530640, 1276538596214200642960⟩, ⟨591086133874759135037360, 1276538434416092159520⟩)
  | .residual .fourth => (⟨1276538434416092159520, 0⟩, ⟨1276538596214200642960, 0⟩)
  | .score .fifth => (⟨1739101565176162681153540, 0⟩, ⟨1739102120342523207919800, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0163_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0163 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0163_first hr
  · exact w150D5Samples0163_second hr
  · exact w150D5Samples0163_third hr
  · exact w150D5Samples0163_fourth hr
  · exact w150D5Samples0163_fifth hr

theorem w150D5Charge0163_checked :
    blockCheck w150D5Packet0163 w150D5Samples0163 MeshSide.shared 20000000 w150D5Charge0163 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0163_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0163 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0163 b :=
  blockPrices_sound w150D5Charge0163_checked w150D5Charge0163_columns hb

theorem w150D5Charge0163_peak :
    packetPeaks w150D5Packet0163 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0163_checked w150D5Charge0163_columns (by decide)

def w150D5Charge0164 : Component → Lanes × Lanes
  | .rough => (⟨121880709416849740000000, 0⟩, ⟨121880717010173840000000, 0⟩)
  | .score .first => (⟨38439189094510913345238, 0⟩, ⟨38439191489321563302408, 0⟩)
  | .residual .first => (⟨38439189094510913345238, 0⟩, ⟨38439191489321563302408, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨14339919717833806782994, 0⟩, ⟨14339920602806428836932, 0⟩)
  | .residual .third => (⟨24099269376677106562244, 0⟩, ⟨24099270886515134465476, 0⟩)
  | .score .fourth => (⟨28944630592251279118022, 0⟩, ⟨28944632194797095457758, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨99346476828124370720946, 0⟩, ⟨99346483036207355134868, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0164_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0164 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0164_first hr
  · exact w150D5Samples0164_second hr
  · exact w150D5Samples0164_third hr
  · exact w150D5Samples0164_fourth hr
  · exact w150D5Samples0164_fifth hr

theorem w150D5Charge0164_checked :
    blockCheck w150D5Packet0164 w150D5Samples0164 MeshSide.shared 20000000 w150D5Charge0164 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0164_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0164 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0164 b :=
  blockPrices_sound w150D5Charge0164_checked w150D5Charge0164_columns hb

theorem w150D5Charge0164_peak :
    packetPeaks w150D5Packet0164 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0164_checked w150D5Charge0164_columns (by decide)

def w150D5Charge0165 : Component → Lanes × Lanes
  | .rough => (⟨1561081124938458980000000, 0⟩, ⟨1561082646590453380000000, 0⟩)
  | .score .first => (⟨492339541183253465410626, 0⟩, ⟨492340021087489571661906, 0⟩)
  | .residual .first => (⟨492339541183253465410626, 0⟩, ⟨492340021087489571661906, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨192131152208588295884786, 0⟩, ⟨192131339486972663060866, 0⟩)
  | .residual .third => (⟨300208388974665169525840, 0⟩, ⟨300208681600516908601040, 0⟩)
  | .score .fourth => (⟨572398493918934877278640, 0⟩, ⟨572399051860028359937840, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1253700036519039072998754, 0⟩, ⟨1253701258553647315253874, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0165_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0165 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0165_first hr
  · exact w150D5Samples0165_second hr
  · exact w150D5Samples0165_third hr
  · exact w150D5Samples0165_fourth hr
  · exact w150D5Samples0165_fifth hr

theorem w150D5Charge0165_checked :
    blockCheck w150D5Packet0165 w150D5Samples0165 MeshSide.shared 20000000 w150D5Charge0165 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0165_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0165 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0165 b :=
  blockPrices_sound w150D5Charge0165_checked w150D5Charge0165_columns hb

theorem w150D5Charge0165_peak :
    packetPeaks w150D5Packet0165 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0165_checked w150D5Charge0165_columns (by decide)

def w150D5Charge0166 : Component → Lanes × Lanes
  | .rough => (⟨4677009371842835820000000, 0⟩, ⟨4677012329010178520000000, 0⟩)
  | .score .first => (⟨1475052520626469379404134, 0⟩, ⟨1475053453268847439298124, 0⟩)
  | .residual .first => (⟨1475052520626469379404134, 0⟩, ⟨1475053453268847439298124, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨575626202346117308531574, 0⟩, ⟨575626566301558028473964, 0⟩)
  | .residual .third => (⟨899426318280352070872560, 0⟩, ⟨899426886967289410824160, 0⟩)
  | .score .fourth => (⟨1714909672354868924447760, 0⟩, ⟨1714910756653504137571360, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3756093598601677471385286, 0⟩, ⟨3756095973494786041929996, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0166_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0166 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0166_first hr
  · exact w150D5Samples0166_second hr
  · exact w150D5Samples0166_third hr
  · exact w150D5Samples0166_fourth hr
  · exact w150D5Samples0166_fifth hr

theorem w150D5Charge0166_checked :
    blockCheck w150D5Packet0166 w150D5Samples0166 MeshSide.shared 20000000 w150D5Charge0166 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0166_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0166 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0166 b :=
  blockPrices_sound w150D5Charge0166_checked w150D5Charge0166_columns hb

theorem w150D5Charge0166_peak :
    packetPeaks w150D5Packet0166 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0166_checked w150D5Charge0166_columns (by decide)

def w150D5Charge0167 : Component → Lanes × Lanes
  | .rough => (⟨13826428177718965940000000, 0⟩, ⟨13826433869608768600000000, 0⟩)
  | .score .first => (⟨6671328139107347208714558, 0⟩, ⟨6671330886665541501670748, 0⟩)
  | .residual .first => (⟨6671328139107347208714558, 0⟩, ⟨6671330886665541501670748, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨135393843617093619935784, 13070451378971531389227892⟩, ⟨135394004261148773004084, 13070446551412887148548654⟩)
  | .residual .third => (⟨19606380846903140737327428, 0⟩, ⟨19606388261375924117894556, 0⟩)
  | .score .fourth => (⟨24029422992501041720538970, 0⟩, ⟨24029431758579529664719476, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨24233242059524301541826936, 0⟩, ⟨24233251618962143302580216, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0167_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0167 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0167_first hr
  · exact w150D5Samples0167_second hr
  · exact w150D5Samples0167_third hr
  · exact w150D5Samples0167_fourth hr
  · exact w150D5Samples0167_fifth hr

theorem w150D5Charge0167_checked :
    blockCheck w150D5Packet0167 w150D5Samples0167 MeshSide.shared 20000000 w150D5Charge0167 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0167_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0167 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0167 b :=
  blockPrices_sound w150D5Charge0167_checked w150D5Charge0167_columns hb

theorem w150D5Charge0167_peak :
    packetPeaks w150D5Packet0167 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0167_checked w150D5Charge0167_columns (by decide)

def w150D5Charge0168 : Component → Lanes × Lanes
  | .rough => (⟨64775622186041967680000000, 0⟩, ⟨64775670442847993900000000, 0⟩)
  | .score .first => (⟨14948119218923244700192656, 0⟩, ⟨14948130355032552869577802, 0⟩)
  | .residual .first => (⟨14948119218923244700192656, 0⟩, ⟨14948130355032552869577802, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 34208092025232079277809998⟩, ⟨0, 34208068652240039556721764⟩)
  | .residual .third => (⟨49156187871163284256914420, 0⟩, ⟨49156222380264632147387800, 0⟩)
  | .score .fourth => (⟨79799561577321133697399872, 0⟩, ⟨79799624752010325989854060, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨66672263978255655169104544, 0⟩, ⟨66672312836675869839034162, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0168_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0168 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0168_first hr
  · exact w150D5Samples0168_second hr
  · exact w150D5Samples0168_third hr
  · exact w150D5Samples0168_fourth hr
  · exact w150D5Samples0168_fifth hr

theorem w150D5Charge0168_checked :
    blockCheck w150D5Packet0168 w150D5Samples0168 MeshSide.shared 20000000 w150D5Charge0168 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0168_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0168 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0168 b :=
  blockPrices_sound w150D5Charge0168_checked w150D5Charge0168_columns hb

theorem w150D5Charge0168_peak :
    packetPeaks w150D5Packet0168 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0168_checked w150D5Charge0168_columns (by decide)

def w150D5Charge0169 : Component → Lanes × Lanes
  | .rough => (⟨152840618216542532900000000, 0⟩, ⟨152840824722458903960000000, 0⟩)
  | .score .first => (⟨11113398455531076281399680, 136087147046853292030⟩, ⟨11113413739321050403266394, 136086964688342035810⟩)
  | .residual .first => (⟨11113398455531076281399680, 0⟩, ⟨11113413739321050403266394, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 27439965580409625581650310⟩, ⟨0, 27439932146491513341904574⟩)
  | .residual .third => (⟨38553330602022589623304254, 0⟩, ⟨38553379319730675984916704, 0⟩)
  | .score .fourth => (⟨53600033955492614431438870, 0⟩, ⟨53600106685529344858009414, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨103184159219319862753659684, 0⟩, ⟨103184297608248378447406854, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0169_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0169 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0169_first hr
  · exact w150D5Samples0169_second hr
  · exact w150D5Samples0169_third hr
  · exact w150D5Samples0169_fourth hr
  · exact w150D5Samples0169_fifth hr

theorem w150D5Charge0169_checked :
    blockCheck w150D5Packet0169 w150D5Samples0169 MeshSide.shared 20000000 w150D5Charge0169 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0169_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0169 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0169 b :=
  blockPrices_sound w150D5Charge0169_checked w150D5Charge0169_columns hb

theorem w150D5Charge0169_peak :
    packetPeaks w150D5Packet0169 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0169_checked w150D5Charge0169_columns (by decide)

def w150D5Charge0170 : Component → Lanes × Lanes
  | .rough => (⟨39304070466241009360000000, 0⟩, ⟨39304101878563350360000000, 0⟩)
  | .score .first => (⟨2178124984504824798188914, 1862831250007044766509682⟩, ⟨2178125225710302316888310, 1862830874431496791771594⟩)
  | .residual .first => (⟨2178124984504824798188914, 0⟩, ⟨2178125225710302316888310, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨3849750178915571798314440, 9267126524539842715283098⟩, ⟨3849750955020480668632440, 9267119424281334765161740⟩)
  | .residual .third => (⟨11445244408786159563350654, 0⟩, ⟨11445251750250145032171408, 0⟩)
  | .score .fourth => (⟨11310289199455617070678028, 0⟩, ⟨11310297472629954997931172, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨23537576006856019563780210, 2421623004403538106⟩, ⟨23537594237778864067267556, 2421622516207412406⟩)
  | .residual .fifth => (⟨2421622516207412406, 0⟩, ⟨2421623004403538106, 0⟩)

private theorem w150D5Charge0170_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0170 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0170_first hr
  · exact w150D5Samples0170_second hr
  · exact w150D5Samples0170_third hr
  · exact w150D5Samples0170_fourth hr
  · exact w150D5Samples0170_fifth hr

theorem w150D5Charge0170_checked :
    blockCheck w150D5Packet0170 w150D5Samples0170 MeshSide.shared 20000000 w150D5Charge0170 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0170_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0170 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0170 b :=
  blockPrices_sound w150D5Charge0170_checked w150D5Charge0170_columns hb

theorem w150D5Charge0170_peak :
    packetPeaks w150D5Packet0170 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0170_checked w150D5Charge0170_columns (by decide)

def w150D5Charge0171 : Component → Lanes × Lanes
  | .rough => (⟨66217089714866347060000000, 0⟩, ⟨66217178734226355160000000, 0⟩)
  | .score .first => (⟨15396750925110901936797946, 1507083367315555363663590⟩, ⟨15396772475104897715187666, 1507081299335944807592340⟩)
  | .residual .first => (⟨15396750925110901936797946, 0⟩, ⟨15396772475104897715187666, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1607537712399032610469344, 8740284027398405897864166⟩, ⟨1607539918222443667283344, 8740272597585296180279998⟩)
  | .residual .third => (⟨24137023522696198117077944, 0⟩, ⟨24137056502503303613051832, 0⟩)
  | .score .fourth => (⟨40722518214153565458949082, 0⟩, ⟨40722574282778144176212314, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨73263609748998025676474228, 0⟩, ⟨73263710209838532992595054, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0171_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0171 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0171_first hr
  · exact w150D5Samples0171_second hr
  · exact w150D5Samples0171_third hr
  · exact w150D5Samples0171_fourth hr
  · exact w150D5Samples0171_fifth hr

theorem w150D5Charge0171_checked :
    blockCheck w150D5Packet0171 w150D5Samples0171 MeshSide.shared 20000000 w150D5Charge0171 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0171_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0171 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0171 b :=
  blockPrices_sound w150D5Charge0171_checked w150D5Charge0171_columns hb

theorem w150D5Charge0171_peak :
    packetPeaks w150D5Packet0171 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0171_checked w150D5Charge0171_columns (by decide)

def w150D5Charge0172 : Component → Lanes × Lanes
  | .rough => (⟨77965756072264032320000000, 0⟩, ⟨77965815097434474340000000, 0⟩)
  | .score .first => (⟨3796058642653054991194850, 948657397126893841298530⟩, ⟨3796065073872261457387560, 948656990520792374063250⟩)
  | .residual .first => (⟨3796058642653054991194850, 0⟩, ⟨3796065073872261457387560, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨18059302646686900228911510, 27175833667273544000⟩, ⟨18059321087441630959005246, 27175825078030078780⟩)
  | .residual .third => (⟨27175825078030078780, 0⟩, ⟨27175833667273544000, 0⟩)
  | .score .fourth => (⟨30977841074730923296390504, 0⟩, ⟨30977871905661719919351524, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨53830448393312081186372290, 0⟩, ⟨53830500060559398999419608, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0172_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0172 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0172_first hr
  · exact w150D5Samples0172_second hr
  · exact w150D5Samples0172_third hr
  · exact w150D5Samples0172_fourth hr
  · exact w150D5Samples0172_fifth hr

theorem w150D5Charge0172_checked :
    blockCheck w150D5Packet0172 w150D5Samples0172 MeshSide.shared 20000000 w150D5Charge0172 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0172_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0172 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0172 b :=
  blockPrices_sound w150D5Charge0172_checked w150D5Charge0172_columns hb

theorem w150D5Charge0172_peak :
    packetPeaks w150D5Packet0172 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0172_checked w150D5Charge0172_columns (by decide)

def w150D5Charge0173 : Component → Lanes × Lanes
  | .rough => (⟨25429223366788825900000000, 0⟩, ⟨25429228923153396200000000, 0⟩)
  | .score .first => (⟨130585795745496264541676, 5717638108263074082322380⟩, ⟨130585829247693770842408, 5717636864674889629541610⟩)
  | .residual .first => (⟨130585795745496264541676, 0⟩, ⟨130585829247693770842408, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨11859048972720408927167768, 0⟩, ⟨11859051553735260637912144, 0⟩)
  | .residual .third => (⟨87894671079659788793148, 0⟩, ⟨87894693629314699202184, 0⟩)
  | .score .fourth => (⟨384555985791011191356572, 0⟩, ⟨384556084448126304853576, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨645636367562101508846260, 7432888659854367108⟩, ⟨645636533202146659485080, 7432887043198618926⟩)
  | .residual .fifth => (⟨7432887043198618926, 0⟩, ⟨7432888659854367108, 0⟩)

private theorem w150D5Charge0173_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0173 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0173_first hr
  · exact w150D5Samples0173_second hr
  · exact w150D5Samples0173_third hr
  · exact w150D5Samples0173_fourth hr
  · exact w150D5Samples0173_fifth hr

theorem w150D5Charge0173_checked :
    blockCheck w150D5Packet0173 w150D5Samples0173 MeshSide.shared 20000000 w150D5Charge0173 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0173_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0173 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0173 b :=
  blockPrices_sound w150D5Charge0173_checked w150D5Charge0173_columns hb

theorem w150D5Charge0173_peak :
    packetPeaks w150D5Packet0173 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0173_checked w150D5Charge0173_columns (by decide)

def w150D5Charge0174 : Component → Lanes × Lanes
  | .rough => (⟨1864164139151766780000000, 0⟩, ⟨1864164878402919860000000, 0⟩)
  | .score .first => (⟨0, 22950270331528044394566⟩, ⟨0, 22950264284218190173186⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨787276262616782553631426, 0⟩, ⟨787276554968359131641062, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨600678798406866729272076, 0⟩, ⟨600679036611478129552612, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1001457753040026302871792, 0⟩, ⟨1001458158978147927970256, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0174_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0174 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0174_first hr
  · exact w150D5Samples0174_second hr
  · exact w150D5Samples0174_third hr
  · exact w150D5Samples0174_fourth hr
  · exact w150D5Samples0174_fifth hr

theorem w150D5Charge0174_checked :
    blockCheck w150D5Packet0174 w150D5Samples0174 MeshSide.shared 20000000 w150D5Charge0174 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0174_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0174 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0174 b :=
  blockPrices_sound w150D5Charge0174_checked w150D5Charge0174_columns hb

theorem w150D5Charge0174_peak :
    packetPeaks w150D5Packet0174 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0174_checked w150D5Charge0174_columns (by decide)

def w150D5Charge0175 : Component → Lanes × Lanes
  | .rough => (⟨16284776388738809140000000, 0⟩, ⟨16284801332630552200000000, 0⟩)
  | .score .first => (⟨0, 22798721865682773080⟩, ⟨0, 22798686944234332796⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨3400891939720860942487568, 0⟩, ⟨3400897121932499265122696, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨10470583997096096007478280, 0⟩, ⟨10470600070061091938872832, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨17168784421903604616165000, 11210365146102576⟩, ⟨17168810777002133375789548, 11210364198197742⟩)
  | .residual .fifth => (⟨11210364198197742, 0⟩, ⟨11210365146102576, 0⟩)

private theorem w150D5Charge0175_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0175 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0175_first hr
  · exact w150D5Samples0175_second hr
  · exact w150D5Samples0175_third hr
  · exact w150D5Samples0175_fourth hr
  · exact w150D5Samples0175_fifth hr

theorem w150D5Charge0175_checked :
    blockCheck w150D5Packet0175 w150D5Samples0175 MeshSide.shared 20000000 w150D5Charge0175 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0175_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0175 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0175 b :=
  blockPrices_sound w150D5Charge0175_checked w150D5Charge0175_columns hb

theorem w150D5Charge0175_peak :
    packetPeaks w150D5Packet0175 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0175_checked w150D5Charge0175_columns (by decide)

def w150D5Charge0176 : Component → Lanes × Lanes
  | .rough => (⟨113161991394248540000000, 0⟩, ⟨113161999321126880000000, 0⟩)
  | .score .first => (⟨0, 158426799049577632⟩, ⟨0, 158426787951947956⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨59963095216783873298670, 0⟩, ⟨59963099439050977832382, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨48162063756969346677652, 0⟩, ⟨48162067078213296717436, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨72344928269975970615284, 0⟩, ⟨72344933258863841583254, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0176_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0176 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0176_first hr
  · exact w150D5Samples0176_second hr
  · exact w150D5Samples0176_third hr
  · exact w150D5Samples0176_fourth hr
  · exact w150D5Samples0176_fifth hr

theorem w150D5Charge0176_checked :
    blockCheck w150D5Packet0176 w150D5Samples0176 MeshSide.shared 20000000 w150D5Charge0176 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0176_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0176 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0176 b :=
  blockPrices_sound w150D5Charge0176_checked w150D5Charge0176_columns hb

theorem w150D5Charge0176_peak :
    packetPeaks w150D5Packet0176 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0176_checked w150D5Charge0176_columns (by decide)

def w150D5ChargePage011 : Component → Lanes × Lanes
  | .rough => (⟨467368679826985330600000000, 0⟩, ⟨467369156127574584700000000, 0⟩)
  | .score .first => (⟨56341721928071937308057238, 10160881168624811660424750⟩, ⟨56341780788119216557872064, 10160877036189635838393640⟩)
  | .residual .first => (⟨56341721928071937308057238, 0⟩, ⟨56341780788119216557872064, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨41173919039243305669140560, 92725946712385152135379464⟩, ⟨41173949364295916358845508, 92725866547836149022695510⟩)
  | .residual .third => (⟨144227031142601706649748472, 0⟩, ⟨144227162997739137047670610, 0⟩)
  | .score .fourth => (⟨255122528851670842906311752, 1276538596214200642960⟩, ⟨255122786991491512861341144, 1276538434416092159520⟩)
  | .residual .fourth => (⟨1276538434416092159520, 0⟩, ⟨1276538596214200642960, 0⟩)
  | .score .fifth => (⟨370856546086301826255987192, 9865722029404007790⟩, ⟨370856944431905357667440784, 9865719923604229074⟩)
  | .residual .fifth => (⟨9865719923604229074, 0⟩, ⟨9865722029404007790, 0⟩)

theorem w150D5ChargePage011_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page011.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage011 b := by
  have h1 := w150D5Charge0161_price hb
  have h2 := w150D5Charge0162_price hb
  have h3 := w150D5Charge0163_price hb
  have h4 := w150D5Charge0164_price hb
  have h5 := w150D5Charge0165_price hb
  have h6 := w150D5Charge0166_price hb
  have h7 := w150D5Charge0167_price hb
  have h8 := w150D5Charge0168_price hb
  have h9 := w150D5Charge0169_price hb
  have h10 := w150D5Charge0170_price hb
  have h11 := w150D5Charge0171_price hb
  have h12 := w150D5Charge0172_price hb
  have h13 := w150D5Charge0173_price hb
  have h14 := w150D5Charge0174_price hb
  have h15 := w150D5Charge0175_price hb
  have h16 := w150D5Charge0176_price hb
  simp only [w150D5Page011, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage011_peak :
    packetPeaks (w150D5Page011.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page011, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0161_peak, w150D5Charge0162_peak, w150D5Charge0163_peak, w150D5Charge0164_peak, w150D5Charge0165_peak, w150D5Charge0166_peak, w150D5Charge0167_peak, w150D5Charge0168_peak, w150D5Charge0169_peak, w150D5Charge0170_peak, w150D5Charge0171_peak, w150D5Charge0172_peak, w150D5Charge0173_peak, w150D5Charge0174_peak, w150D5Charge0175_peak, w150D5Charge0176_peak]


end Goldbach.DS7.Finite
