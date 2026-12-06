import Goldbach.DoubleSieve7Data150DegreeD5Page007
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0022
import Goldbach.DoubleSieve7Data150SamplesD5Part0023
import Goldbach.DoubleSieve7Data150SamplesD5Part0024

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0097 : Component → Lanes × Lanes
  | .rough => (⟨40245661321817960000000, 0⟩, ⟨40245715050123820000000, 0⟩)
  | .score .first => (⟨0, 3173274017414637897450⟩, ⟨0, 3173269781072041601100⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨12305823297351237447892, 0⟩, ⟨12305839725731745156614, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨28171962925272572, 0⟩, ⟨28172000535086674, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨27109457343545916947020, 0⟩, ⟨27109493534905880090090, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0097_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0097 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0097_first hr
  · exact w150D5Samples0097_second hr
  · exact w150D5Samples0097_third hr
  · exact w150D5Samples0097_fourth hr
  · exact w150D5Samples0097_fifth hr

theorem w150D5Charge0097_checked :
    blockCheck w150D5Packet0097 w150D5Samples0097 MeshSide.shared 20000000 w150D5Charge0097 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0097_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0097 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0097 b :=
  blockPrices_sound w150D5Charge0097_checked w150D5Charge0097_columns hb

theorem w150D5Charge0097_peak :
    packetPeaks w150D5Packet0097 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0097_checked w150D5Charge0097_columns (by decide)

def w150D5Charge0098 : Component → Lanes × Lanes
  | .rough => (⟨1050737189381151400000000, 0⟩, ⟨1050737447392232440000000, 0⟩)
  | .score .first => (⟨0, 64662067291283766687868⟩, ⟨0, 64662051413359242810580⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨274806547225459255586660, 0⟩, ⟨274806614704877556437036, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨770541411111356218882740, 0⟩, ⟨770541600319680123378204, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1029047872317945672801200, 0⟩, ⟨1029048125003161977973520, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0098_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0098 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0098_first hr
  · exact w150D5Samples0098_second hr
  · exact w150D5Samples0098_third hr
  · exact w150D5Samples0098_fourth hr
  · exact w150D5Samples0098_fifth hr

theorem w150D5Charge0098_checked :
    blockCheck w150D5Packet0098 w150D5Samples0098 MeshSide.shared 20000000 w150D5Charge0098 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0098_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0098 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0098 b :=
  blockPrices_sound w150D5Charge0098_checked w150D5Charge0098_columns hb

theorem w150D5Charge0098_peak :
    packetPeaks w150D5Packet0098 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0098_checked w150D5Charge0098_columns (by decide)

def w150D5Charge0099 : Component → Lanes × Lanes
  | .rough => (⟨174105345929129380000000, 0⟩, ⟨174105567924070880000000, 0⟩)
  | .score .first => (⟨7078337122167915992476, 7568383525096530979916⟩, ⟨7078341244592906245980, 7568371695836575298862⟩)
  | .residual .first => (⟨7078337122167915992476, 0⟩, ⟨7078341244592906245980, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨46811281133488339783992, 0⟩, ⟨46811347357973609642052, 0⟩)
  | .residual .third => (⟨20448712366412368, 0⟩, ⟨20448724275746640, 0⟩)
  | .score .fourth => (⟨385117541515960475459294, 0⟩, ⟨385117765808579979474056, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨557656454370826488057122, 0⟩, ⟨557656860383432983914820, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0099_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0099 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0099_first hr
  · exact w150D5Samples0099_second hr
  · exact w150D5Samples0099_third hr
  · exact w150D5Samples0099_fourth hr
  · exact w150D5Samples0099_fifth hr

theorem w150D5Charge0099_checked :
    blockCheck w150D5Packet0099 w150D5Samples0099 MeshSide.shared 20000000 w150D5Charge0099 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0099_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0099 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0099 b :=
  blockPrices_sound w150D5Charge0099_checked w150D5Charge0099_columns hb

theorem w150D5Charge0099_peak :
    packetPeaks w150D5Packet0099 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0099_checked w150D5Charge0099_columns (by decide)

def w150D5Charge0100 : Component → Lanes × Lanes
  | .rough => (⟨216326878510489060000000, 0⟩, ⟨216326895961214660000000, 0⟩)
  | .score .first => (⟨446024437384964833274, 13114453350782954110284⟩, ⟨446024623549180298282, 13114452359612592438956⟩)
  | .residual .first => (⟨446024437384964833274, 0⟩, ⟨446024623549180298282, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨49524786241485682849702, 0⟩, ⟨49524790103068606698102, 0⟩)
  | .residual .third => (⟨99118617600571527968, 0⟩, ⟨99118658971263662624, 0⟩)
  | .score .fourth => (⟨21905103059121701342342, 0⟩, ⟨21905112201947164850262, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨252361324369671704796504, 0⟩, ⟨252361353739305067483800, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0100_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0100 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0100_first hr
  · exact w150D5Samples0100_second hr
  · exact w150D5Samples0100_third hr
  · exact w150D5Samples0100_fourth hr
  · exact w150D5Samples0100_fifth hr

theorem w150D5Charge0100_checked :
    blockCheck w150D5Packet0100 w150D5Samples0100 MeshSide.shared 20000000 w150D5Charge0100 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0100_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0100 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0100 b :=
  blockPrices_sound w150D5Charge0100_checked w150D5Charge0100_columns hb

theorem w150D5Charge0100_peak :
    packetPeaks w150D5Packet0100 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0100_checked w150D5Charge0100_columns (by decide)

def w150D5Charge0101 : Component → Lanes × Lanes
  | .rough => (⟨1326196057583571040000000, 0⟩, ⟨1326197107906978660000000, 0⟩)
  | .score .first => (⟨20515769206291833894794, 72495381197399710745164⟩, ⟨20515783281385924102362, 72495322816591524625082⟩)
  | .residual .first => (⟨20515769206291833894794, 0⟩, ⟨20515783281385924102362, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨328612791885907311432916, 0⟩, ⟨328613054072920864698974, 0⟩)
  | .residual .third => (⟨59268307829151992, 0⟩, ⟨59268348490898616, 0⟩)
  | .score .fourth => (⟨1449627602373751691404464, 0⟩, ⟨1449628643732052087350306, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2529906092195531678309168, 0⟩, ⟨2529907965439323373490984, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0101_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0101 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0101_first hr
  · exact w150D5Samples0101_second hr
  · exact w150D5Samples0101_third hr
  · exact w150D5Samples0101_fourth hr
  · exact w150D5Samples0101_fifth hr

theorem w150D5Charge0101_checked :
    blockCheck w150D5Packet0101 w150D5Samples0101 MeshSide.shared 20000000 w150D5Charge0101 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0101_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0101 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0101 b :=
  blockPrices_sound w150D5Charge0101_checked w150D5Charge0101_columns hb

theorem w150D5Charge0101_peak :
    packetPeaks w150D5Packet0101 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0101_checked w150D5Charge0101_columns (by decide)

def w150D5Charge0102 : Component → Lanes × Lanes
  | .rough => (⟨1460373089278148100000000, 0⟩, ⟨1460373409862634240000000, 0⟩)
  | .score .first => (⟨673479808478668548964576, 166816172724679469160⟩, ⟨673479956182155209806028, 166816135776737697300⟩)
  | .residual .first => (⟨673479808478668548964576, 0⟩, ⟨673479956182155209806028, 0⟩)
  | .score .second => (⟨0, 366525236484576000000⟩, ⟨0, 366525155303280000000⟩)
  | .residual .second => (⟨366525155303280000000, 0⟩, ⟨366525236484576000000, 0⟩)
  | .score .third => (⟨58179081823204704544, 1557487524747982170854088⟩, ⟨58179112120881829142, 1557487184062880402699496⟩)
  | .residual .third => (⟨2230908813459725746959528, 0⟩, ⟨2230909301818016498830974, 0⟩)
  | .score .fourth => (⟨2385188453434535663750386, 0⟩, ⟨2385188991092091794111222, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2842072221970245977164824, 0⟩, ⟨2842072863752191548178020, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0102_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0102 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0102_first hr
  · exact w150D5Samples0102_second hr
  · exact w150D5Samples0102_third hr
  · exact w150D5Samples0102_fourth hr
  · exact w150D5Samples0102_fifth hr

theorem w150D5Charge0102_checked :
    blockCheck w150D5Packet0102 w150D5Samples0102 MeshSide.shared 20000000 w150D5Charge0102 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0102_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0102 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0102 b :=
  blockPrices_sound w150D5Charge0102_checked w150D5Charge0102_columns hb

theorem w150D5Charge0102_peak :
    packetPeaks w150D5Packet0102 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0102_checked w150D5Charge0102_columns (by decide)

def w150D5Charge0103 : Component → Lanes × Lanes
  | .rough => (⟨3226131479660024920000000, 0⟩, ⟨3226132553076420760000000, 0⟩)
  | .score .first => (⟨833498736680746177246452, 0⟩, ⟨833498992808527717678068, 0⟩)
  | .residual .first => (⟨833498736680746177246452, 0⟩, ⟨833498992808527717678068, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 2094823773863231232402492⟩, ⟨0, 2094823120672385703957492⟩)
  | .residual .third => (⟨2928321857353131881203944, 0⟩, ⟨2928322766671758950080560, 0⟩)
  | .score .fourth => (⟨911733720020489471912000, 0⟩, ⟨911734011129549996959288, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4503454634073598083305576, 0⟩, ⟨4503456060259866486049184, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0103_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0103 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0103_first hr
  · exact w150D5Samples0103_second hr
  · exact w150D5Samples0103_third hr
  · exact w150D5Samples0103_fourth hr
  · exact w150D5Samples0103_fifth hr

theorem w150D5Charge0103_checked :
    blockCheck w150D5Packet0103 w150D5Samples0103 MeshSide.shared 20000000 w150D5Charge0103 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0103_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0103 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0103 b :=
  blockPrices_sound w150D5Charge0103_checked w150D5Charge0103_columns hb

theorem w150D5Charge0103_peak :
    packetPeaks w150D5Packet0103 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0103_checked w150D5Charge0103_columns (by decide)

def w150D5Charge0104 : Component → Lanes × Lanes
  | .rough => (⟨12775299942443069360000000, 0⟩, ⟨12775304221884702840000000, 0⟩)
  | .score .first => (⟨0, 16607895488450113692⟩, ⟨0, 16607889925175990168⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 1474089975415966133425956⟩, ⟨0, 1474089481628741756866024⟩)
  | .residual .third => (⟨1474089481628741756866024, 0⟩, ⟨1474089975415966133425956, 0⟩)
  | .score .fourth => (⟨1703386952645681187273984, 0⟩, ⟨1703387523242463722349696, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨9902081329127864800044688, 0⟩, ⟨9902084646105101255532072, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0104_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0104 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0104_first hr
  · exact w150D5Samples0104_second hr
  · exact w150D5Samples0104_third hr
  · exact w150D5Samples0104_fourth hr
  · exact w150D5Samples0104_fifth hr

theorem w150D5Charge0104_checked :
    blockCheck w150D5Packet0104 w150D5Samples0104 MeshSide.shared 20000000 w150D5Charge0104 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0104_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0104 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0104 b :=
  blockPrices_sound w150D5Charge0104_checked w150D5Charge0104_columns hb

theorem w150D5Charge0104_peak :
    packetPeaks w150D5Packet0104 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0104_checked w150D5Charge0104_columns (by decide)

def w150D5Charge0105 : Component → Lanes × Lanes
  | .rough => (⟨12098104527563916280000000, 0⟩, ⟨12098105658823699560000000, 0⟩)
  | .score .first => (⟨1065124691330996345803248, 1562881023620135181340350⟩, ⟨1065124770963182297230082, 1562880854443143453003420⟩)
  | .residual .first => (⟨1065124691330996345803248, 0⟩, ⟨1065124770963182297230082, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2448491328176615482469328, 573538800610821333972410⟩, ⟨2448491593218186627334440, 573538757731198527624240⟩)
  | .residual .third => (⟨1638663449062194873427488, 0⟩, ⟨1638663571574003631202492, 0⟩)
  | .score .fourth => (⟨2662842344631209840307908, 0⟩, ⟨2662842543714213136069516, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨7539553130013014531322396, 0⟩, ⟨7539553749993507754488570, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0105_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0105 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0105_first hr
  · exact w150D5Samples0105_second hr
  · exact w150D5Samples0105_third hr
  · exact w150D5Samples0105_fourth hr
  · exact w150D5Samples0105_fifth hr

theorem w150D5Charge0105_checked :
    blockCheck w150D5Packet0105 w150D5Samples0105 MeshSide.shared 20000000 w150D5Charge0105 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0105_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0105 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0105 b :=
  blockPrices_sound w150D5Charge0105_checked w150D5Charge0105_columns hb

theorem w150D5Charge0105_peak :
    packetPeaks w150D5Packet0105 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0105_checked w150D5Charge0105_columns (by decide)

def w150D5Charge0106 : Component → Lanes × Lanes
  | .rough => (⟨16416699406787279640000000, 0⟩, ⟨16416710265637492940000000, 0⟩)
  | .score .first => (⟨0, 348790090749665786861030⟩, ⟨0, 348789767266626052984284⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4185212038700634273788576, 586358211197169787144230⟩, ⟨4185215920319302816567904, 586358171262144918304472⟩)
  | .residual .third => (⟨586358171262144918304472, 0⟩, ⟨586358211197169787144230, 0⟩)
  | .score .fourth => (⟨4833741393023483195803320, 0⟩, ⟨4833745293857582718065352, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨10435599266128474997429140, 0⟩, ⟨10435605559899058943325464, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0106_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0106 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0106_first hr
  · exact w150D5Samples0106_second hr
  · exact w150D5Samples0106_third hr
  · exact w150D5Samples0106_fourth hr
  · exact w150D5Samples0106_fifth hr

theorem w150D5Charge0106_checked :
    blockCheck w150D5Packet0106 w150D5Samples0106 MeshSide.shared 20000000 w150D5Charge0106 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0106_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0106 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0106 b :=
  blockPrices_sound w150D5Charge0106_checked w150D5Charge0106_columns hb

theorem w150D5Charge0106_peak :
    packetPeaks w150D5Packet0106 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0106_checked w150D5Charge0106_columns (by decide)

def w150D5Charge0107 : Component → Lanes × Lanes
  | .rough => (⟨3278543405490421000000000, 0⟩, ⟨3278543914146119560000000, 0⟩)
  | .score .first => (⟨655704418991657062452700, 0⟩, ⟨655704520722135522044572, 0⟩)
  | .residual .first => (⟨655704418991657062452700, 0⟩, ⟨655704520722135522044572, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 25223477603483170834860⟩, ⟨0, 25223473690140553963500⟩)
  | .residual .third => (⟨680927892681797616416200, 0⟩, ⟨680927998325618692879432, 0⟩)
  | .score .fourth => (⟨437142617845021989782400, 0⟩, ⟨437142685666324363860864, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3557358605197499578850400, 0⟩, ⟨3557359157110499518069344, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0107_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0107 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0107_first hr
  · exact w150D5Samples0107_second hr
  · exact w150D5Samples0107_third hr
  · exact w150D5Samples0107_fourth hr
  · exact w150D5Samples0107_fifth hr

theorem w150D5Charge0107_checked :
    blockCheck w150D5Packet0107 w150D5Samples0107 MeshSide.shared 20000000 w150D5Charge0107 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0107_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0107 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0107 b :=
  blockPrices_sound w150D5Charge0107_checked w150D5Charge0107_columns hb

theorem w150D5Charge0107_peak :
    packetPeaks w150D5Packet0107 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0107_checked w150D5Charge0107_columns (by decide)

def w150D5Charge0108 : Component → Lanes × Lanes
  | .rough => (⟨17837703346613271100000000, 0⟩, ⟨17837712071605669420000000, 0⟩)
  | .score .first => (⟨0, 4116417733620476134888110⟩, ⟨0, 4116415720149617878382550⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨6448993322365191516334920, 0⟩, ⟨6448996476774513226232424, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨19621473681274598210, 0⟩, ⟨19621483278766236362, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4428546988389995541398790, 0⟩, ⟨4428549154534260780667038, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0108_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0108 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0108_first hr
  · exact w150D5Samples0108_second hr
  · exact w150D5Samples0108_third hr
  · exact w150D5Samples0108_fourth hr
  · exact w150D5Samples0108_fifth hr

theorem w150D5Charge0108_checked :
    blockCheck w150D5Packet0108 w150D5Samples0108 MeshSide.shared 20000000 w150D5Charge0108 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0108_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0108 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0108 b :=
  blockPrices_sound w150D5Charge0108_checked w150D5Charge0108_columns hb

theorem w150D5Charge0108_peak :
    packetPeaks w150D5Packet0108 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0108_checked w150D5Charge0108_columns (by decide)

def w150D5Charge0109 : Component → Lanes × Lanes
  | .rough => (⟨5219328974684395740000000, 0⟩, ⟨5219330166561753420000000, 0⟩)
  | .score .first => (⟨0, 160601398890188433610110⟩, ⟨0, 160601362215526199117670⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2449063647059569139321904, 0⟩, ⟨2449064206323704932565232, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨5741261872152835314, 0⟩, ⟨5741263183217928762, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2913510333267937310201970, 0⟩, ⟨2913510998592352466222010, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0109_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0109 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0109_first hr
  · exact w150D5Samples0109_second hr
  · exact w150D5Samples0109_third hr
  · exact w150D5Samples0109_fourth hr
  · exact w150D5Samples0109_fifth hr

theorem w150D5Charge0109_checked :
    blockCheck w150D5Packet0109 w150D5Samples0109 MeshSide.shared 20000000 w150D5Charge0109 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0109_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0109 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0109 b :=
  blockPrices_sound w150D5Charge0109_checked w150D5Charge0109_columns hb

theorem w150D5Charge0109_peak :
    packetPeaks w150D5Packet0109 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0109_checked w150D5Charge0109_columns (by decide)

def w150D5Charge0110 : Component → Lanes × Lanes
  | .rough => (⟨4700952011038303940000000, 0⟩, ⟨4700952646775283860000000, 0⟩)
  | .score .first => (⟨0, 370658363816614194151350⟩, ⟨0, 370658313690342669909150⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1509722960820180009921244, 0⟩, ⟨1509723164988764027377036, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨1723687731792990621411132, 0⟩, ⟨1723687964897270427321708, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2694407526645937466688674, 0⟩, ⟨2694407891026279925293706, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0110_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0110 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0110_first hr
  · exact w150D5Samples0110_second hr
  · exact w150D5Samples0110_third hr
  · exact w150D5Samples0110_fourth hr
  · exact w150D5Samples0110_fifth hr

theorem w150D5Charge0110_checked :
    blockCheck w150D5Packet0110 w150D5Samples0110 MeshSide.shared 20000000 w150D5Charge0110 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0110_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0110 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0110 b :=
  blockPrices_sound w150D5Charge0110_checked w150D5Charge0110_columns hb

theorem w150D5Charge0110_peak :
    packetPeaks w150D5Packet0110 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0110_checked w150D5Charge0110_columns (by decide)

def w150D5Charge0111 : Component → Lanes × Lanes
  | .rough => (⟨156559759662727740000000, 0⟩, ⟨156559951218395680000000, 0⟩)
  | .score .first => (⟨0, 12344360753692453378800⟩, ⟨0, 12344345650006925479650⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨80387205508376117925948, 0⟩, ⟨80387303864587689531936, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨172215735629000514, 0⟩, ⟨172215946340235248, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨38868919315729787009286, 0⟩, ⟨38868966873044755238352, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0111_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0111 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0111_first hr
  · exact w150D5Samples0111_second hr
  · exact w150D5Samples0111_third hr
  · exact w150D5Samples0111_fourth hr
  · exact w150D5Samples0111_fifth hr

theorem w150D5Charge0111_checked :
    blockCheck w150D5Packet0111 w150D5Samples0111 MeshSide.shared 20000000 w150D5Charge0111 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0111_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0111 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0111 b :=
  blockPrices_sound w150D5Charge0111_checked w150D5Charge0111_columns hb

theorem w150D5Charge0111_peak :
    packetPeaks w150D5Packet0111 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0111_checked w150D5Charge0111_columns (by decide)

def w150D5Charge0112 : Component → Lanes × Lanes
  | .rough => (⟨1089542873652188100000000, 0⟩, ⟨1089543457435448580000000, 0⟩)
  | .score .first => (⟨0, 85907777760141531911550⟩, ⟨0, 85907731730290901214750⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨458863814050090514004060, 0⟩, ⟨458864059911928501633308, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨1198497161017406910, 0⟩, ⟨1198497803178993438, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨608199719987193006335550, 0⟩, ⟨608200045864057646808990, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0112_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0112 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0112_first hr
  · exact w150D5Samples0112_second hr
  · exact w150D5Samples0112_third hr
  · exact w150D5Samples0112_fourth hr
  · exact w150D5Samples0112_fifth hr

theorem w150D5Charge0112_checked :
    blockCheck w150D5Packet0112 w150D5Samples0112 MeshSide.shared 20000000 w150D5Charge0112 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0112_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0112 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0112 b :=
  blockPrices_sound w150D5Charge0112_checked w150D5Charge0112_columns hb

theorem w150D5Charge0112_peak :
    packetPeaks w150D5Packet0112 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0112_checked w150D5Charge0112_columns (by decide)

def w150D5ChargePage007 : Component → Lanes × Lanes
  | .rough => (⟨81066849949599904760000000, 0⟩, ⟨81066881051262241320000000, 0⟩)
  | .score .first => (⟨3255847786247912849187520, 6818797732661104446144834⟩, ⟨3255848389825528757405374, 6818794987237727970553522⟩)
  | .residual .first => (⟨3255847786247912849187520, 0⟩, ⟨3255848389825528757405374, 0⟩)
  | .score .second => (⟨0, 366525236484576000000⟩, ⟨0, 366525155303280000000⟩)
  | .residual .second => (⟨366525155303280000000, 0⟩, ⟨366525236484576000000, 0⟩)
  | .score .third => (⟨18292853725546172085571686, 6311521763438653828634036⟩, ⟨18292862550477681085704200, 6311520189047491863415224⟩)
  | .residual .third => (⟨9539368863782357560269984, 0⟩, ⟨9539371023378577723871524, 0⟩)
  | .score .fourth => (⟨17284941633074015056443490, 0⟩, ⟨17284948897293967552270958, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨53859733874715012540662308, 0⟩, ⟨53859752892110350362825964, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D5ChargePage007_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page007.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage007 b := by
  have h1 := w150D5Charge0097_price hb
  have h2 := w150D5Charge0098_price hb
  have h3 := w150D5Charge0099_price hb
  have h4 := w150D5Charge0100_price hb
  have h5 := w150D5Charge0101_price hb
  have h6 := w150D5Charge0102_price hb
  have h7 := w150D5Charge0103_price hb
  have h8 := w150D5Charge0104_price hb
  have h9 := w150D5Charge0105_price hb
  have h10 := w150D5Charge0106_price hb
  have h11 := w150D5Charge0107_price hb
  have h12 := w150D5Charge0108_price hb
  have h13 := w150D5Charge0109_price hb
  have h14 := w150D5Charge0110_price hb
  have h15 := w150D5Charge0111_price hb
  have h16 := w150D5Charge0112_price hb
  simp only [w150D5Page007, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage007_peak :
    packetPeaks (w150D5Page007.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page007, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0097_peak, w150D5Charge0098_peak, w150D5Charge0099_peak, w150D5Charge0100_peak, w150D5Charge0101_peak, w150D5Charge0102_peak, w150D5Charge0103_peak, w150D5Charge0104_peak, w150D5Charge0105_peak, w150D5Charge0106_peak, w150D5Charge0107_peak, w150D5Charge0108_peak, w150D5Charge0109_peak, w150D5Charge0110_peak, w150D5Charge0111_peak, w150D5Charge0112_peak]


end Goldbach.DS7.Finite
