import Goldbach.DoubleSieve7Data150DegreeD7Page003
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD7Part0013
import Goldbach.DoubleSieve7Data150SamplesD7Part0014
import Goldbach.DoubleSieve7Data150SamplesD7Part0015
import Goldbach.DoubleSieve7Data150SamplesD7Part0016
import Goldbach.DoubleSieve7Data150SamplesD7Part0017
import Goldbach.DoubleSieve7Data150SamplesD7Part0018
import Goldbach.DoubleSieve7Data150SamplesD7Part0019

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Charge0033 : Component → Lanes × Lanes
  | .rough => (⟨317660795383900000000, 0⟩, ⟨317660825990860000000, 0⟩)
  | .score .first => (⟨0, 5229191063095723590042⟩, ⟨0, 5229190559257577349330⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7623859823780640000000⟩, ⟨0, 7623859089213600000000⟩)
  | .residual .second => (⟨7623859089213600000000, 0⟩, ⟨7623859823780640000000, 0⟩)
  | .score .third => (⟨0, 2643105034774095996016⟩, ⟨0, 2643104780108101777840⟩)
  | .residual .third => (⟨2643104780108101777840, 0⟩, ⟨2643105034774095996016, 0⟩)
  | .score .fourth => (⟨12335832562526657219490, 0⟩, ⟨12335833751097419789226, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3962102224384879959060, 0⟩, ⟨3962102606137699507044, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0033_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0033 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0033_first hr
  · exact w150D7Samples0033_second hr
  · exact w150D7Samples0033_third hr
  · exact w150D7Samples0033_fourth hr
  · exact w150D7Samples0033_fifth hr

theorem w150D7Charge0033_checked :
    blockCheck w150D7Packet0033 w150D7Samples0033 MeshSide.shared 20000000 w150D7Charge0033 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0033_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0033 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0033 b :=
  blockPrices_sound w150D7Charge0033_checked w150D7Charge0033_columns hb

theorem w150D7Charge0033_peak :
    packetPeaks w150D7Packet0033 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0033_checked w150D7Charge0033_columns (by decide)

def w150D7Charge0034 : Component → Lanes × Lanes
  | .rough => (⟨489827866029560000000, 0⟩, ⟨489827903597840000000, 0⟩)
  | .score .first => (⟨0, 7454811852347715626480⟩, ⟨0, 7454811280586782941320⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10580282717713344000000⟩, ⟨0, 10580281906238496000000⟩)
  | .residual .second => (⟨10580281906238496000000, 0⟩, ⟨10580282717713344000000, 0⟩)
  | .score .third => (⟨0, 3414985900995488255584⟩, ⟨0, 3414985639076668232656⟩)
  | .residual .third => (⟨3414985639076668232656, 0⟩, ⟨3414985900995488255584, 0⟩)
  | .score .fourth => (⟨18695104593419965531744, 0⟩, ⟨18695106027276576606016, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5551251534352161430960, 0⟩, ⟨5551251960115958177440, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0034_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0034 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0034_first hr
  · exact w150D7Samples0034_second hr
  · exact w150D7Samples0034_third hr
  · exact w150D7Samples0034_fourth hr
  · exact w150D7Samples0034_fifth hr

theorem w150D7Charge0034_checked :
    blockCheck w150D7Packet0034 w150D7Samples0034 MeshSide.shared 20000000 w150D7Charge0034 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0034_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0034 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0034 b :=
  blockPrices_sound w150D7Charge0034_checked w150D7Charge0034_columns hb

theorem w150D7Charge0034_peak :
    packetPeaks w150D7Packet0034 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0034_checked w150D7Charge0034_columns (by decide)

def w150D7Charge0035 : Component → Lanes × Lanes
  | .rough => (⟨278908752068740000000, 0⟩, ⟨278909181524460000000, 0⟩)
  | .score .first => (⟨0, 4591278747997127677962⟩, ⟨0, 4591271678488301670078⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6693820356587040000000⟩, ⟨0, 6693810049649760000000⟩)
  | .residual .second => (⟨6693810049649760000000, 0⟩, ⟨6693820356587040000000, 0⟩)
  | .score .third => (⟨0, 2320670984949316456176⟩, ⟨0, 2320667411652004129744⟩)
  | .residual .third => (⟨2320667411652004129744, 0⟩, ⟨2320670984949316456176, 0⟩)
  | .score .fourth => (⟨10830960936130727617134, 0⟩, ⟨10830977613334625368986, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3478757854385117318796, 0⟩, ⟨3478763210876973452484, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0035_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0035 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0035_first hr
  · exact w150D7Samples0035_second hr
  · exact w150D7Samples0035_third hr
  · exact w150D7Samples0035_fourth hr
  · exact w150D7Samples0035_fifth hr

theorem w150D7Charge0035_checked :
    blockCheck w150D7Packet0035 w150D7Samples0035 MeshSide.shared 20000000 w150D7Charge0035 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0035_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0035 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0035 b :=
  blockPrices_sound w150D7Charge0035_checked w150D7Charge0035_columns hb

theorem w150D7Charge0035_peak :
    packetPeaks w150D7Packet0035 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0035_checked w150D7Charge0035_columns (by decide)

def w150D7Charge0036 : Component → Lanes × Lanes
  | .rough => (⟨521028689391000000000, 0⟩, ⟨521028722105000000000, 0⟩)
  | .score .first => (⟨0, 7929664815810354935000⟩, ⟨0, 7929664317927908577000⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 11254220397468000000000⟩, ⟨0, 11254219690845600000000⟩)
  | .residual .second => (⟨11254219690845600000000, 0⟩, ⟨11254220397468000000000, 0⟩)
  | .score .third => (⟨0, 3632512004589926998000⟩, ⟨0, 3632511776514213171600⟩)
  | .residual .third => (⟨3632511776514213171600, 0⟩, ⟨3632512004589926998000, 0⟩)
  | .score .fourth => (⟨19885936509274546418400, 0⟩, ⟨19885937757859394452000, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5904852524761702806000, 0⟩, ⟨5904852895511623930000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0036_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0036 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0036_first hr
  · exact w150D7Samples0036_second hr
  · exact w150D7Samples0036_third hr
  · exact w150D7Samples0036_fourth hr
  · exact w150D7Samples0036_fifth hr

theorem w150D7Charge0036_checked :
    blockCheck w150D7Packet0036 w150D7Samples0036 MeshSide.shared 20000000 w150D7Charge0036 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0036_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0036 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0036 b :=
  blockPrices_sound w150D7Charge0036_checked w150D7Charge0036_columns hb

theorem w150D7Charge0036_peak :
    packetPeaks w150D7Packet0036 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0036_checked w150D7Charge0036_columns (by decide)

def w150D7Charge0037 : Component → Lanes × Lanes
  | .rough => (⟨215158062194000000000, 0⟩, ⟨215158173415180000000, 0⟩)
  | .score .first => (⟨0, 3809130696377684791232⟩, ⟨0, 3809128727333218105600⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5680175778160752000000⟩, ⟨0, 5680172841921600000000⟩)
  | .residual .second => (⟨5680172841921600000000, 0⟩, ⟨5680175778160752000000, 0⟩)
  | .score .third => (⟨0, 2080416791282419357848⟩, ⟨0, 2080415715857736458400⟩)
  | .residual .third => (⟨2080415715857736458400, 0⟩, ⟨2080416791282419357848, 0⟩)
  | .score .fourth => (⟨8498746856160382665200, 0⟩, ⟨8498751249398749959844, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2928822941729548011200, 0⟩, ⟨2928824455719496928464, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0037_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0037 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0037_first hr
  · exact w150D7Samples0037_second hr
  · exact w150D7Samples0037_third hr
  · exact w150D7Samples0037_fourth hr
  · exact w150D7Samples0037_fifth hr

theorem w150D7Charge0037_checked :
    blockCheck w150D7Packet0037 w150D7Samples0037 MeshSide.shared 20000000 w150D7Charge0037 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0037_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0037 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0037 b :=
  blockPrices_sound w150D7Charge0037_checked w150D7Charge0037_columns hb

theorem w150D7Charge0037_peak :
    packetPeaks w150D7Packet0037 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0037_checked w150D7Charge0037_columns (by decide)

def w150D7Charge0038 : Component → Lanes × Lanes
  | .rough => (⟨253834854276460000000, 0⟩, ⟨253834867292360000000, 0⟩)
  | .score .first => (⟨0, 4178516552700425032092⟩, ⟨0, 4178516338438475212362⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6092036815016640000000⟩, ⟨0, 6092036502635040000000⟩)
  | .residual .second => (⟨6092036502635040000000, 0⟩, ⟨6092036815016640000000, 0⟩)
  | .score .third => (⟨0, 2112039511478684064416⟩, ⟨0, 2112039403179554907376⟩)
  | .residual .third => (⟨2112039403179554907376, 0⟩, ⟨2112039511478684064416, 0⟩)
  | .score .fourth => (⟨9857257509865399092186, 0⟩, ⟨9857258015316387642876, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3166017511036386793284, 0⟩, ⟨3166017673380393645144, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0038_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0038 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0038_first hr
  · exact w150D7Samples0038_second hr
  · exact w150D7Samples0038_third hr
  · exact w150D7Samples0038_fourth hr
  · exact w150D7Samples0038_fifth hr

theorem w150D7Charge0038_checked :
    blockCheck w150D7Packet0038 w150D7Samples0038 MeshSide.shared 20000000 w150D7Charge0038 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0038_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0038 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0038 b :=
  blockPrices_sound w150D7Charge0038_checked w150D7Charge0038_columns hb

theorem w150D7Charge0038_peak :
    packetPeaks w150D7Packet0038 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0038_checked w150D7Charge0038_columns (by decide)

def w150D7Charge0039 : Component → Lanes × Lanes
  | .rough => (⟨216087179608620000000, 0⟩, ⟨216087260312980000000, 0⟩)
  | .score .first => (⟨0, 3288685388256539926060⟩, ⟨0, 3288684159996951109140⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4667484822760368000000⟩, ⟨0, 4667483079546192000000⟩)
  | .residual .second => (⟨4667483079546192000000, 0⟩, ⟨4667484822760368000000, 0⟩)
  | .score .third => (⟨0, 1506518803713212342648⟩, ⟨0, 1506518241057941941512⟩)
  | .residual .third => (⟨1506518241057941941512, 0⟩, ⟨1506518803713212342648, 0⟩)
  | .score .fourth => (⟨8247330754833955842288, 0⟩, ⟨8247333835051632257552, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2448930268258344628920, 0⟩, ⟨2448931182886182996680, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0039_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0039 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0039_first hr
  · exact w150D7Samples0039_second hr
  · exact w150D7Samples0039_third hr
  · exact w150D7Samples0039_fourth hr
  · exact w150D7Samples0039_fifth hr

theorem w150D7Charge0039_checked :
    blockCheck w150D7Packet0039 w150D7Samples0039 MeshSide.shared 20000000 w150D7Charge0039 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0039_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0039 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0039 b :=
  blockPrices_sound w150D7Charge0039_checked w150D7Charge0039_columns hb

theorem w150D7Charge0039_peak :
    packetPeaks w150D7Packet0039 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0039_checked w150D7Charge0039_columns (by decide)

def w150D7Charge0040 : Component → Lanes × Lanes
  | .rough => (⟨240872223648740000000, 0⟩, ⟨240872512965480000000, 0⟩)
  | .score .first => (⟨0, 3965136047907708231756⟩, ⟨0, 3965131285304367096078⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5780940311171520000000⟩, ⟨0, 5780933367569760000000⟩)
  | .residual .second => (⟨5780933367569760000000, 0⟩, ⟨5780940311171520000000, 0⟩)
  | .score .third => (⟨0, 2004185910465608256288⟩, ⟨0, 2004183503198266577744⟩)
  | .residual .third => (⟨2004183503198266577744, 0⟩, ⟨2004185910465608256288, 0⟩)
  | .score .fourth => (⟨9353875149444796195134, 0⟩, ⟨9353886384582761089068, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3004337919502593050796, 0⟩, ⟨3004341528076631028792, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0040_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0040 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0040_first hr
  · exact w150D7Samples0040_second hr
  · exact w150D7Samples0040_third hr
  · exact w150D7Samples0040_fourth hr
  · exact w150D7Samples0040_fifth hr

theorem w150D7Charge0040_checked :
    blockCheck w150D7Packet0040 w150D7Samples0040 MeshSide.shared 20000000 w150D7Charge0040 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0040_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0040 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0040 b :=
  blockPrices_sound w150D7Charge0040_checked w150D7Charge0040_columns hb

theorem w150D7Charge0040_peak :
    packetPeaks w150D7Packet0040 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0040_checked w150D7Charge0040_columns (by decide)

def w150D7Charge0041 : Component → Lanes × Lanes
  | .rough => (⟨203489120737820000000, 0⟩, ⟨203489132439240000000, 0⟩)
  | .score .first => (⟨0, 3096951368408506052280⟩, ⟨0, 3096951190321704821540⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4395365260687584000000⟩, ⟨0, 4395365007936912000000⟩)
  | .residual .second => (⟨4395365007936912000000, 0⟩, ⟨4395365260687584000000, 0⟩)
  | .score .third => (⟨0, 1418687080057299970224⟩, ⟨0, 1418686998477251083432⟩)
  | .residual .third => (⟨1418686998477251083432, 0⟩, ⟨1418687080057299970224, 0⟩)
  | .score .fourth => (⟨7766504643055629608368, 0⟩, ⟨7766505089660010377376, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2306155635603682756120, 0⟩, ⟨2306155768216647909840, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0041_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0041 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0041_first hr
  · exact w150D7Samples0041_second hr
  · exact w150D7Samples0041_third hr
  · exact w150D7Samples0041_fourth hr
  · exact w150D7Samples0041_fifth hr

theorem w150D7Charge0041_checked :
    blockCheck w150D7Packet0041 w150D7Samples0041 MeshSide.shared 20000000 w150D7Charge0041 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0041_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0041 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0041 b :=
  blockPrices_sound w150D7Charge0041_checked w150D7Charge0041_columns hb

theorem w150D7Charge0041_peak :
    packetPeaks w150D7Packet0041 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0041_checked w150D7Charge0041_columns (by decide)

def w150D7Charge0042 : Component → Lanes × Lanes
  | .rough => (⟨241851234324500000000, 0⟩, ⟨241851244761280000000, 0⟩)
  | .score .first => (⟨0, 3380340167657853550304⟩, ⟨0, 3380340021783613002850⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4643543899416576000000⟩, ⟨0, 4643543699030400000000⟩)
  | .residual .second => (⟨4643543699030400000000, 0⟩, ⟨4643543899416576000000, 0⟩)
  | .score .third => (⟨0, 1359951219164208050688⟩, ⟨0, 1359951160477258975200⟩)
  | .residual .third => (⟨1359951160477258975200, 0⟩, ⟨1359951219164208050688, 0⟩)
  | .score .fourth => (⟨9069425084233128894650, 0⟩, ⟨9069425475612542752096, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2465283131156818351700, 0⟩, ⟨2465283237542951750848, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0042_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0042 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0042_first hr
  · exact w150D7Samples0042_second hr
  · exact w150D7Samples0042_third hr
  · exact w150D7Samples0042_fourth hr
  · exact w150D7Samples0042_fifth hr

theorem w150D7Charge0042_checked :
    blockCheck w150D7Packet0042 w150D7Samples0042 MeshSide.shared 20000000 w150D7Charge0042 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0042_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0042 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0042 b :=
  blockPrices_sound w150D7Charge0042_checked w150D7Charge0042_columns hb

theorem w150D7Charge0042_peak :
    packetPeaks w150D7Packet0042 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0042_checked w150D7Charge0042_columns (by decide)

def w150D7Charge0043 : Component → Lanes × Lanes
  | .rough => (⟨228374614807160000000, 0⟩, ⟨228374916644460000000, 0⟩)
  | .score .first => (⟨0, 3475694265016447921620⟩, ⟨0, 3475689671280025408520⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4932898199520336000000⟩, ⟨0, 4932891679834656000000⟩)
  | .residual .second => (⟨4932891679834656000000, 0⟩, ⟨4932898199520336000000, 0⟩)
  | .score .third => (⟨0, 1592185979511212725896⟩, ⟨0, 1592183875159630622416⟩)
  | .residual .third => (⟨1592183875159630622416, 0⟩, ⟨1592185979511212725896, 0⟩)
  | .score .fourth => (⟨8716301391567212965984, 0⟩, ⟨8716312911695578539504, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2588184582334121552560, 0⟩, ⟨2588188003076163714360, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0043_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0043 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0043_first hr
  · exact w150D7Samples0043_second hr
  · exact w150D7Samples0043_third hr
  · exact w150D7Samples0043_fourth hr
  · exact w150D7Samples0043_fifth hr

theorem w150D7Charge0043_checked :
    blockCheck w150D7Packet0043 w150D7Samples0043 MeshSide.shared 20000000 w150D7Charge0043 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0043_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0043 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0043 b :=
  blockPrices_sound w150D7Charge0043_checked w150D7Charge0043_columns hb

theorem w150D7Charge0043_peak :
    packetPeaks w150D7Packet0043 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0043_checked w150D7Charge0043_columns (by decide)

def w150D7Charge0044 : Component → Lanes × Lanes
  | .rough => (⟨305107481242700000000, 0⟩, ⟨305107820584160000000, 0⟩)
  | .score .first => (⟨0, 4264473488260094861488⟩, ⟨0, 4264468745305106468110⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5858070155215872000000⟩, ⟨0, 5858063639859840000000⟩)
  | .residual .second => (⟨5858063639859840000000, 0⟩, ⟨5858070155215872000000, 0⟩)
  | .score .third => (⟨0, 1715648612805456020736⟩, ⟨0, 1715646704658021445920⟩)
  | .residual .third => (⟨1715646704658021445920, 0⟩, ⟨1715648612805456020736, 0⟩)
  | .score .fourth => (⟨11441535336788705510390, 0⟩, ⟨11441548062098783171312, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3110078510859089527820, 0⟩, ⟨3110081969897780716256, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0044_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0044 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0044_first hr
  · exact w150D7Samples0044_second hr
  · exact w150D7Samples0044_third hr
  · exact w150D7Samples0044_fourth hr
  · exact w150D7Samples0044_fifth hr

theorem w150D7Charge0044_checked :
    blockCheck w150D7Packet0044 w150D7Samples0044 MeshSide.shared 20000000 w150D7Charge0044 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0044_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0044 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0044 b :=
  blockPrices_sound w150D7Charge0044_checked w150D7Charge0044_columns hb

theorem w150D7Charge0044_peak :
    packetPeaks w150D7Packet0044 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0044_checked w150D7Charge0044_columns (by decide)

def w150D7Charge0045 : Component → Lanes × Lanes
  | .rough => (⟨95433022678100000000, 0⟩, ⟨95433027592800000000, 0⟩)
  | .score .first => (⟨0, 1215304448866942812480⟩, ⟨0, 1215304386280048887960⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1603274863559040000000⟩, ⟨0, 1603274780992080000000⟩)
  | .residual .second => (⟨1603274780992080000000, 0⟩, ⟨1603274863559040000000, 0⟩)
  | .score .third => (⟨0, 407916222844680684480⟩, ⟨0, 407916201837426581960⟩)
  | .residual .third => (⟨407916201837426581960, 0⟩, ⟨407916222844680684480, 0⟩)
  | .score .fourth => (⟨3515117830427371956900, 0⟩, ⟨3515118011452232287200, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨864022644538477252320, 0⟩, ⟨864022689034732028160, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0045_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0045 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0045_first hr
  · exact w150D7Samples0045_second hr
  · exact w150D7Samples0045_third hr
  · exact w150D7Samples0045_fourth hr
  · exact w150D7Samples0045_fifth hr

theorem w150D7Charge0045_checked :
    blockCheck w150D7Packet0045 w150D7Samples0045 MeshSide.shared 20000000 w150D7Charge0045 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0045_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0045 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0045 b :=
  blockPrices_sound w150D7Charge0045_checked w150D7Charge0045_columns hb

theorem w150D7Charge0045_peak :
    packetPeaks w150D7Packet0045 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0045_checked w150D7Charge0045_columns (by decide)

def w150D7Charge0046 : Component → Lanes × Lanes
  | .rough => (⟨183342138608700000000, 0⟩, ⟨183342382632720000000, 0⟩)
  | .score .first => (⟨0, 2562565353174901633896⟩, ⟨0, 2562561942465986351910⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3520173746548224000000⟩, ⟨0, 3520169061287040000000⟩)
  | .residual .second => (⟨3520169061287040000000, 0⟩, ⟨3520173746548224000000, 0⟩)
  | .score .third => (⟨0, 1030950645021268451712⟩, ⟨0, 1030949272852339439520⟩)
  | .residual .third => (⟨1030949272852339439520, 0⟩, ⟨1030950645021268451712, 0⟩)
  | .score .fourth => (⟨6875333076297826156590, 0⟩, ⟨6875342227202407333704, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1868877298909265223420, 0⟩, ⟨1868879786340440769552, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0046_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0046 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0046_first hr
  · exact w150D7Samples0046_second hr
  · exact w150D7Samples0046_third hr
  · exact w150D7Samples0046_fourth hr
  · exact w150D7Samples0046_fifth hr

theorem w150D7Charge0046_checked :
    blockCheck w150D7Packet0046 w150D7Samples0046 MeshSide.shared 20000000 w150D7Charge0046 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0046_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0046 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0046 b :=
  blockPrices_sound w150D7Charge0046_checked w150D7Charge0046_columns hb

theorem w150D7Charge0046_peak :
    packetPeaks w150D7Packet0046 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0046_checked w150D7Charge0046_columns (by decide)

def w150D7Charge0047 : Component → Lanes × Lanes
  | .rough => (⟨197775723534720000000, 0⟩, ⟨197775929356320000000, 0⟩)
  | .score .first => (⟨0, 2518603599700360331712⟩, ⟨0, 2518600978638109009152⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3322635613186176000000⟩, ⟨0, 3322632155383296000000⟩)
  | .residual .second => (⟨3322632155383296000000, 0⟩, ⟨3322635613186176000000, 0⟩)
  | .score .third => (⟨0, 845367815604260488512⟩, ⟨0, 845366935846258781952⟩)
  | .residual .third => (⟨845366935846258781952, 0⟩, ⟨845367815604260488512, 0⟩)
  | .score .fourth => (⟨7284742248681855377280, 0⟩, ⟨7284749829780679915680, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1790603492151503913984, 0⟩, ⟨1790605355600005749504, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0047_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0047 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0047_first hr
  · exact w150D7Samples0047_second hr
  · exact w150D7Samples0047_third hr
  · exact w150D7Samples0047_fourth hr
  · exact w150D7Samples0047_fifth hr

theorem w150D7Charge0047_checked :
    blockCheck w150D7Packet0047 w150D7Samples0047 MeshSide.shared 20000000 w150D7Charge0047 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0047_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0047 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0047 b :=
  blockPrices_sound w150D7Charge0047_checked w150D7Charge0047_columns hb

theorem w150D7Charge0047_peak :
    packetPeaks w150D7Packet0047 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0047_checked w150D7Charge0047_columns (by decide)

def w150D7Charge0048 : Component → Lanes × Lanes
  | .rough => (⟨152459379430620000000, 0⟩, ⟨152459572106400000000, 0⟩)
  | .score .first => (⟨0, 1681083454808279515114⟩, ⟨0, 1681081290438017532934⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2058193227404208000000⟩, ⟨0, 2058190549317120000000⟩)
  | .residual .second => (⟨2058190549317120000000, 0⟩, ⟨2058193227404208000000, 0⟩)
  | .score .third => (⟨0, 368928353153579757400⟩, ⟨0, 368927843649304120672⟩)
  | .residual .third => (⟨368927843649304120672, 0⟩, ⟨368928353153579757400, 0⟩)
  | .score .fourth => (⟨5475832016926545730862, 0⟩, ⟨5475838958580226556054, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1141404453712925846588, 0⟩, ⟨1141405932756320083508, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0048_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0048 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0048_first hr
  · exact w150D7Samples0048_second hr
  · exact w150D7Samples0048_third hr
  · exact w150D7Samples0048_fourth hr
  · exact w150D7Samples0048_fifth hr

theorem w150D7Charge0048_checked :
    blockCheck w150D7Packet0048 w150D7Samples0048 MeshSide.shared 20000000 w150D7Charge0048 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0048_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0048 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0048 b :=
  blockPrices_sound w150D7Charge0048_checked w150D7Charge0048_columns hb

theorem w150D7Charge0048_peak :
    packetPeaks w150D7Packet0048 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0048_checked w150D7Charge0048_columns (by decide)

def w150D7ChargePage003 : Component → Lanes × Lanes
  | .rough => (⟨4141211137965340000000, 0⟩, ⟨4141213473321540000000, 0⟩)
  | .score .first => (⟨0, 62641431310386666489518⟩, ⟨0, 62641396573846193543884⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 88706975988196320000000⟩, ⟨0, 88706927101261392000000⟩)
  | .residual .second => (⟨88706927101261392000000, 0⟩, ⟨88706975988196320000000, 0⟩)
  | .score .third => (⟨0, 28454070870410717876624⟩, ⟨0, 28454055463601978247944⟩)
  | .residual .third => (⟨28454055463601978247944, 0⟩, ⟨28454070870410717876624, 0⟩)
  | .score .fourth => (⟨157849836499634706782600, 0⟩, ⟨157849925200000008098494, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨46579682527676618423528, 0⟩, ⟨46579708255170002388076, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D7ChargePage003_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D7Page003.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7ChargePage003 b := by
  have h1 := w150D7Charge0033_price hb
  have h2 := w150D7Charge0034_price hb
  have h3 := w150D7Charge0035_price hb
  have h4 := w150D7Charge0036_price hb
  have h5 := w150D7Charge0037_price hb
  have h6 := w150D7Charge0038_price hb
  have h7 := w150D7Charge0039_price hb
  have h8 := w150D7Charge0040_price hb
  have h9 := w150D7Charge0041_price hb
  have h10 := w150D7Charge0042_price hb
  have h11 := w150D7Charge0043_price hb
  have h12 := w150D7Charge0044_price hb
  have h13 := w150D7Charge0045_price hb
  have h14 := w150D7Charge0046_price hb
  have h15 := w150D7Charge0047_price hb
  have h16 := w150D7Charge0048_price hb
  simp only [w150D7Page003, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D7ChargePage003_peak :
    packetPeaks (w150D7Page003.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D7Page003, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D7Charge0033_peak, w150D7Charge0034_peak, w150D7Charge0035_peak, w150D7Charge0036_peak, w150D7Charge0037_peak, w150D7Charge0038_peak, w150D7Charge0039_peak, w150D7Charge0040_peak, w150D7Charge0041_peak, w150D7Charge0042_peak, w150D7Charge0043_peak, w150D7Charge0044_peak, w150D7Charge0045_peak, w150D7Charge0046_peak, w150D7Charge0047_peak, w150D7Charge0048_peak]


end Goldbach.DS7.Finite
