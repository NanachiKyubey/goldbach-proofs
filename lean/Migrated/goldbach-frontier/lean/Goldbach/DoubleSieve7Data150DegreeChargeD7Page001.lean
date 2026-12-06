import Goldbach.DoubleSieve7Data150DegreeD7Page001
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD7Part0001
import Goldbach.DoubleSieve7Data150SamplesD7Part0002
import Goldbach.DoubleSieve7Data150SamplesD7Part0003
import Goldbach.DoubleSieve7Data150SamplesD7Part0004
import Goldbach.DoubleSieve7Data150SamplesD7Part0005
import Goldbach.DoubleSieve7Data150SamplesD7Part0006
import Goldbach.DoubleSieve7Data150SamplesD7Part0007
import Goldbach.DoubleSieve7Data150SamplesD7Part0008

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Charge0001 : Component → Lanes × Lanes
  | .rough => (⟨41819201430380000000, 0⟩, ⟨41819216888080000000, 0⟩)
  | .score .first => (⟨0, 1177618648949779187084⟩, ⟨0, 1177618213969912829264⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1948759085915616000000⟩, ⟨0, 1948758366182256000000⟩)
  | .residual .second => (⟨1948758366182256000000, 0⟩, ⟨1948759085915616000000, 0⟩)
  | .score .third => (⟨0, 879070582743121235568⟩, ⟨0, 879070258142157524248⟩)
  | .residual .third => (⟨879070258142157524248, 0⟩, ⟨879070582743121235568, 0⟩)
  | .score .fourth => (⟨1886506753536947161396, 0⟩, ⟨1886507450685812388196, 0⟩)
  | .residual .fourth => (⟨62251612645308838604, 0⟩, ⟨62251635229803611804, 0⟩)
  | .score .fifth => (⟨970395330624055117168, 0⟩, ⟨970395689032990691608, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0001_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0001 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0001_first hr
  · exact w150D7Samples0001_second hr
  · exact w150D7Samples0001_third hr
  · exact w150D7Samples0001_fourth hr
  · exact w150D7Samples0001_fifth hr

theorem w150D7Charge0001_checked :
    blockCheck w150D7Packet0001 w150D7Samples0001 MeshSide.shared 20000000 w150D7Charge0001 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0001 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0001 b :=
  blockPrices_sound w150D7Charge0001_checked w150D7Charge0001_columns hb

theorem w150D7Charge0001_peak :
    packetPeaks w150D7Packet0001 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0001_checked w150D7Charge0001_columns (by decide)

def w150D7Charge0002 : Component → Lanes × Lanes
  | .rough => (⟨68378609081860000000, 0⟩, ⟨68378638304380000000, 0⟩)
  | .score .first => (⟨0, 1756640983820147735804⟩, ⟨0, 1756640234836378932608⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2860152043565136000000⟩, ⟨0, 2860150824602832000000⟩)
  | .residual .second => (⟨2860150824602832000000, 0⟩, ⟨2860152043565136000000, 0⟩)
  | .score .third => (⟨0, 1254018934160784490248⟩, ⟨0, 1254018400128279058056⟩)
  | .residual .third => (⟨1254018400128279058056, 0⟩, ⟨1254018934160784490248, 0⟩)
  | .score .fourth => (⟨2993999360668133838412, 0⟩, ⟨2994000639260301769336, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1431761633377038653296, 0⟩, ⟨1431762243663311311048, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0002_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0002 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0002_first hr
  · exact w150D7Samples0002_second hr
  · exact w150D7Samples0002_third hr
  · exact w150D7Samples0002_fourth hr
  · exact w150D7Samples0002_fifth hr

theorem w150D7Charge0002_checked :
    blockCheck w150D7Packet0002 w150D7Samples0002 MeshSide.shared 20000000 w150D7Charge0002 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0002_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0002 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0002 b :=
  blockPrices_sound w150D7Charge0002_checked w150D7Charge0002_columns hb

theorem w150D7Charge0002_peak :
    packetPeaks w150D7Packet0002 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0002_checked w150D7Charge0002_columns (by decide)

def w150D7Charge0003 : Component → Lanes × Lanes
  | .rough => (⟨116070119858420000000, 0⟩, ⟨116070154015060000000, 0⟩)
  | .score .first => (⟨0, 2822681502258253544820⟩, ⟨0, 2822680660819121857250⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4547539596445296000000⟩, ⟨0, 4547538237364992000000⟩)
  | .residual .second => (⟨4547538237364992000000, 0⟩, ⟨4547539596445296000000, 0⟩)
  | .score .third => (⟨0, 1955867506982123722456⟩, ⟨0, 1955866919700982463392⟩)
  | .residual .third => (⟨1955866919700982463392, 0⟩, ⟨1955867506982123722456, 0⟩)
  | .score .fourth => (⟨4996795775889666445018, 0⟩, ⟨4996797252117772471944, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2284358995391997993940, 0⟩, ⟨2284359677524476543960, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0003_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0003 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0003_first hr
  · exact w150D7Samples0003_second hr
  · exact w150D7Samples0003_third hr
  · exact w150D7Samples0003_fourth hr
  · exact w150D7Samples0003_fifth hr

theorem w150D7Charge0003_checked :
    blockCheck w150D7Packet0003 w150D7Samples0003 MeshSide.shared 20000000 w150D7Charge0003 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0003_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0003 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0003 b :=
  blockPrices_sound w150D7Charge0003_checked w150D7Charge0003_columns hb

theorem w150D7Charge0003_peak :
    packetPeaks w150D7Packet0003 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0003_checked w150D7Charge0003_columns (by decide)

def w150D7Charge0004 : Component → Lanes × Lanes
  | .rough => (⟨151136015565520000000, 0⟩, ⟨151136065135580000000, 0⟩)
  | .score .first => (⟨0, 3489191101922080842860⟩, ⟨0, 3489189938454574519078⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5561581511323728000000⟩, ⟨0, 5561579650374288000000⟩)
  | .residual .second => (⟨5561579650374288000000, 0⟩, ⟨5561581511323728000000, 0⟩)
  | .score .third => (⟨0, 2344550972730867238408⟩, ⟨0, 2344550183052233004872⟩)
  | .residual .third => (⟨2344550183052233004872, 0⟩, ⟨2344550972730867238408, 0⟩)
  | .score .fourth => (⟨6406427480015975371946, 0⟩, ⟨6406429591450762916392, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2803622407117634003756, 0⟩, ⟨2803623344155001629480, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0004_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0004 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0004_first hr
  · exact w150D7Samples0004_second hr
  · exact w150D7Samples0004_third hr
  · exact w150D7Samples0004_fourth hr
  · exact w150D7Samples0004_fifth hr

theorem w150D7Charge0004_checked :
    blockCheck w150D7Packet0004 w150D7Samples0004 MeshSide.shared 20000000 w150D7Charge0004 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0004_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0004 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0004 b :=
  blockPrices_sound w150D7Charge0004_checked w150D7Charge0004_columns hb

theorem w150D7Charge0004_peak :
    packetPeaks w150D7Packet0004 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0004_checked w150D7Charge0004_columns (by decide)

def w150D7Charge0005 : Component → Lanes × Lanes
  | .rough => (⟨189056523161160000000, 0⟩, ⟨189056590712120000000, 0⟩)
  | .score .first => (⟨0, 4129769796405251635234⟩, ⟨0, 4129768292341478822352⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6503256423399120000000⟩, ⟨0, 6503254044740640000000⟩)
  | .residual .second => (⟨6503254044740640000000, 0⟩, ⟨6503256423399120000000, 0⟩)
  | .score .third => (⟨0, 2677817849104065372072⟩, ⟨0, 2677816861391735151696⟩)
  | .residual .third => (⟨2677816861391735151696, 0⟩, ⟨2677817849104065372072, 0⟩)
  | .score .fourth => (⟨7887780626651693630856, 0⟩, ⟨7887783460280449204262, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3291592575673376590464, 0⟩, ⟨3291593777899955445188, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0005_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0005 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0005_first hr
  · exact w150D7Samples0005_second hr
  · exact w150D7Samples0005_third hr
  · exact w150D7Samples0005_fourth hr
  · exact w150D7Samples0005_fifth hr

theorem w150D7Charge0005_checked :
    blockCheck w150D7Packet0005 w150D7Samples0005 MeshSide.shared 20000000 w150D7Charge0005 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0005_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0005 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0005 b :=
  blockPrices_sound w150D7Charge0005_checked w150D7Charge0005_columns hb

theorem w150D7Charge0005_peak :
    packetPeaks w150D7Packet0005 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0005_checked w150D7Charge0005_columns (by decide)

def w150D7Charge0006 : Component → Lanes × Lanes
  | .rough => (⟨294647178175800000000, 0⟩, ⟨294647217099780000000, 0⟩)
  | .score .first => (⟨0, 6078975820944726453116⟩, ⟨0, 6078975028061406368634⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9445098869441520000000⟩, ⟨0, 9445097641359888000000⟩)
  | .residual .second => (⟨9445097641359888000000, 0⟩, ⟨9445098869441520000000, 0⟩)
  | .score .third => (⟨0, 3785482516405094745368⟩, ⟨0, 3785482027371929549640⟩)
  | .residual .third => (⟨3785482027371929549640, 0⟩, ⟨3785482516405094745368, 0⟩)
  | .score .fourth => (⟨12101460476936008198734, 0⟩, ⟨12101462070125102648848, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4802185715883656597748, 0⟩, ⟨4802186340938691334312, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0006_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0006 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0006_first hr
  · exact w150D7Samples0006_second hr
  · exact w150D7Samples0006_third hr
  · exact w150D7Samples0006_fourth hr
  · exact w150D7Samples0006_fifth hr

theorem w150D7Charge0006_checked :
    blockCheck w150D7Packet0006 w150D7Samples0006 MeshSide.shared 20000000 w150D7Charge0006 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0006_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0006 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0006 b :=
  blockPrices_sound w150D7Charge0006_checked w150D7Charge0006_columns hb

theorem w150D7Charge0006_peak :
    packetPeaks w150D7Packet0006 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0006_checked w150D7Charge0006_columns (by decide)

def w150D7Charge0007 : Component → Lanes × Lanes
  | .rough => (⟨527513837676260000000, 0⟩, ⟨527513956200240000000, 0⟩)
  | .score .first => (⟨0, 10256174603248911585484⟩, ⟨0, 10256172298776114442566⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 15698180902580832000000⟩, ⟨0, 15698177375307168000000⟩)
  | .residual .second => (⟨15698177375307168000000, 0⟩, ⟨15698180902580832000000, 0⟩)
  | .score .third => (⟨0, 6096359009872878795184⟩, ⟨0, 6096357640038037583216⟩)
  | .residual .third => (⟨6096357640038037583216, 0⟩, ⟨6096359009872878795184, 0⟩)
  | .score .fourth => (⟨21328974964387712793990, 0⟩, ⟨21328979756709187670660, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨8022116490576998044572, 0⟩, ⟨8022118293086845685528, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0007_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0007 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0007_first hr
  · exact w150D7Samples0007_second hr
  · exact w150D7Samples0007_third hr
  · exact w150D7Samples0007_fourth hr
  · exact w150D7Samples0007_fifth hr

theorem w150D7Charge0007_checked :
    blockCheck w150D7Packet0007 w150D7Samples0007 MeshSide.shared 20000000 w150D7Charge0007 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0007_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0007 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0007 b :=
  blockPrices_sound w150D7Charge0007_checked w150D7Charge0007_columns hb

theorem w150D7Charge0007_peak :
    packetPeaks w150D7Packet0007 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0007_checked w150D7Charge0007_columns (by decide)

def w150D7Charge0008 : Component → Lanes × Lanes
  | .rough => (⟨1016347274752980000000, 0⟩, ⟨1016347557860080000000, 0⟩)
  | .score .first => (⟨0, 17256202329738709004396⟩, ⟨0, 17256197551561148666648⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 25407628815704160000000⟩, ⟨0, 25407621793567824000000⟩)
  | .residual .second => (⟨25407621793567824000000, 0⟩, ⟨25407628815704160000000, 0⟩)
  | .score .third => (⟨0, 9027102718694164444848⟩, ⟨0, 9027100235210010490568⟩)
  | .residual .third => (⟨9027100235210010490568, 0⟩, ⟨9027102718694164444848, 0⟩)
  | .score .fourth => (⟨39750192763499606376100, 0⟩, ⟨39750203820709216525348, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨13158766590290112450016, 0⟩, ⟨13158770229476312266072, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0008_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0008 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0008_first hr
  · exact w150D7Samples0008_second hr
  · exact w150D7Samples0008_third hr
  · exact w150D7Samples0008_fourth hr
  · exact w150D7Samples0008_fifth hr

theorem w150D7Charge0008_checked :
    blockCheck w150D7Packet0008 w150D7Samples0008 MeshSide.shared 20000000 w150D7Charge0008 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0008_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0008 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0008 b :=
  blockPrices_sound w150D7Charge0008_checked w150D7Charge0008_columns hb

theorem w150D7Charge0008_peak :
    packetPeaks w150D7Packet0008 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0008_checked w150D7Charge0008_columns (by decide)

def w150D7Charge0009 : Component → Lanes × Lanes
  | .rough => (⟨132119768827740000000, 0⟩, ⟨132119888438000000000, 0⟩)
  | .score .first => (⟨0, 3065878317184213588576⟩, ⟨0, 3065875547744782807046⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4892150491864512000000⟩, ⟨0, 4892146074802176000000⟩)
  | .residual .second => (⟨4892146074802176000000, 0⟩, ⟨4892150491864512000000, 0⟩)
  | .score .third => (⟨0, 2066603625027015212640⟩, ⟨0, 2066601760773774791264⟩)
  | .residual .third => (⟨2066601760773774791264, 0⟩, ⟨2066603625027015212640, 0⟩)
  | .score .fourth => (⟨5608784136176702169262, 0⟩, ⟨5608789210603732835696, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2465270326589091154492, 0⟩, ⟨2465272552798481545472, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0009_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0009 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0009_first hr
  · exact w150D7Samples0009_second hr
  · exact w150D7Samples0009_third hr
  · exact w150D7Samples0009_fourth hr
  · exact w150D7Samples0009_fifth hr

theorem w150D7Charge0009_checked :
    blockCheck w150D7Packet0009 w150D7Samples0009 MeshSide.shared 20000000 w150D7Charge0009 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0009_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0009 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0009 b :=
  blockPrices_sound w150D7Charge0009_checked w150D7Charge0009_columns hb

theorem w150D7Charge0009_peak :
    packetPeaks w150D7Packet0009 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0009_checked w150D7Charge0009_columns (by decide)

def w150D7Charge0010 : Component → Lanes × Lanes
  | .rough => (⟨245956113484240000000, 0⟩, ⟨245956248355900000000, 0⟩)
  | .score .first => (⟨0, 5271035600900020559450⟩, ⟨0, 5271032710494405070520⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 8264129944758240000000⟩, ⟨0, 8264125413070464000000⟩)
  | .residual .second => (⟨8264125413070464000000, 0⟩, ⟨8264129944758240000000, 0⟩)
  | .score .third => (⟨0, 3373387738405514805840⟩, ⟨0, 3373385888587072933824⟩)
  | .residual .third => (⟨3373385888587072933824, 0⟩, ⟨3373387738405514805840, 0⟩)
  | .score .fourth => (⟨10207182620298164399416, 0⟩, ⟨10207188217474198858810, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4188992446430634643120, 0⟩, ⟨4188994743492321681700, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0010_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0010 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0010_first hr
  · exact w150D7Samples0010_second hr
  · exact w150D7Samples0010_third hr
  · exact w150D7Samples0010_fourth hr
  · exact w150D7Samples0010_fifth hr

theorem w150D7Charge0010_checked :
    blockCheck w150D7Packet0010 w150D7Samples0010 MeshSide.shared 20000000 w150D7Charge0010 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0010_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0010 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0010 b :=
  blockPrices_sound w150D7Charge0010_checked w150D7Charge0010_columns hb

theorem w150D7Charge0010_peak :
    packetPeaks w150D7Packet0010 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0010_checked w150D7Charge0010_columns (by decide)

def w150D7Charge0011 : Component → Lanes × Lanes
  | .rough => (⟨474339612401800000000, 0⟩, ⟨474339711488980000000, 0⟩)
  | .score .first => (⟨0, 9222347176544007442378⟩, ⟨0, 9222345249982723820484⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 14115801093989184000000⟩, ⟨0, 14115798145154688000000⟩)
  | .residual .second => (⟨14115798145154688000000, 0⟩, ⟨14115801093989184000000, 0⟩)
  | .score .third => (⟨0, 5481848567491941042368⟩, ⟨0, 5481847422296920666240⟩)
  | .residual .third => (⟨5481847422296920666240, 0⟩, ⟨5481848567491941042368, 0⟩)
  | .score .fourth => (⟨19178986755939416750484, 0⟩, ⟨19178990762365970285330, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨7213484853618760625448, 0⟩, ⟨7213486360534221127076, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0011_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0011 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0011_first hr
  · exact w150D7Samples0011_second hr
  · exact w150D7Samples0011_third hr
  · exact w150D7Samples0011_fourth hr
  · exact w150D7Samples0011_fifth hr

theorem w150D7Charge0011_checked :
    blockCheck w150D7Packet0011 w150D7Samples0011 MeshSide.shared 20000000 w150D7Charge0011 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0011_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0011 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0011 b :=
  blockPrices_sound w150D7Charge0011_checked w150D7Charge0011_columns hb

theorem w150D7Charge0011_peak :
    packetPeaks w150D7Packet0011 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0011_checked w150D7Charge0011_columns (by decide)

def w150D7Charge0012 : Component → Lanes × Lanes
  | .rough => (⟨474374157585640000000, 0⟩, ⟨474374253539000000000, 0⟩)
  | .score .first => (⟨0, 9183591880916422251916⟩, ⟨0, 9183590048419424396836⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 14040660689544192000000⟩, ⟨0, 14040657897981696000000⟩)
  | .residual .second => (⟨14040657897981696000000, 0⟩, ⟨14040660689544192000000, 0⟩)
  | .score .third => (⟨0, 5439443760656286555840⟩, ⟨0, 5439442687651391827904⟩)
  | .residual .third => (⟨5439442687651391827904, 0⟩, ⟨5439443760656286555840, 0⟩)
  | .score .fourth => (⟨19159225667961082877012, 0⟩, ⟨19159229529896375862236, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨7177840442635190189672, 0⟩, ⟨7177841871495621592952, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0012_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0012 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0012_first hr
  · exact w150D7Samples0012_second hr
  · exact w150D7Samples0012_third hr
  · exact w150D7Samples0012_fourth hr
  · exact w150D7Samples0012_fifth hr

theorem w150D7Charge0012_checked :
    blockCheck w150D7Packet0012 w150D7Samples0012 MeshSide.shared 20000000 w150D7Charge0012 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0012_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0012 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0012 b :=
  blockPrices_sound w150D7Charge0012_checked w150D7Charge0012_columns hb

theorem w150D7Charge0012_peak :
    packetPeaks w150D7Packet0012 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0012_checked w150D7Charge0012_columns (by decide)

def w150D7Charge0013 : Component → Lanes × Lanes
  | .rough => (⟨1111521423267960000000, 0⟩, ⟨1111521695859740000000, 0⟩)
  | .score .first => (⟨0, 18888610368897587414588⟩, ⟨0, 18888605736480418583260⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 27818721150198480000000⟩, ⟨0, 27818714327615616000000⟩)
  | .residual .second => (⟨27818714327615616000000, 0⟩, ⟨27818721150198480000000, 0⟩)
  | .score .third => (⟨0, 9890322352829726524744⟩, ⟨0, 9890319927158781412096⟩)
  | .residual .third => (⟨9890319927158781412096, 0⟩, ⟨9890322352829726524744, 0⟩)
  | .score .fourth => (⟨43481377302530938096844, 0⟩, ⟨43481387966066069854744, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨14406116220523641084440, 0⟩, ⟨14406119753634625443016, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0013_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0013 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0013_first hr
  · exact w150D7Samples0013_second hr
  · exact w150D7Samples0013_third hr
  · exact w150D7Samples0013_fourth hr
  · exact w150D7Samples0013_fifth hr

theorem w150D7Charge0013_checked :
    blockCheck w150D7Packet0013 w150D7Samples0013 MeshSide.shared 20000000 w150D7Charge0013 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0013_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0013 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0013 b :=
  blockPrices_sound w150D7Charge0013_checked w150D7Charge0013_columns hb

theorem w150D7Charge0013_peak :
    packetPeaks w150D7Packet0013 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0013_checked w150D7Charge0013_columns (by decide)

def w150D7Charge0014 : Component → Lanes × Lanes
  | .rough => (⟨398138613133980000000, 0⟩, ⟨398138920542040000000, 0⟩)
  | .score .first => (⟨0, 7707732986327808383352⟩, ⟨0, 7707726875806962816418⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 11784245402423328000000⟩, ⟨0, 11784235995941664000000⟩)
  | .residual .second => (⟨11784235995941664000000, 0⟩, ⟨11784245402423328000000, 0⟩)
  | .score .third => (⟨0, 4565297082147546187984⟩, ⟨0, 4565293384297444937968⟩)
  | .residual .third => (⟨4565293384297444937968, 0⟩, ⟨4565297082147546187984, 0⟩)
  | .score .fourth => (⟨16080197251847137089170, 0⟩, ⟨16080209753056182065808, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨6024315718742730027956, 0⟩, ⟨6024320516321103780624, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0014_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0014 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0014_first hr
  · exact w150D7Samples0014_second hr
  · exact w150D7Samples0014_third hr
  · exact w150D7Samples0014_fourth hr
  · exact w150D7Samples0014_fifth hr

theorem w150D7Charge0014_checked :
    blockCheck w150D7Packet0014 w150D7Samples0014 MeshSide.shared 20000000 w150D7Charge0014 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0014_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0014 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0014 b :=
  blockPrices_sound w150D7Charge0014_checked w150D7Charge0014_columns hb

theorem w150D7Charge0014_peak :
    packetPeaks w150D7Packet0014 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0014_checked w150D7Charge0014_columns (by decide)

def w150D7Charge0015 : Component → Lanes × Lanes
  | .rough => (⟨620606483111760000000, 0⟩, ⟨620606619576060000000, 0⟩)
  | .score .first => (⟨0, 11261951393819775260730⟩, ⟨0, 11261948951713821540270⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 16914930947022816000000⟩, ⟨0, 16914927293825616000000⟩)
  | .residual .second => (⟨16914927293825616000000, 0⟩, ⟨16914930947022816000000, 0⟩)
  | .score .third => (⟨0, 6299153343717689445456⟩, ⟨0, 6299151995809556654376⟩)
  | .residual .third => (⟨6299151995809556654376, 0⟩, ⟨6299153343717689445456, 0⟩)
  | .score .fourth => (⟨24661442601336108439074, 0⟩, ⟨24661448005716915276954, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨8700073326549341923260, 0⟩, ⟨8700075208158960298980, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0015_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0015 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0015_first hr
  · exact w150D7Samples0015_second hr
  · exact w150D7Samples0015_third hr
  · exact w150D7Samples0015_fourth hr
  · exact w150D7Samples0015_fifth hr

theorem w150D7Charge0015_checked :
    blockCheck w150D7Packet0015 w150D7Samples0015 MeshSide.shared 20000000 w150D7Charge0015 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0015_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0015 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0015 b :=
  blockPrices_sound w150D7Charge0015_checked w150D7Charge0015_columns hb

theorem w150D7Charge0015_peak :
    packetPeaks w150D7Packet0015 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0015_checked w150D7Charge0015_columns (by decide)

def w150D7Charge0016 : Component → Lanes × Lanes
  | .rough => (⟨1111312189718200000000, 0⟩, ⟨1111312537213840000000, 0⟩)
  | .score .first => (⟨0, 18845420943283583902776⟩, ⟨0, 18845415036312589952448⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 27736915826599296000000⟩, ⟨0, 27736907126112096000000⟩)
  | .residual .second => (⟨27736907126112096000000, 0⟩, ⟨27736915826599296000000, 0⟩)
  | .score .third => (⟨0, 9845431206420345365824⟩, ⟨0, 9845428112433682998640⟩)
  | .residual .third => (⟨9845428112433682998640, 0⟩, ⟨9845431206420345365824, 0⟩)
  | .score .fourth => (⟨43451922729675075846888, 0⟩, ⟨43451936324258979703032, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨14367043602757345354656, 0⟩, ⟨14367048108214945624752, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0016_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0016 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0016_first hr
  · exact w150D7Samples0016_second hr
  · exact w150D7Samples0016_third hr
  · exact w150D7Samples0016_fourth hr
  · exact w150D7Samples0016_fifth hr

theorem w150D7Charge0016_checked :
    blockCheck w150D7Packet0016 w150D7Samples0016 MeshSide.shared 20000000 w150D7Charge0016 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0016_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0016 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0016 b :=
  blockPrices_sound w150D7Charge0016_checked w150D7Charge0016_columns hb

theorem w150D7Charge0016_peak :
    packetPeaks w150D7Packet0016 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0016_checked w150D7Charge0016_columns (by decide)

def w150D7ChargePage001 : Component → Lanes × Lanes
  | .rough => (⟨6973337121233700000000, 0⟩, ⟨6973339271228880000000, 0⟩)
  | .score .first => (⟨0, 130413823455161278792564⟩, ⟨0, 130413782375775265425682⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 197539752794775456000000⟩, ⟨0, 197539690208003904000000⟩)
  | .residual .second => (⟨197539690208003904000000, 0⟩, ⟨197539752794775456000000, 0⟩)
  | .score .third => (⟨0, 74981757767389165184848⟩, ⟨0, 74981733704043991048000⟩)
  | .residual .third => (⟨74981733704043991048000, 0⟩, ⟨74981757767389165184848, 0⟩)
  | .score .fourth => (⟨279181257267350369484602, 0⟩, ⟨279181343810777030337596, 0⟩)
  | .residual .fourth => (⟨62251612645308838604, 0⟩, ⟨62251635229803611804, 0⟩)
  | .score .fifth => (⟨101307936676781604454004, 0⟩, ⟨101307968710427866001768, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D7ChargePage001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D7Page001.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7ChargePage001 b := by
  have h1 := w150D7Charge0001_price hb
  have h2 := w150D7Charge0002_price hb
  have h3 := w150D7Charge0003_price hb
  have h4 := w150D7Charge0004_price hb
  have h5 := w150D7Charge0005_price hb
  have h6 := w150D7Charge0006_price hb
  have h7 := w150D7Charge0007_price hb
  have h8 := w150D7Charge0008_price hb
  have h9 := w150D7Charge0009_price hb
  have h10 := w150D7Charge0010_price hb
  have h11 := w150D7Charge0011_price hb
  have h12 := w150D7Charge0012_price hb
  have h13 := w150D7Charge0013_price hb
  have h14 := w150D7Charge0014_price hb
  have h15 := w150D7Charge0015_price hb
  have h16 := w150D7Charge0016_price hb
  simp only [w150D7Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D7ChargePage001_peak :
    packetPeaks (w150D7Page001.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D7Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D7Charge0001_peak, w150D7Charge0002_peak, w150D7Charge0003_peak, w150D7Charge0004_peak, w150D7Charge0005_peak, w150D7Charge0006_peak, w150D7Charge0007_peak, w150D7Charge0008_peak, w150D7Charge0009_peak, w150D7Charge0010_peak, w150D7Charge0011_peak, w150D7Charge0012_peak, w150D7Charge0013_peak, w150D7Charge0014_peak, w150D7Charge0015_peak, w150D7Charge0016_peak]


end Goldbach.DS7.Finite
