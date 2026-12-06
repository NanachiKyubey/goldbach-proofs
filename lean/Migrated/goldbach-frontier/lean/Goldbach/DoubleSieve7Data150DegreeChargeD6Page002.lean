import Goldbach.DoubleSieve7Data150DegreeD6Page002
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0004
import Goldbach.DoubleSieve7Data150SamplesD6Part0005
import Goldbach.DoubleSieve7Data150SamplesD6Part0006
import Goldbach.DoubleSieve7Data150SamplesD6Part0007

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0017 : Component → Lanes × Lanes
  | .rough => (⟨92808120713454320000000, 0⟩, ⟨92808144067751960000000, 0⟩)
  | .score .first => (⟨0, 797436594936774826357892⟩, ⟨0, 797436394269346614605864⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1113697728813023520000000⟩, ⟨0, 1113697448561451840000000⟩)
  | .residual .second => (⟨1113697448561451840000000, 0⟩, ⟨1113697728813023520000000, 0⟩)
  | .score .third => (⟨0, 429059651012216459965524⟩, ⟨0, 429059543043385753268808⟩)
  | .residual .third => (⟨429059543043385753268808, 0⟩, ⟨429059651012216459965524, 0⟩)
  | .score .fourth => (⟨383607322772695780774728, 0⟩, ⟨383607419303899344067284, 0⟩)
  | .residual .fourth => (⟨730090125788756059225272, 0⟩, ⟨730090309509124175932716, 0⟩)
  | .score .fifth => (⟨470643938479282160249728, 0⟩, ⟨470644056912437979054784, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0017_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0017 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0017_first hr
  · exact w150D6Samples0017_second hr
  · exact w150D6Samples0017_third hr
  · exact w150D6Samples0017_fourth hr
  · exact w150D6Samples0017_fifth hr

theorem w150D6Charge0017_checked :
    blockCheck w150D6Packet0017 w150D6Samples0017 MeshSide.shared 20000000 w150D6Charge0017 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0017_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0017 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0017 b :=
  blockPrices_sound w150D6Charge0017_checked w150D6Charge0017_columns hb

theorem w150D6Charge0017_peak :
    packetPeaks w150D6Packet0017 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0017_checked w150D6Charge0017_columns (by decide)

def w150D6Charge0018 : Component → Lanes × Lanes
  | .rough => (⟨54018387973325080000000, 0⟩, ⟨54018397478903820000000, 0⟩)
  | .score .first => (⟨0, 485334790562428082919546⟩, ⟨0, 485334705158412372267124⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 648220769746845840000000⟩, ⟨0, 648220655679900960000000⟩)
  | .residual .second => (⟨648220655679900960000000, 0⟩, ⟨648220769746845840000000, 0⟩)
  | .score .third => (⟨0, 270923303522520690337890⟩, ⟨0, 270923255848340886318660⟩)
  | .residual .third => (⟨270923255848340886318660, 0⟩, ⟨270923303522520690337890, 0⟩)
  | .score .fourth => (⟨158454190140897443517040, 0⟩, ⟨158454218023972773551160, 0⟩)
  | .residual .fourth => (⟨489766465539003516482960, 0⟩, ⟨489766551722873066448840, 0⟩)
  | .score .fifth => (⟨287383409519405867413272, 0⟩, ⟨287383460090067641054988, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0018_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0018 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0018_first hr
  · exact w150D6Samples0018_second hr
  · exact w150D6Samples0018_third hr
  · exact w150D6Samples0018_fourth hr
  · exact w150D6Samples0018_fifth hr

theorem w150D6Charge0018_checked :
    blockCheck w150D6Packet0018 w150D6Samples0018 MeshSide.shared 20000000 w150D6Charge0018 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0018_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0018 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0018 b :=
  blockPrices_sound w150D6Charge0018_checked w150D6Charge0018_columns hb

theorem w150D6Charge0018_peak :
    packetPeaks w150D6Packet0018 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0018_checked w150D6Charge0018_columns (by decide)

def w150D6Charge0019 : Component → Lanes × Lanes
  | .rough => (⟨114768587339578020000000, 0⟩, ⟨114768619650586880000000, 0⟩)
  | .score .first => (⟨0, 1031152469915641788961664⟩, ⟨0, 1031152179613495671925806⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1377223435807042560000000⟩, ⟨0, 1377223048074936240000000⟩)
  | .residual .second => (⟨1377223048074936240000000, 0⟩, ⟨1377223435807042560000000, 0⟩)
  | .score .third => (⟨0, 572077991313294268961664⟩, ⟨0, 572077830255183591925806⟩)
  | .residual .third => (⟨572077830255183591925806, 0⟩, ⟨572077991313294268961664, 0⟩)
  | .score .fourth => (⟨351957532935827268044826, 0⟩, ⟨351957632023070813052544, 0⟩)
  | .residual .fourth => (⟨1025265515139108971955174, 0⟩, ⟨1025265803783971746947456, 0⟩)
  | .score .fifth => (⟨612970532105223076046520, 0⟩, ⟨612970704675930382650880, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0019_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0019 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0019_first hr
  · exact w150D6Samples0019_second hr
  · exact w150D6Samples0019_third hr
  · exact w150D6Samples0019_fourth hr
  · exact w150D6Samples0019_fifth hr

theorem w150D6Charge0019_checked :
    blockCheck w150D6Packet0019 w150D6Samples0019 MeshSide.shared 20000000 w150D6Charge0019 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0019_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0019 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0019 b :=
  blockPrices_sound w150D6Charge0019_checked w150D6Charge0019_columns hb

theorem w150D6Charge0019_peak :
    packetPeaks w150D6Packet0019 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0019_checked w150D6Charge0019_columns (by decide)

def w150D6Charge0020 : Component → Lanes × Lanes
  | .rough => (⟨107514080259676600000000, 0⟩, ⟨107514116517690040000000, 0⟩)
  | .score .first => (⟨0, 965973513801403242491812⟩, ⟨0, 965973188036919651794980⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1290169398212280480000000⟩, ⟨0, 1290168963116119200000000⟩)
  | .residual .second => (⟨1290168963116119200000000, 0⟩, ⟨1290169398212280480000000, 0⟩)
  | .score .third => (⟨0, 532608924376686974113044⟩, ⟨0, 532608744759887210554260⟩)
  | .residual .third => (⟨532608744759887210554260, 0⟩, ⟨532608924376686974113044, 0⟩)
  | .score .fourth => (⟨344045551395734314512360, 0⟩, ⟨344045667421544109374184, 0⟩)
  | .residual .fourth => (⟨946123411720384885487640, 0⟩, ⟨946123730790736370625816, 0⟩)
  | .score .fifth => (⟨576463469312608646502760, 0⟩, ⟨576463663718961447203944, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0020_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0020 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0020_first hr
  · exact w150D6Samples0020_second hr
  · exact w150D6Samples0020_third hr
  · exact w150D6Samples0020_fourth hr
  · exact w150D6Samples0020_fifth hr

theorem w150D6Charge0020_checked :
    blockCheck w150D6Packet0020 w150D6Samples0020 MeshSide.shared 20000000 w150D6Charge0020 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0020_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0020 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0020 b :=
  blockPrices_sound w150D6Charge0020_checked w150D6Charge0020_columns hb

theorem w150D6Charge0020_peak :
    packetPeaks w150D6Packet0020 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0020_checked w150D6Charge0020_columns (by decide)

def w150D6Charge0021 : Component → Lanes × Lanes
  | .rough => (⟨75530300824805220000000, 0⟩, ⟨75530314439895600000000, 0⟩)
  | .score .first => (⟨0, 678611196382069137640680⟩, ⟨0, 678611074055651723157966⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 906363773278747200000000⟩, ⟨0, 906363609897662640000000⟩)
  | .residual .second => (⟨906363609897662640000000, 0⟩, ⟨906363773278747200000000, 0⟩)
  | .score .third => (⟨0, 376489938622486737640680⟩, ⟨0, 376489870756430843157966⟩)
  | .residual .third => (⟨376489870756430843157966, 0⟩, ⟨376489938622486737640680, 0⟩)
  | .score .fourth => (⟨231626605819796496264186, 0⟩, ⟨231626647572803411516280, 0⟩)
  | .residual .fourth => (⟨674737004077866143735814, 0⟩, ⟨674737125705943788483720, 0⟩)
  | .score .fifth => (⟨403401747463023644433720, 0⟩, ⟨403401820180213847325600, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0021_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0021 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0021_first hr
  · exact w150D6Samples0021_second hr
  · exact w150D6Samples0021_third hr
  · exact w150D6Samples0021_fourth hr
  · exact w150D6Samples0021_fifth hr

theorem w150D6Charge0021_checked :
    blockCheck w150D6Packet0021 w150D6Samples0021 MeshSide.shared 20000000 w150D6Charge0021 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0021_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0021 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0021 b :=
  blockPrices_sound w150D6Charge0021_checked w150D6Charge0021_columns hb

theorem w150D6Charge0021_peak :
    packetPeaks w150D6Packet0021 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0021_checked w150D6Charge0021_columns (by decide)

def w150D6Charge0022 : Component → Lanes × Lanes
  | .rough => (⟨10013004150660460000000, 0⟩, ⟨10013008569526120000000, 0⟩)
  | .score .first => (⟨0, 93891259418528564406748⟩, ⟨0, 93891217983143870800834⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 120156102834313440000000⟩, ⟨0, 120156049807925520000000⟩)
  | .residual .second => (⟨120156049807925520000000, 0⟩, ⟨120156102834313440000000, 0⟩)
  | .score .third => (⟨0, 53839225140424084406748⟩, ⟨0, 53839201380502030800834⟩)
  | .residual .third => (⟨53839201380502030800834, 0⟩, ⟨53839225140424084406748, 0⟩)
  | .score .fourth => (⟨18690988476119171792844, 0⟩, ⟨18690996724689319756968, 0⟩)
  | .residual .fourth => (⟨101465061331806348207156, 0⟩, ⟨101465106109624120243032, 0⟩)
  | .score .fifth => (⟨55971481628689741484340, 0⟩, ⟨55971506329614098139480, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0022_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0022 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0022_first hr
  · exact w150D6Samples0022_second hr
  · exact w150D6Samples0022_third hr
  · exact w150D6Samples0022_fourth hr
  · exact w150D6Samples0022_fifth hr

theorem w150D6Charge0022_checked :
    blockCheck w150D6Packet0022 w150D6Samples0022 MeshSide.shared 20000000 w150D6Charge0022 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0022_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0022 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0022 b :=
  blockPrices_sound w150D6Charge0022_checked w150D6Charge0022_columns hb

theorem w150D6Charge0022_peak :
    packetPeaks w150D6Packet0022 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0022_checked w150D6Charge0022_columns (by decide)

def w150D6Charge0023 : Component → Lanes × Lanes
  | .rough => (⟨53438895489435120000000, 0⟩, ⟨53438936113941360000000, 0⟩)
  | .score .first => (⟨0, 501093050993134317547944⟩, ⟨0, 501092670060068331967848⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 641267233367296320000000⟩, ⟨0, 641266745873221440000000⟩)
  | .residual .second => (⟨641266745873221440000000, 0⟩, ⟨641267233367296320000000, 0⟩)
  | .score .third => (⟨0, 285693033224291793053832⟩, ⟨0, 285692816039234324873544⟩)
  | .residual .third => (⟨285692816039234324873544, 0⟩, ⟨285693033224291793053832, 0⟩)
  | .score .fourth => (⟨106878042141679040345064, 0⟩, ⟨106878123390882455524392, 0⟩)
  | .residual .fourth => (⟨534388703731542399654936, 0⟩, ⟨534389109976413864475608, 0⟩)
  | .score .fifth => (⟨299829696424806410880192, 0⟩, ⟨299829924356788570858176, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0023_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0023 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0023_first hr
  · exact w150D6Samples0023_second hr
  · exact w150D6Samples0023_third hr
  · exact w150D6Samples0023_fourth hr
  · exact w150D6Samples0023_fifth hr

theorem w150D6Charge0023_checked :
    blockCheck w150D6Packet0023 w150D6Samples0023 MeshSide.shared 20000000 w150D6Charge0023 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0023_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0023 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0023 b :=
  blockPrices_sound w150D6Charge0023_checked w150D6Charge0023_columns hb

theorem w150D6Charge0023_peak :
    packetPeaks w150D6Packet0023 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0023_checked w150D6Charge0023_columns (by decide)

def w150D6Charge0024 : Component → Lanes × Lanes
  | .rough => (⟨109840264857572700000000, 0⟩, ⟨109840342208474840000000, 0⟩)
  | .score .first => (⟨0, 1029964969400195343644036⟩, ⟨0, 1029964244086362976908330⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1318084106501698080000000⟩, ⟨0, 1318083178290872400000000⟩)
  | .residual .second => (⟨1318083178290872400000000, 0⟩, ⟨1318084106501698080000000, 0⟩)
  | .score .third => (⟨0, 583844201651333975550180⟩, ⟨0, 583843790501160925066650⟩)
  | .residual .third => (⟨583843790501160925066650, 0⟩, ⟨583844201651333975550180, 0⟩)
  | .score .fourth => (⟨234326410950724428672600, 0⟩, ⟨234326575966343298215920, 0⟩)
  | .residual .fourth => (⟨1083756767340147971327400, 0⟩, ⟨1083757530535354781784080, 0⟩)
  | .score .fifth => (⟨618568109679830213309340, 0⟩, ⟨618568545283307506551128, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0024_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0024 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0024_first hr
  · exact w150D6Samples0024_second hr
  · exact w150D6Samples0024_third hr
  · exact w150D6Samples0024_fourth hr
  · exact w150D6Samples0024_fifth hr

theorem w150D6Charge0024_checked :
    blockCheck w150D6Packet0024 w150D6Samples0024 MeshSide.shared 20000000 w150D6Charge0024 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0024_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0024 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0024 b :=
  blockPrices_sound w150D6Charge0024_checked w150D6Charge0024_columns hb

theorem w150D6Charge0024_peak :
    packetPeaks w150D6Packet0024 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0024_checked w150D6Charge0024_columns (by decide)

def w150D6Charge0025 : Component → Lanes × Lanes
  | .rough => (⟨37374382327895600000000, 0⟩, ⟨37374394134957100000000, 0⟩)
  | .score .first => (⟨0, 350456999109675596293090⟩, ⟨0, 350456888395711199927240⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 448492729619485200000000⟩, ⟨0, 448492587934747200000000⟩)
  | .residual .second => (⟨448492587934747200000000, 0⟩, ⟨448492729619485200000000, 0⟩)
  | .score .third => (⟨0, 199809442361829874291770⟩, ⟨0, 199809379239405314631720⟩)
  | .residual .third => (⟨199809379239405314631720, 0⟩, ⟨199809442361829874291770, 0⟩)
  | .score .fourth => (⟨74748940315388141109320, 0⟩, ⟨74748963929566634298370, 0⟩)
  | .residual .fourth => (⟨373743647619359058890680, 0⟩, ⟨373743765689918565701630, 0⟩)
  | .score .fifth => (⟨209696506726135567552960, 0⟩, ⟨209696572972034416901360, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0025_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0025 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0025_first hr
  · exact w150D6Samples0025_second hr
  · exact w150D6Samples0025_third hr
  · exact w150D6Samples0025_fourth hr
  · exact w150D6Samples0025_fifth hr

theorem w150D6Charge0025_checked :
    blockCheck w150D6Packet0025 w150D6Samples0025 MeshSide.shared 20000000 w150D6Charge0025 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0025_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0025 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0025 b :=
  blockPrices_sound w150D6Charge0025_checked w150D6Charge0025_columns hb

theorem w150D6Charge0025_peak :
    packetPeaks w150D6Packet0025 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0025_checked w150D6Charge0025_columns (by decide)

def w150D6Charge0026 : Component → Lanes × Lanes
  | .rough => (⟨58852394398789460000000, 0⟩, ⟨58852469078083900000000, 0⟩)
  | .score .first => (⟨0, 551855359282172200450810⟩, ⟨0, 551854659019812613699934⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 706229628937006800000000⟩, ⟨0, 706228732785473520000000⟩)
  | .residual .second => (⟨706228732785473520000000, 0⟩, ⟨706229628937006800000000, 0⟩)
  | .score .third => (⟨0, 311012952795164463043170⟩, ⟨0, 311012558143449075742038⟩)
  | .residual .third => (⟨311012558143449075742038, 0⟩, ⟨311012952795164463043170, 0⟩)
  | .score .fourth => (⟨133399033320016823724498, 0⟩, ⟨133399202593430235122070, 0⟩)
  | .residual .fourth => (⟨572829699465456696275502, 0⟩, ⟨572830426343576564877930, 0⟩)
  | .score .fifth => (⟨332654143152335528104728, 0⟩, ⟨332654565265606482296520, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0026_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0026 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0026_first hr
  · exact w150D6Samples0026_second hr
  · exact w150D6Samples0026_third hr
  · exact w150D6Samples0026_fourth hr
  · exact w150D6Samples0026_fifth hr

theorem w150D6Charge0026_checked :
    blockCheck w150D6Packet0026 w150D6Samples0026 MeshSide.shared 20000000 w150D6Charge0026 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0026_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0026 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0026 b :=
  blockPrices_sound w150D6Charge0026_checked w150D6Charge0026_columns hb

theorem w150D6Charge0026_peak :
    packetPeaks w150D6Packet0026 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0026_checked w150D6Charge0026_columns (by decide)

def w150D6Charge0027 : Component → Lanes × Lanes
  | .rough => (⟨335525733006160000000, 0⟩, ⟨335525861845960000000, 0⟩)
  | .score .first => (⟨0, 3277831160713647963580⟩, ⟨0, 3277829902047299990680⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4026310342151520000000⟩, ⟨0, 4026308796073920000000⟩)
  | .residual .second => (⟨4026308796073920000000, 0⟩, ⟨4026310342151520000000, 0⟩)
  | .score .third => (⟨0, 1925403850981497251148⟩, ⟨0, 1925403111638646852408⟩)
  | .residual .third => (⟨1925403111638646852408, 0⟩, ⟨1925403850981497251148, 0⟩)
  | .score .fourth => (⟨268422196928446429568, 0⟩, ⟨268422300000904860608, 0⟩)
  | .residual .fourth => (⟨3757886599145473570432, 0⟩, ⟨3757888042150615139392, 0⟩)
  | .score .fifth => (⟨1966064904827917272336, 0⟩, ⟨1966065659784644005416, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0027_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0027 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0027_first hr
  · exact w150D6Samples0027_second hr
  · exact w150D6Samples0027_third hr
  · exact w150D6Samples0027_fourth hr
  · exact w150D6Samples0027_fifth hr

theorem w150D6Charge0027_checked :
    blockCheck w150D6Packet0027 w150D6Samples0027 MeshSide.shared 20000000 w150D6Charge0027 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0027_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0027 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0027 b :=
  blockPrices_sound w150D6Charge0027_checked w150D6Charge0027_columns hb

theorem w150D6Charge0027_peak :
    packetPeaks w150D6Packet0027 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0027_checked w150D6Charge0027_columns (by decide)

def w150D6Charge0028 : Component → Lanes × Lanes
  | .rough => (⟨5078548488160540000000, 0⟩, ⟨5078548911448060000000, 0⟩)
  | .score .first => (⟨0, 49613540314204744158130⟩, ⟨0, 49613536179009277067170⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 60942586937376720000000⟩, ⟨0, 60942581857926480000000⟩)
  | .residual .second => (⟨60942581857926480000000, 0⟩, ⟨60942586937376720000000, 0⟩)
  | .score .third => (⟨0, 28986818894080248862626⟩, ⟨0, 28986816478083298492434⟩)
  | .residual .third => (⟨28986816478083298492434, 0⟩, ⟨28986818894080248862626, 0⟩)
  | .score .fourth => (⟨4740002796697630898574, 0⟩, ⟨4740003191768000569086, 0⟩)
  | .residual .fourth => (⟨56202579061228849101426, 0⟩, ⟨56202583745608719430914, 0⟩)
  | .score .fifth => (⟨29864288593722525409688, 0⟩, ⟨29864291082855135814232, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0028_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0028 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0028_first hr
  · exact w150D6Samples0028_second hr
  · exact w150D6Samples0028_third hr
  · exact w150D6Samples0028_fourth hr
  · exact w150D6Samples0028_fifth hr

theorem w150D6Charge0028_checked :
    blockCheck w150D6Packet0028 w150D6Samples0028 MeshSide.shared 20000000 w150D6Charge0028 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0028_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0028 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0028 b :=
  blockPrices_sound w150D6Charge0028_checked w150D6Charge0028_columns hb

theorem w150D6Charge0028_peak :
    packetPeaks w150D6Packet0028 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0028_checked w150D6Charge0028_columns (by decide)

def w150D6Charge0029 : Component → Lanes × Lanes
  | .rough => (⟨19966153044492040000000, 0⟩, ⟨19966157034556500000000, 0⟩)
  | .score .first => (⟨0, 195054090100564086555750⟩, ⟨0, 195054051120684716635420⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 239593884414678000000000⟩, ⟨0, 239593836533904480000000⟩)
  | .residual .second => (⟨239593836533904480000000, 0⟩, ⟨239593884414678000000000, 0⟩)
  | .score .third => (⟨0, 113346433925255058976350⟩, ⟨0, 113346411273946803203916⟩)
  | .residual .third => (⟨113346411273946803203916, 0⟩, ⟨113346433925255058976350, 0⟩)
  | .score .fourth => (⟨21297324420582586595656, 0⟩, ⟨21297328676670230234100, 0⟩)
  | .residual .fourth => (⟨218296512113321893404344, 0⟩, ⟨218296555738007769765900, 0⟩)
  | .score .fifth => (⟨117826254968230266753592, 0⟩, ⟨117826278514796866538700, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0029_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0029 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0029_first hr
  · exact w150D6Samples0029_second hr
  · exact w150D6Samples0029_third hr
  · exact w150D6Samples0029_fourth hr
  · exact w150D6Samples0029_fifth hr

theorem w150D6Charge0029_checked :
    blockCheck w150D6Packet0029 w150D6Samples0029 MeshSide.shared 20000000 w150D6Charge0029 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0029_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0029 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0029 b :=
  blockPrices_sound w150D6Charge0029_checked w150D6Charge0029_columns hb

theorem w150D6Charge0029_peak :
    packetPeaks w150D6Packet0029 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0029_checked w150D6Charge0029_columns (by decide)

def w150D6Charge0030 : Component → Lanes × Lanes
  | .rough => (⟨3703699482750640000000, 0⟩, ⟨3703701025306280000000, 0⟩)
  | .score .first => (⟨0, 36182327537808508948940⟩, ⟨0, 36182312468219189935720⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 44444412303675360000000⟩, ⟨0, 44444393793007680000000⟩)
  | .residual .second => (⟨44444393793007680000000, 0⟩, ⟨44444412303675360000000, 0⟩)
  | .score .third => (⟨0, 21139603601407680967788⟩, ⟨0, 21139594796967327951144⟩)
  | .residual .third => (⟨21139594796967327951144, 0⟩, ⟨21139603601407680967788, 0⟩)
  | .score .fourth => (⟨3456803838201465111384, 0⟩, ⟨3456805277927415293268, 0⟩)
  | .residual .fourth => (⟨40987589954806214888616, 0⟩, ⟨40987607025747944706732, 0⟩)
  | .score .fifth => (⟨21779520363966931805408, 0⟩, ⟨21779529434930202556816, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0030_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0030 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0030_first hr
  · exact w150D6Samples0030_second hr
  · exact w150D6Samples0030_third hr
  · exact w150D6Samples0030_fourth hr
  · exact w150D6Samples0030_fifth hr

theorem w150D6Charge0030_checked :
    blockCheck w150D6Packet0030 w150D6Samples0030 MeshSide.shared 20000000 w150D6Charge0030 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0030_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0030 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0030 b :=
  blockPrices_sound w150D6Charge0030_checked w150D6Charge0030_columns hb

theorem w150D6Charge0030_peak :
    packetPeaks w150D6Packet0030 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0030_checked w150D6Charge0030_columns (by decide)

def w150D6Charge0031 : Component → Lanes × Lanes
  | .rough => (⟨25704776956147800000000, 0⟩, ⟨25704781063739580000000, 0⟩)
  | .score .first => (⟨0, 251116059687612467691090⟩, ⟨0, 251116019559581031006900⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 308457372764874960000000⟩, ⟨0, 308457323473773600000000⟩)
  | .residual .second => (⟨308457323473773600000000, 0⟩, ⟨308457372764874960000000, 0⟩)
  | .score .third => (⟨0, 145133273234628484151346⟩, ⟨0, 145133250042513419455860⟩)
  | .residual .third => (⟨145133250042513419455860, 0⟩, ⟨145133273234628484151346, 0⟩)
  | .score .fourth => (⟨30845853159829053894660, 0⟩, ⟨30845858088958495576026, 0⟩)
  | .residual .fourth => (⟨277611470313944546105340, 0⟩, ⟨277611514675916464423974, 0⟩)
  | .score .fifth => (⟨152226835399006704090720, 0⟩, ⟨152226859724667994484592, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0031_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0031 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0031_first hr
  · exact w150D6Samples0031_second hr
  · exact w150D6Samples0031_third hr
  · exact w150D6Samples0031_fourth hr
  · exact w150D6Samples0031_fifth hr

theorem w150D6Charge0031_checked :
    blockCheck w150D6Packet0031 w150D6Samples0031 MeshSide.shared 20000000 w150D6Charge0031 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0031_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0031 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0031 b :=
  blockPrices_sound w150D6Charge0031_checked w150D6Charge0031_columns hb

theorem w150D6Charge0031_peak :
    packetPeaks w150D6Packet0031 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0031_checked w150D6Charge0031_columns (by decide)

def w150D6Charge0032 : Component → Lanes × Lanes
  | .rough => (⟨16899253828293520000000, 0⟩, ⟨16899261199458500000000, 0⟩)
  | .score .first => (⟨0, 165092862433522558976750⟩, ⟨0, 165092790422875960003960⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 202791134393502000000000⟩, ⟨0, 202791045939522240000000⟩)
  | .residual .second => (⟨202791045939522240000000, 0⟩, ⟨202791134393502000000000, 0⟩)
  | .score .third => (⟨0, 94895933897196666585750⟩, ⟨0, 94895892505234235126040⟩)
  | .residual .third => (⟨94895892505234235126040, 0⟩, ⟨94895933897196666585750, 0⟩)
  | .score .fourth => (⟨22532417300909225369760, 0⟩, ⟨22532427129163597473000, 0⟩)
  | .residual .fourth => (⟨180258628638613014630240, 0⟩, ⟨180258707264338402527000, 0⟩)
  | .score .fifth => (⟨100431336042587833216400, 0⟩, ⟨100431379849015895282500, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0032_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0032 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0032_first hr
  · exact w150D6Samples0032_second hr
  · exact w150D6Samples0032_third hr
  · exact w150D6Samples0032_fourth hr
  · exact w150D6Samples0032_fifth hr

theorem w150D6Charge0032_checked :
    blockCheck w150D6Packet0032 w150D6Samples0032 MeshSide.shared 20000000 w150D6Charge0032 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0032_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0032 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0032 b :=
  blockPrices_sound w150D6Charge0032_checked w150D6Charge0032_columns hb

theorem w150D6Charge0032_peak :
    packetPeaks w150D6Packet0032 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0032_checked w150D6Charge0032_columns (by decide)

def w150D6ChargePage002 : Component → Lanes × Lanes
  | .rough => (⟨785846375868043280000000, 0⟩, ⟨785846717356166500000000, 0⟩)
  | .score .first => (⟨0, 7186106915036449115008462⟩, ⟨0, 7186103760331342501695776⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9430160608273998000000000⟩, ⟨0, 9430156510416519360000000⟩)
  | .residual .second => (⟨9430156510416519360000000, 0⟩, ⟨9430160608273998000000000, 0⟩)
  | .score .third => (⟨0, 4020786131423798958159510⟩, ⟨0, 4020784358175363687422088⟩)
  | .residual .third => (⟨4020784358175363687422088, 0⟩, ⟨4020786131423798958159510, 0⟩)
  | .score .fourth => (⟨2120875441982027317057068, 0⟩, ⟨2120876291614691038485260, 0⟩)
  | .residual .fourth => (⟨7309281068434492042942932, 0⟩, ⟨7309284316659306961514740, 0⟩)
  | .score .fifth => (⟨4291677334763683034525704, 0⟩, ⟨4291679224051013110719116, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage002_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page002.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage002 b := by
  have h1 := w150D6Charge0017_price hb
  have h2 := w150D6Charge0018_price hb
  have h3 := w150D6Charge0019_price hb
  have h4 := w150D6Charge0020_price hb
  have h5 := w150D6Charge0021_price hb
  have h6 := w150D6Charge0022_price hb
  have h7 := w150D6Charge0023_price hb
  have h8 := w150D6Charge0024_price hb
  have h9 := w150D6Charge0025_price hb
  have h10 := w150D6Charge0026_price hb
  have h11 := w150D6Charge0027_price hb
  have h12 := w150D6Charge0028_price hb
  have h13 := w150D6Charge0029_price hb
  have h14 := w150D6Charge0030_price hb
  have h15 := w150D6Charge0031_price hb
  have h16 := w150D6Charge0032_price hb
  simp only [w150D6Page002, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage002_peak :
    packetPeaks (w150D6Page002.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page002, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0017_peak, w150D6Charge0018_peak, w150D6Charge0019_peak, w150D6Charge0020_peak, w150D6Charge0021_peak, w150D6Charge0022_peak, w150D6Charge0023_peak, w150D6Charge0024_peak, w150D6Charge0025_peak, w150D6Charge0026_peak, w150D6Charge0027_peak, w150D6Charge0028_peak, w150D6Charge0029_peak, w150D6Charge0030_peak, w150D6Charge0031_peak, w150D6Charge0032_peak]


end Goldbach.DS7.Finite
