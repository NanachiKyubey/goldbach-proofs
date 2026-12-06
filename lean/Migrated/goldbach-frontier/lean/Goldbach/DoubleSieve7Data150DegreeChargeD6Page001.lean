import Goldbach.DoubleSieve7Data150DegreeD6Page001
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0001
import Goldbach.DoubleSieve7Data150SamplesD6Part0002
import Goldbach.DoubleSieve7Data150SamplesD6Part0003
import Goldbach.DoubleSieve7Data150SamplesD6Part0004

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0001 : Component → Lanes × Lanes
  | .rough => (⟨144549326146354720000000, 0⟩, ⟨144549395280475920000000, 0⟩)
  | .score .first => (⟨0, 1136019053882865429472544⟩, ⟨0, 1136018505054783867980288⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1734592743365711040000000⟩, ⟨0, 1734591913756256640000000⟩)
  | .residual .second => (⟨1734591913756256640000000, 0⟩, ⟨1734592743365711040000000, 0⟩)
  | .score .third => (⟨0, 568067511998791459508552⟩, ⟨0, 568067235453899944256624⟩)
  | .residual .third => (⟨568067235453899944256624, 0⟩, ⟨568067511998791459508552, 0⟩)
  | .score .fourth => (⟨685414610254393655906928, 0⟩, ⟨685414928255527131512384, 0⟩)
  | .residual .fourth => (⟨1049177303501862984093072, 0⟩, ⟨1049177815110183908487616, 0⟩)
  | .score .fifth => (⟨642509502252364462868688, 0⟩, ⟨642509812918056016333464, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0001_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0001 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0001_first hr
  · exact w150D6Samples0001_second hr
  · exact w150D6Samples0001_third hr
  · exact w150D6Samples0001_fourth hr
  · exact w150D6Samples0001_fifth hr

theorem w150D6Charge0001_checked :
    blockCheck w150D6Packet0001 w150D6Samples0001 MeshSide.shared 20000000 w150D6Charge0001 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0001 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0001 b :=
  blockPrices_sound w150D6Charge0001_checked w150D6Charge0001_columns hb

theorem w150D6Charge0001_peak :
    packetPeaks w150D6Packet0001 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0001_checked w150D6Charge0001_columns (by decide)

def w150D6Charge0002 : Component → Lanes × Lanes
  | .rough => (⟨15673956460596540000000, 0⟩, ⟨15673971678169840000000, 0⟩)
  | .score .first => (⟨0, 128526655535234085751104⟩, ⟨0, 128526530751047807340624⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 188087660138038080000000⟩, ⟨0, 188087477527158480000000⟩)
  | .residual .second => (⟨188087477527158480000000, 0⟩, ⟨188087660138038080000000, 0⟩)
  | .score .third => (⟨0, 66313036554928830107112⟩, ⟨0, 66312972172810804100922⟩)
  | .residual .third => (⟨66312972172810804100922, 0⟩, ⟨66313036554928830107112, 0⟩)
  | .score .fourth => (⟨64785792764237748703254, 0⟩, ⟨64785855663643694282584, 0⟩)
  | .residual .fourth => (⟨123301684762920731296746, 0⟩, ⟨123301804474394385717416, 0⟩)
  | .score .fifth => (⟨72944118449891168966334, 0⟩, ⟨72944189270074452342264, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0002_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0002 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0002_first hr
  · exact w150D6Samples0002_second hr
  · exact w150D6Samples0002_third hr
  · exact w150D6Samples0002_fourth hr
  · exact w150D6Samples0002_fifth hr

theorem w150D6Charge0002_checked :
    blockCheck w150D6Packet0002 w150D6Samples0002 MeshSide.shared 20000000 w150D6Charge0002 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0002_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0002 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0002 b :=
  blockPrices_sound w150D6Charge0002_checked w150D6Charge0002_columns hb

theorem w150D6Charge0002_peak :
    packetPeaks w150D6Packet0002 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0002_checked w150D6Charge0002_columns (by decide)

def w150D6Charge0003 : Component → Lanes × Lanes
  | .rough => (⟨104737813508753900000000, 0⟩, ⟨104737859178097680000000, 0⟩)
  | .score .first => (⟨0, 913636976010142337888832⟩, ⟨0, 913636577632693391021360⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1256854310137172160000000⟩, ⟨0, 1256853762105046800000000⟩)
  | .residual .second => (⟨1256853762105046800000000, 0⟩, ⟨1256854310137172160000000, 0⟩)
  | .score .third => (⟨0, 491462786792199305704536⟩, ⟨0, 491462572497357486144530⟩)
  | .residual .third => (⟨491462572497357486144530, 0⟩, ⟨491462786792199305704536, 0⟩)
  | .score .fourth => (⟨335161725918925690401910, 0⟩, ⟨335161872061140904873992, 0⟩)
  | .residual .fourth => (⟨921692036186121109598090, 0⟩, ⟨921692438076031255126008, 0⟩)
  | .score .fifth => (⟨521003055842556155359110, 0⟩, ⟨521003283018080167186632, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0003_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0003 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0003_first hr
  · exact w150D6Samples0003_second hr
  · exact w150D6Samples0003_third hr
  · exact w150D6Samples0003_fourth hr
  · exact w150D6Samples0003_fifth hr

theorem w150D6Charge0003_checked :
    blockCheck w150D6Packet0003 w150D6Samples0003 MeshSide.shared 20000000 w150D6Charge0003 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0003_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0003 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0003 b :=
  blockPrices_sound w150D6Charge0003_checked w150D6Charge0003_columns hb

theorem w150D6Charge0003_peak :
    packetPeaks w150D6Packet0003 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0003_checked w150D6Charge0003_columns (by decide)

def w150D6Charge0004 : Component → Lanes × Lanes
  | .rough => (⟨82919848346064280000000, 0⟩, ⟨82919870979002500000000, 0⟩)
  | .score .first => (⟨0, 723316867147207477306000⟩, ⟨0, 723316669718222430136672⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 995038451748030000000000⟩, ⟨0, 995038180152771360000000⟩)
  | .residual .second => (⟨995038180152771360000000, 0⟩, ⟨995038451748030000000000, 0⟩)
  | .score .third => (⟨0, 389085963677134864081750⟩, ⟨0, 389085857476311416060356⟩)
  | .residual .third => (⟨389085857476311416060356, 0⟩, ⟨389085963677134864081750, 0⟩)
  | .score .fourth => (⟨265344086854359283843532, 0⟩, ⟨265344159279917755117250, 0⟩)
  | .residual .fourth => (⟨729694093298412076156468, 0⟩, ⟨729694292468112244882750, 0⟩)
  | .score .fifth => (⟨412472753927501746932972, 0⟩, ⟨412472866511768882987250, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0004_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0004 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0004_first hr
  · exact w150D6Samples0004_second hr
  · exact w150D6Samples0004_third hr
  · exact w150D6Samples0004_fourth hr
  · exact w150D6Samples0004_fifth hr

theorem w150D6Charge0004_checked :
    blockCheck w150D6Packet0004 w150D6Samples0004 MeshSide.shared 20000000 w150D6Charge0004 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0004_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0004 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0004 b :=
  blockPrices_sound w150D6Charge0004_checked w150D6Charge0004_columns hb

theorem w150D6Charge0004_peak :
    packetPeaks w150D6Packet0004 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0004_checked w150D6Charge0004_columns (by decide)

def w150D6Charge0005 : Component → Lanes × Lanes
  | .rough => (⟨45725308030261320000000, 0⟩, ⟨45725320592568600000000, 0⟩)
  | .score .first => (⟨0, 398865739295392725452640⟩, ⟨0, 398865629713351187892768⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 548703847110823200000000⟩, ⟨0, 548703696363135840000000⟩)
  | .residual .second => (⟨548703696363135840000000, 0⟩, ⟨548703847110823200000000, 0⟩)
  | .score .third => (⟨0, 214557502528081167401220⟩, ⟨0, 214557443581807176154764⟩)
  | .residual .third => (⟨214557443581807176154764, 0⟩, ⟨214557502528081167401220, 0⟩)
  | .score .fourth => (⟨146321301201461632803108, 0⟩, ⟨146321341400931608723340, 0⟩)
  | .residual .fourth => (⟨402382395161674207196892, 0⟩, ⟨402382505709891591276660, 0⟩)
  | .score .fifth => (⟨227453910054339745422468, 0⟩, ⟨227453972543714518996140, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0005_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0005 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0005_first hr
  · exact w150D6Samples0005_second hr
  · exact w150D6Samples0005_third hr
  · exact w150D6Samples0005_fourth hr
  · exact w150D6Samples0005_fifth hr

theorem w150D6Charge0005_checked :
    blockCheck w150D6Packet0005 w150D6Samples0005 MeshSide.shared 20000000 w150D6Charge0005 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0005_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0005 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0005 b :=
  blockPrices_sound w150D6Charge0005_checked w150D6Charge0005_columns hb

theorem w150D6Charge0005_peak :
    packetPeaks w150D6Packet0005 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0005_checked w150D6Charge0005_columns (by decide)

def w150D6Charge0006 : Component → Lanes × Lanes
  | .rough => (⟨80967200147317740000000, 0⟩, ⟨80967290386693640000000, 0⟩)
  | .score .first => (⟨0, 748636456907998957067488⟩, ⟨0, 748635622540363277024208⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 971607484640323680000000⟩, ⟨0, 971606401767812880000000⟩)
  | .residual .second => (⟨971606401767812880000000, 0⟩, ⟨971607484640323680000000, 0⟩)
  | .score .third => (⟨0, 417293358623480441877004⟩, ⟨0, 417292893543173696348514⟩)
  | .residual .third => (⟨417292893543173696348514, 0⟩, ⟨417293358623480441877004, 0⟩)
  | .score .fourth => (⟨183526223136561246801438, 0⟩, ⟨183526427679781303745268, 0⟩)
  | .residual .fourth => (⟨788080178631251633198562, 0⟩, ⟨788081056960542376254732, 0⟩)
  | .score .fifth => (⟨428710612819467943162998, 0⟩, ⟨428711090625024664231428, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0006_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0006 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0006_first hr
  · exact w150D6Samples0006_second hr
  · exact w150D6Samples0006_third hr
  · exact w150D6Samples0006_fourth hr
  · exact w150D6Samples0006_fifth hr

theorem w150D6Charge0006_checked :
    blockCheck w150D6Packet0006 w150D6Samples0006 MeshSide.shared 20000000 w150D6Charge0006 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0006_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0006 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0006 b :=
  blockPrices_sound w150D6Charge0006_checked w150D6Charge0006_columns hb

theorem w150D6Charge0006_peak :
    packetPeaks w150D6Packet0006 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0006_checked w150D6Charge0006_columns (by decide)

def w150D6Charge0007 : Component → Lanes × Lanes
  | .rough => (⟨103855355771444300000000, 0⟩, ⟨103855431099291840000000, 0⟩)
  | .score .first => (⟨0, 960263849728683359900928⟩, ⟨0, 960263153235412811732560⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1246265173191502080000000⟩, ⟨0, 1246264269257331600000000⟩)
  | .residual .second => (⟨1246264269257331600000000, 0⟩, ⟨1246265173191502080000000, 0⟩)
  | .score .third => (⟨0, 535255427812059458805024⟩, ⟨0, 535255039583549554143730⟩)
  | .residual .third => (⟨535255039583549554143730, 0⟩, ⟨535255427812059458805024, 0⟩)
  | .score .fourth => (⟨235406203531276005824910, 0⟩, ⟨235406374274926902352608, 0⟩)
  | .residual .fourth => (⟨1010858065726055594175090, 0⟩, ⟨1010858798916575177647392, 0⟩)
  | .score .fifth => (⟨549900368746229006419110, 0⟩, ⟨549900767597215856489568, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0007_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0007 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0007_first hr
  · exact w150D6Samples0007_second hr
  · exact w150D6Samples0007_third hr
  · exact w150D6Samples0007_fourth hr
  · exact w150D6Samples0007_fifth hr

theorem w150D6Charge0007_checked :
    blockCheck w150D6Packet0007 w150D6Samples0007 MeshSide.shared 20000000 w150D6Charge0007 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0007_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0007 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0007 b :=
  blockPrices_sound w150D6Charge0007_checked w150D6Charge0007_columns hb

theorem w150D6Charge0007_peak :
    packetPeaks w150D6Packet0007 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0007_checked w150D6Charge0007_columns (by decide)

def w150D6Charge0008 : Component → Lanes × Lanes
  | .rough => (⟨82183112936427180000000, 0⟩, ⟨82183160363848260000000, 0⟩)
  | .score .first => (⟨0, 759878584283270936602992⟩, ⟨0, 759878145761785185487056⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 986197924366179120000000⟩, ⟨0, 986197355237126160000000⟩)
  | .residual .second => (⟨986197355237126160000000, 0⟩, ⟨986197924366179120000000, 0⟩)
  | .score .third => (⟨0, 423559771442695755034086⟩, ⟨0, 423559527008829451712898⟩)
  | .residual .third => (⟨423559527008829451712898, 0⟩, ⟨423559771442695755034086, 0⟩)
  | .score .fourth => (⟨186282300677129260871166, 0⟩, ⟨186282408179617281732762, 0⟩)
  | .residual .fourth => (⟨799915054559996899128834, 0⟩, ⟨799915516186561838267238, 0⟩)
  | .score .fifth => (⟨435148710172540428784086, 0⟩, ⟨435148961294460399575202, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0008_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0008 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0008_first hr
  · exact w150D6Samples0008_second hr
  · exact w150D6Samples0008_third hr
  · exact w150D6Samples0008_fourth hr
  · exact w150D6Samples0008_fifth hr

theorem w150D6Charge0008_checked :
    blockCheck w150D6Packet0008 w150D6Samples0008 MeshSide.shared 20000000 w150D6Charge0008 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0008_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0008 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0008 b :=
  blockPrices_sound w150D6Charge0008_checked w150D6Charge0008_columns hb

theorem w150D6Charge0008_peak :
    packetPeaks w150D6Packet0008 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0008_checked w150D6Charge0008_columns (by decide)

def w150D6Charge0009 : Component → Lanes × Lanes
  | .rough => (⟨98822700078414360000000, 0⟩, ⟨98822759079312840000000, 0⟩)
  | .score .first => (⟨0, 913730963030571945244128⟩, ⟨0, 913730417498871656126112⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1185873108951754080000000⟩, ⟨0, 1185872400940972320000000⟩)
  | .residual .second => (⟨1185872400940972320000000, 0⟩, ⟨1185873108951754080000000, 0⟩)
  | .score .third => (⟨0, 509317785585951467678124⟩, ⟨0, 509317481504105935541796⟩)
  | .residual .third => (⟨509317481504105935541796, 0⟩, ⟨509317785585951467678124, 0⟩)
  | .score .fourth => (⟨223998815230729767514332, 0⟩, ⟨223998948966514628500308, 0⟩)
  | .residual .fourth => (⟨961873585710242552485668, 0⟩, ⟨961874159985239451499692, 0⟩)
  | .score .fifth => (⟨523253122671983661980172, 0⟩, ⟨523253435073935294711268, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0009_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0009 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0009_first hr
  · exact w150D6Samples0009_second hr
  · exact w150D6Samples0009_third hr
  · exact w150D6Samples0009_fourth hr
  · exact w150D6Samples0009_fifth hr

theorem w150D6Charge0009_checked :
    blockCheck w150D6Packet0009 w150D6Samples0009 MeshSide.shared 20000000 w150D6Charge0009 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0009_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0009 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0009 b :=
  blockPrices_sound w150D6Charge0009_checked w150D6Charge0009_columns hb

theorem w150D6Charge0009_peak :
    packetPeaks w150D6Packet0009 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0009_checked w150D6Charge0009_columns (by decide)

def w150D6Charge0010 : Component → Lanes × Lanes
  | .rough => (⟨30179898942091220000000, 0⟩, ⟨30179904913021940000000, 0⟩)
  | .score .first => (⟨0, 294834613552870805037840⟩, ⟨0, 294834555221439461707920⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 362158858956263280000000⟩, ⟨0, 362158787305094640000000⟩)
  | .residual .second => (⟨362158787305094640000000, 0⟩, ⟨362158858956263280000000, 0⟩)
  | .score .third => (⟨0, 169471921159581815145630⟩, ⟨0, 169471887630480144830190⟩)
  | .residual .third => (⟨169471887630480144830190, 0⟩, ⟨169471921159581815145630, 0⟩)
  | .score .fourth => (⟨40240081545397378320410, 0⟩, ⟨40240089506681129990570, 0⟩)
  | .residual .fourth => (⟨321918705759697261679590, 0⟩, ⟨321918769449582150009430, 0⟩)
  | .score .fifth => (⟨169471616011389666009210, 0⟩, ⟨169471649540437597948170, 0⟩)
  | .residual .fifth => (⟨271619090478820980, 0⟩, ⟨271619144217197460, 0⟩)

private theorem w150D6Charge0010_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0010 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0010_first hr
  · exact w150D6Samples0010_second hr
  · exact w150D6Samples0010_third hr
  · exact w150D6Samples0010_fourth hr
  · exact w150D6Samples0010_fifth hr

theorem w150D6Charge0010_checked :
    blockCheck w150D6Packet0010 w150D6Samples0010 MeshSide.shared 20000000 w150D6Charge0010 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0010_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0010 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0010 b :=
  blockPrices_sound w150D6Charge0010_checked w150D6Charge0010_columns hb

theorem w150D6Charge0010_peak :
    packetPeaks w150D6Packet0010 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0010_checked w150D6Charge0010_columns (by decide)

def w150D6Charge0011 : Component → Lanes × Lanes
  | .rough => (⟨55091422883537060000000, 0⟩, ⟨55091454129751340000000, 0⟩)
  | .score .first => (⟨0, 538201416976715461776240⟩, ⟨0, 538201111725074053886160⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 661097449557016080000000⟩, ⟨0, 661097074602444720000000⟩)
  | .residual .second => (⟨661097074602444720000000, 0⟩, ⟨661097449557016080000000, 0⟩)
  | .score .third => (⟨0, 309359973059937312246930⟩, ⟨0, 309359797600273729584870⟩)
  | .residual .third => (⟨309359797600273729584870, 0⟩, ⟨309359973059937312246930, 0⟩)
  | .score .fourth => (⟨73455625333246745348930, 0⟩, ⟨73455666995089716551270, 0⟩)
  | .residual .fourth => (⟨587641449269197974651070, 0⟩, ⟨587641782561926363448730, 0⟩)
  | .score .fifth => (⟨309359301777467777751330, 0⟩, ⟨309359477236850144484870, 0⟩)
  | .residual .fifth => (⟨495822805951833540, 0⟩, ⟨495823087167762060, 0⟩)

private theorem w150D6Charge0011_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0011 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0011_first hr
  · exact w150D6Samples0011_second hr
  · exact w150D6Samples0011_third hr
  · exact w150D6Samples0011_fourth hr
  · exact w150D6Samples0011_fifth hr

theorem w150D6Charge0011_checked :
    blockCheck w150D6Packet0011 w150D6Samples0011 MeshSide.shared 20000000 w150D6Charge0011 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0011_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0011 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0011 b :=
  blockPrices_sound w150D6Charge0011_checked w150D6Charge0011_columns hb

theorem w150D6Charge0011_peak :
    packetPeaks w150D6Packet0011 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0011_checked w150D6Charge0011_columns (by decide)

def w150D6Charge0012 : Component → Lanes × Lanes
  | .rough => (⟨66992600241165720000000, 0⟩, ⟨66992651977696840000000, 0⟩)
  | .score .first => (⟨0, 654467027435987166414240⟩, ⟨0, 654466522009604833789920⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 803911823732362080000000⟩, ⟨0, 803911202893988640000000⟩)
  | .residual .second => (⟨803911202893988640000000, 0⟩, ⟨803911823732362080000000, 0⟩)
  | .score .third => (⟨0, 376189834492713069519180⟩, ⟨0, 376189543971939451847940⟩)
  | .residual .third => (⟨376189543971939451847940, 0⟩, ⟨376189834492713069519180, 0⟩)
  | .score .fourth => (⟨89323947101856021687660, 0⟩, ⟨89324016084268293494020, 0⟩)
  | .residual .fourth => (⟨714587255792132618312340, 0⟩, ⟨714587807648093786505980, 0⟩)
  | .score .fifth => (⟨376188941038537281356460, 0⟩, ⟨376189231558845270247620, 0⟩)
  | .residual .fifth => (⟨602933402170491480, 0⟩, ⟨602933867799271560, 0⟩)

private theorem w150D6Charge0012_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0012 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0012_first hr
  · exact w150D6Samples0012_second hr
  · exact w150D6Samples0012_third hr
  · exact w150D6Samples0012_fourth hr
  · exact w150D6Samples0012_fifth hr

theorem w150D6Charge0012_checked :
    blockCheck w150D6Packet0012 w150D6Samples0012 MeshSide.shared 20000000 w150D6Charge0012 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0012_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0012 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0012 b :=
  blockPrices_sound w150D6Charge0012_checked w150D6Charge0012_columns hb

theorem w150D6Charge0012_peak :
    packetPeaks w150D6Packet0012 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0012_checked w150D6Charge0012_columns (by decide)

def w150D6Charge0013 : Component → Lanes × Lanes
  | .rough => (⟨41316916873945920000000, 0⟩, ⟨41316942679445140000000, 0⟩)
  | .score .first => (⟨0, 403634963833971921713040⟩, ⟨0, 403634711733959943717120⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 495803312153341680000000⟩, ⟨0, 495803002487351040000000⟩)
  | .residual .second => (⟨495803002487351040000000, 0⟩, ⟨495803312153341680000000, 0⟩)
  | .score .third => (⟨0, 232010726094258104982030⟩, ⟨0, 232010581186328742735840⟩)
  | .residual .third => (⟨232010581186328742735840, 0⟩, ⟨232010726094258104982030, 0⟩)
  | .score .fourth => (⟨55089518603165489945760, 0⟩, ⟨55089553010682722690170, 0⟩)
  | .residual .fourth => (⟨440713483884185550054240, 0⟩, ⟨440713759142658957309830, 0⟩)
  | .score .fifth => (⟨232010209334076877222560, 0⟩, ⟨232010354241773989975770, 0⟩)
  | .residual .fifth => (⟨371852251865513280, 0⟩, ⟨371852484115006260, 0⟩)

private theorem w150D6Charge0013_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0013 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0013_first hr
  · exact w150D6Samples0013_second hr
  · exact w150D6Samples0013_third hr
  · exact w150D6Samples0013_fourth hr
  · exact w150D6Samples0013_fifth hr

theorem w150D6Charge0013_checked :
    blockCheck w150D6Packet0013 w150D6Samples0013 MeshSide.shared 20000000 w150D6Charge0013 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0013_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0013 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0013 b :=
  blockPrices_sound w150D6Charge0013_checked w150D6Charge0013_columns hb

theorem w150D6Charge0013_peak :
    packetPeaks w150D6Packet0013 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0013_checked w150D6Charge0013_columns (by decide)

def w150D6Charge0014 : Component → Lanes × Lanes
  | .rough => (⟨47184357123289780000000, 0⟩, ⟨47184394783419720000000, 0⟩)
  | .score .first => (⟨0, 460955488156396131733920⟩, ⟨0, 460955120245698957208080⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 566212737401036640000000⟩, ⟨0, 566212285479477360000000⟩)
  | .residual .second => (⟨566212285479477360000000, 0⟩, ⟨566212737401036640000000, 0⟩)
  | .score .third => (⟨0, 264958755030669869780940⟩, ⟨0, 264958543554371636069310⟩)
  | .residual .third => (⟨264958543554371636069310, 0⟩, ⟨264958755030669869780940, 0⟩)
  | .score .fourth => (⟨62912814318945756910090, 0⟩, ⟨62912864532722241174660, 0⟩)
  | .residual .fourth => (⟨503299471160531603089910, 0⟩, ⟨503299872868314398825340, 0⟩)
  | .score .fifth => (⟨264958118895157526461290, 0⟩, ⟨264958330371116819003460, 0⟩)
  | .residual .fifth => (⟨424659214109608020, 0⟩, ⟨424659553050777480, 0⟩)

private theorem w150D6Charge0014_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0014 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0014_first hr
  · exact w150D6Samples0014_second hr
  · exact w150D6Samples0014_third hr
  · exact w150D6Samples0014_fourth hr
  · exact w150D6Samples0014_fifth hr

theorem w150D6Charge0014_checked :
    blockCheck w150D6Packet0014 w150D6Samples0014 MeshSide.shared 20000000 w150D6Charge0014 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0014_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0014 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0014 b :=
  blockPrices_sound w150D6Charge0014_checked w150D6Charge0014_columns hb

theorem w150D6Charge0014_peak :
    packetPeaks w150D6Packet0014 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0014_checked w150D6Charge0014_columns (by decide)

def w150D6Charge0015 : Component → Lanes × Lanes
  | .rough => (⟨77036448953761720000000, 0⟩, ⟨77036499495058880000000, 0⟩)
  | .score .first => (⟨0, 631699688745630240800288⟩, ⟨0, 631699274306735768184772⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 924437993940706560000000⟩, ⟨0, 924437387445140640000000⟩)
  | .residual .second => (⟨924437387445140640000000, 0⟩, ⟨924437993940706560000000, 0⟩)
  | .score .third => (⟨0, 330664745146184817871776⟩, ⟨0, 330664528207133143529844⟩)
  | .residual .third => (⟨330664528207133143529844, 0⟩, ⟨330664745146184817871776, 0⟩)
  | .score .fourth => (⟨390318357264294638386464, 0⟩, ⟨390318613340429369600256, 0⟩)
  | .residual .fourth => (⟨534119030180846001613536, 0⟩, ⟨534119380600277190399744, 0⟩)
  | .score .fifth => (⟨368276765526093288821784, 0⟩, ⟨368277007141402617913536, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0015_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0015 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0015_first hr
  · exact w150D6Samples0015_second hr
  · exact w150D6Samples0015_third hr
  · exact w150D6Samples0015_fourth hr
  · exact w150D6Samples0015_fifth hr

theorem w150D6Charge0015_checked :
    blockCheck w150D6Packet0015 w150D6Samples0015 MeshSide.shared 20000000 w150D6Charge0015 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0015_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0015 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0015 b :=
  blockPrices_sound w150D6Charge0015_checked w150D6Charge0015_columns hb

theorem w150D6Charge0015_peak :
    packetPeaks w150D6Packet0015 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0015_checked w150D6Charge0015_columns (by decide)

def w150D6Charge0016 : Component → Lanes × Lanes
  | .rough => (⟨95245926371798900000000, 0⟩, ⟨95245952235756720000000, 0⟩)
  | .score .first => (⟨0, 818383005018885859366344⟩, ⟨0, 818382782787672610316030⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1142951426829080640000000⟩, ⟨0, 1142951116461586800000000⟩)
  | .residual .second => (⟨1142951116461586800000000, 0⟩, ⟨1142951426829080640000000, 0⟩)
  | .score .third => (⟨0, 443260479582923870704392⟩, ⟨0, 443260359215915319743790⟩)
  | .residual .third => (⟨443260359215915319743790, 0⟩, ⟨443260479582923870704392, 0⟩)
  | .score .fourth => (⟨380984143618456910274940, 0⟩, ⟨380984247074407164480912, 0⟩)
  | .residual .fourth => (⟨761966972843129889725060, 0⟩, ⟨761967179754673475519088, 0⟩)
  | .score .fifth => (⟨481023149792249120679420, 0⟩, ⟨481023280413714317052816, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0016_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0016 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0016_first hr
  · exact w150D6Samples0016_second hr
  · exact w150D6Samples0016_third hr
  · exact w150D6Samples0016_fourth hr
  · exact w150D6Samples0016_fifth hr

theorem w150D6Charge0016_checked :
    blockCheck w150D6Packet0016 w150D6Samples0016 MeshSide.shared 20000000 w150D6Charge0016 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0016_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0016 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0016 b :=
  blockPrices_sound w150D6Charge0016_checked w150D6Charge0016_columns hb

theorem w150D6Charge0016_peak :
    packetPeaks w150D6Packet0016 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0016_checked w150D6Charge0016_columns (by decide)

def w150D6ChargePage001 : Component → Lanes × Lanes
  | .rough => (⟨1172482192815224660000000, 0⟩, ⟨1172482858851611700000000, 0⟩)
  | .score .first => (⟨0, 10485051349541824841528568⟩, ⟨0, 10485045329936717243551650⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 14069794306219340400000000⟩, ⟨0, 14069786313782695920000000⟩)
  | .residual .second => (⟨14069786313782695920000000, 0⟩, ⟨14069794306219340400000000, 0⟩)
  | .score .third => (⟨0, 5740829579581591610448286⟩, ⟨0, 5740826264188287632805918⟩)
  | .residual .third => (⟨5740826264188287632805918, 0⟩, ⟨5740829579581591610448286, 0⟩)
  | .score .fourth => (⟨3418565547354437233544832, 0⟩, ⟨3418567366306281848822354, 0⟩)
  | .residual .fourth => (⟨10651220766428258686455168, 0⟩, ⟨10651226939913058551177646, 0⟩)
  | .score .fifth => (⟨6014684257311845858197992, 0⟩, ⟨6014687709356471009479458, 0⟩)
  | .residual .fifth => (⟨2166886764576267300, 0⟩, ⟨2166888136350014820, 0⟩)

theorem w150D6ChargePage001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page001.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage001 b := by
  have h1 := w150D6Charge0001_price hb
  have h2 := w150D6Charge0002_price hb
  have h3 := w150D6Charge0003_price hb
  have h4 := w150D6Charge0004_price hb
  have h5 := w150D6Charge0005_price hb
  have h6 := w150D6Charge0006_price hb
  have h7 := w150D6Charge0007_price hb
  have h8 := w150D6Charge0008_price hb
  have h9 := w150D6Charge0009_price hb
  have h10 := w150D6Charge0010_price hb
  have h11 := w150D6Charge0011_price hb
  have h12 := w150D6Charge0012_price hb
  have h13 := w150D6Charge0013_price hb
  have h14 := w150D6Charge0014_price hb
  have h15 := w150D6Charge0015_price hb
  have h16 := w150D6Charge0016_price hb
  simp only [w150D6Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage001_peak :
    packetPeaks (w150D6Page001.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0001_peak, w150D6Charge0002_peak, w150D6Charge0003_peak, w150D6Charge0004_peak, w150D6Charge0005_peak, w150D6Charge0006_peak, w150D6Charge0007_peak, w150D6Charge0008_peak, w150D6Charge0009_peak, w150D6Charge0010_peak, w150D6Charge0011_peak, w150D6Charge0012_peak, w150D6Charge0013_peak, w150D6Charge0014_peak, w150D6Charge0015_peak, w150D6Charge0016_peak]


end Goldbach.DS7.Finite
