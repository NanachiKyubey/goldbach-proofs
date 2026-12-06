import Goldbach.DoubleSieve7Data150DegreeD6Page003
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0007
import Goldbach.DoubleSieve7Data150SamplesD6Part0008
import Goldbach.DoubleSieve7Data150SamplesD6Part0009
import Goldbach.DoubleSieve7Data150SamplesD6Part0010

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0033 : Component → Lanes × Lanes
  | .rough => (⟨31098147708560140000000, 0⟩, ⟨31098172573234020000000, 0⟩)
  | .score .first => (⟨0, 255005173701199087493502⟩, ⟨0, 255004969810746461656714⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 373178070878808240000000⟩, ⟨0, 373177772502721680000000⟩)
  | .residual .second => (⟨373177772502721680000000, 0⟩, ⟨373178070878808240000000, 0⟩)
  | .score .third => (⟨0, 133483081082884064118054⟩, ⟨0, 133482974355928587635778⟩)
  | .residual .third => (⟨133482974355928587635778, 0⟩, ⟨133483081082884064118054, 0⟩)
  | .score .fourth => (⟨157564136015529217646178, 0⟩, ⟨157564261996693559845254, 0⟩)
  | .residual .fourth => (⟨215613636487192462353822, 0⟩, ⟨215613808882114680154746, 0⟩)
  | .score .fifth => (⟨145270745903746933838862, 0⟩, ⟨145270862055671963339466, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0033_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0033 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0033_first hr
  · exact w150D6Samples0033_second hr
  · exact w150D6Samples0033_third hr
  · exact w150D6Samples0033_fourth hr
  · exact w150D6Samples0033_fifth hr

theorem w150D6Charge0033_checked :
    blockCheck w150D6Packet0033 w150D6Samples0033 MeshSide.shared 20000000 w150D6Charge0033 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0033_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0033 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0033 b :=
  blockPrices_sound w150D6Charge0033_checked w150D6Charge0033_columns hb

theorem w150D6Charge0033_peak :
    packetPeaks w150D6Packet0033 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0033_checked w150D6Charge0033_columns (by decide)

def w150D6Charge0034 : Component → Lanes × Lanes
  | .rough => (⟨24349704816516300000000, 0⟩, ⟨24349712507094060000000, 0⟩)
  | .score .first => (⟨0, 209220344016053131832562⟩, ⟨0, 209220277936204174247010⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 292196550085128720000000⟩, ⟨0, 292196457798195600000000⟩)
  | .residual .second => (⟨292196457798195600000000, 0⟩, ⟨292196550085128720000000, 0⟩)
  | .score .third => (⟨0, 113319936335823448934466⟩, ⟨0, 113319900545019680922930⟩)
  | .residual .third => (⟨113319900545019680922930, 0⟩, ⟨113319936335823448934466, 0⟩)
  | .score .fourth => (⟨97398967799264580749430, 0⟩, ⟨97398998561622533273766, 0⟩)
  | .residual .fourth => (⟨194797489998931019250570, 0⟩, ⟨194797551523506186726234, 0⟩)
  | .score .fifth => (⟨120429999741619550613150, 0⟩, ⟨120430037778067410198030, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0034_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0034 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0034_first hr
  · exact w150D6Samples0034_second hr
  · exact w150D6Samples0034_third hr
  · exact w150D6Samples0034_fourth hr
  · exact w150D6Samples0034_fifth hr

theorem w150D6Charge0034_checked :
    blockCheck w150D6Packet0034 w150D6Samples0034 MeshSide.shared 20000000 w150D6Charge0034 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0034_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0034 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0034 b :=
  blockPrices_sound w150D6Charge0034_checked w150D6Charge0034_columns hb

theorem w150D6Charge0034_peak :
    packetPeaks w150D6Packet0034 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0034_checked w150D6Charge0034_columns (by decide)

def w150D6Charge0035 : Component → Lanes × Lanes
  | .rough => (⟨56365815256921920000000, 0⟩, ⟨56365831542346900000000, 0⟩)
  | .score .first => (⟨0, 484312850207367856675630⟩, ⟨0, 484312710277903976124384⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 676389978508162800000000⟩, ⟨0, 676389783083063040000000⟩)
  | .residual .second => (⟨676389783083063040000000, 0⟩, ⟨676389978508162800000000, 0⟩)
  | .score .third => (⟨0, 260583855581873036911110⟩, ⟨0, 260583780293019578065248⟩)
  | .residual .third => (⟨260583780293019578065248, 0⟩, ⟨260583855581873036911110, 0⟩)
  | .score .fourth => (⟨232979045014556494659648, 0⟩, ⟨232979112327745210237860, 0⟩)
  | .residual .fourth => (⟨443410738068506545340352, 0⟩, ⟨443410866180417589762140, 0⟩)
  | .score .fifth => (⟨276607775539404305937792, 0⟩, ⟨276607855457971205020440, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0035_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0035 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0035_first hr
  · exact w150D6Samples0035_second hr
  · exact w150D6Samples0035_third hr
  · exact w150D6Samples0035_fourth hr
  · exact w150D6Samples0035_fifth hr

theorem w150D6Charge0035_checked :
    blockCheck w150D6Packet0035 w150D6Samples0035 MeshSide.shared 20000000 w150D6Charge0035 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0035_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0035 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0035 b :=
  blockPrices_sound w150D6Charge0035_checked w150D6Charge0035_columns hb

theorem w150D6Charge0035_peak :
    packetPeaks w150D6Packet0035 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0035_checked w150D6Charge0035_columns (by decide)

def w150D6Charge0036 : Component → Lanes × Lanes
  | .rough => (⟨6900418816616840000000, 0⟩, ⟨6900420859742440000000, 0⟩)
  | .score .first => (⟨0, 61997661334985379195532⟩, ⟨0, 61997642978277637985852⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 82805050316909280000000⟩, ⟨0, 82805025799402080000000⟩)
  | .residual .second => (⟨82805025799402080000000, 0⟩, ⟨82805050316909280000000, 0⟩)
  | .score .third => (⟨0, 34608298325533206280380⟩, ⟨0, 34608288078462524859180⟩)
  | .residual .third => (⟨34608288078462524859180, 0⟩, ⟨34608298325533206280380, 0⟩)
  | .score .fourth => (⟨20241271081325433137180, 0⟩, ⟨20241277074506459078380, 0⟩)
  | .residual .fourth => (⟨62563754718076646862820, 0⟩, ⟨62563773242402820921620, 0⟩)
  | .score .fifth => (⟨36022516494174276306868, 0⟩, ⟨36022527159979871821988, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0036_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0036 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0036_first hr
  · exact w150D6Samples0036_second hr
  · exact w150D6Samples0036_third hr
  · exact w150D6Samples0036_fourth hr
  · exact w150D6Samples0036_fifth hr

theorem w150D6Charge0036_checked :
    blockCheck w150D6Packet0036 w150D6Samples0036 MeshSide.shared 20000000 w150D6Charge0036 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0036_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0036 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0036 b :=
  blockPrices_sound w150D6Charge0036_checked w150D6Charge0036_columns hb

theorem w150D6Charge0036_peak :
    packetPeaks w150D6Packet0036 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0036_checked w150D6Charge0036_columns (by decide)

def w150D6Charge0037 : Component → Lanes × Lanes
  | .rough => (⟨32786329369402880000000, 0⟩, ⟨32786348440578140000000, 0⟩)
  | .score .first => (⟨0, 294572891762091700380242⟩, ⟨0, 294572720414823314526464⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 393436181286937680000000⟩, ⟨0, 393435952432834560000000⟩)
  | .residual .second => (⟨393435952432834560000000, 0⟩, ⟨393436181286937680000000, 0⟩)
  | .score .third => (⟨0, 163427497999779140380242⟩, ⟨0, 163427402937211794526464⟩)
  | .residual .third => (⟨163427402937211794526464, 0⟩, ⟨163427497999779140380242, 0⟩)
  | .score .fourth => (⟨100544944488988964337664, 0⟩, ⟨100545002974043398212592, 0⟩)
  | .residual .fourth => (⟨292891007943845595662336, 0⟩, ⟨292891178312894281787408, 0⟩)
  | .score .fifth => (⟨169893998217221286861824, 0⟩, ⟨169894097041282349534072, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0037_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0037 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0037_first hr
  · exact w150D6Samples0037_second hr
  · exact w150D6Samples0037_third hr
  · exact w150D6Samples0037_fourth hr
  · exact w150D6Samples0037_fifth hr

theorem w150D6Charge0037_checked :
    blockCheck w150D6Packet0037 w150D6Samples0037 MeshSide.shared 20000000 w150D6Charge0037 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0037_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0037 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0037 b :=
  blockPrices_sound w150D6Charge0037_checked w150D6Charge0037_columns hb

theorem w150D6Charge0037_peak :
    packetPeaks w150D6Packet0037 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0037_checked w150D6Charge0037_columns (by decide)

def w150D6Charge0038 : Component → Lanes × Lanes
  | .rough => (⟨69520331370900080000000, 0⟩, ⟨69520379261443940000000, 0⟩)
  | .score .first => (⟨0, 624614210776068230635982⟩, ⟨0, 624613780497715688039624⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 834244551137327280000000⟩, ⟨0, 834243976450800960000000⟩)
  | .residual .second => (⟨834243976450800960000000, 0⟩, ⟨834244551137327280000000, 0⟩)
  | .score .third => (⟨0, 344393607276721249757334⟩, ⟨0, 344393370034097869298088⟩)
  | .residual .third => (⟨344393370034097869298088, 0⟩, ⟨344393607276721249757334, 0⟩)
  | .score .fourth => (⟨222465484460901618490488, 0⟩, ⟨222465637710934102808034, 0⟩)
  | .residual .fourth => (⟨611778491989899341509512, 0⟩, ⟨611778913426393177191966, 0⟩)
  | .score .fifth => (⟨357568918851775949179752, 0⟩, ⟨357569165170653514421286, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0038_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0038 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0038_first hr
  · exact w150D6Samples0038_second hr
  · exact w150D6Samples0038_third hr
  · exact w150D6Samples0038_fourth hr
  · exact w150D6Samples0038_fifth hr

theorem w150D6Charge0038_checked :
    blockCheck w150D6Packet0038 w150D6Samples0038 MeshSide.shared 20000000 w150D6Charge0038 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0038_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0038 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0038 b :=
  blockPrices_sound w150D6Charge0038_checked w150D6Charge0038_columns hb

theorem w150D6Charge0038_peak :
    packetPeaks w150D6Packet0038 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0038_checked w150D6Charge0038_columns (by decide)

def w150D6Charge0039 : Component → Lanes × Lanes
  | .rough => (⟨18500861559390360000000, 0⟩, ⟨18500863324432620000000, 0⟩)
  | .score .first => (⟨0, 166223232192222803634186⟩, ⟨0, 166223216333988284080308⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 222010359893191440000000⟩, ⟨0, 222010338712684320000000⟩)
  | .residual .second => (⟨222010338712684320000000, 0⟩, ⟨222010359893191440000000, 0⟩)
  | .score .third => (⟨0, 92219778894492323634186⟩, ⟨0, 92219770096426844080308⟩)
  | .residual .third => (⟨92219770096426844080308, 0⟩, ⟨92219778894492323634186, 0⟩)
  | .score .fourth => (⟨56736088920748001594208, 0⟩, ⟨56736094333555091186736, 0⟩)
  | .residual .fourth => (⟨165274249791936318405792, 0⟩, ⟨165274265559636348813264, 0⟩)
  | .score .fifth => (⟨95868778275662422039728, 0⟩, ⟨95868787421855129223576, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0039_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0039 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0039_first hr
  · exact w150D6Samples0039_second hr
  · exact w150D6Samples0039_third hr
  · exact w150D6Samples0039_fourth hr
  · exact w150D6Samples0039_fifth hr

theorem w150D6Charge0039_checked :
    blockCheck w150D6Packet0039 w150D6Samples0039 MeshSide.shared 20000000 w150D6Charge0039 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0039_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0039 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0039 b :=
  blockPrices_sound w150D6Charge0039_checked w150D6Charge0039_columns hb

theorem w150D6Charge0039_peak :
    packetPeaks w150D6Packet0039 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0039_checked w150D6Charge0039_columns (by decide)

def w150D6Charge0040 : Component → Lanes × Lanes
  | .rough => (⟨599158853137040000000, 0⟩, ⟨599159095677860000000, 0⟩)
  | .score .first => (⟨0, 5618271640800494846294⟩, ⟨0, 5618269366512712899416⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7189909148134320000000⟩, ⟨0, 7189906237644480000000⟩)
  | .residual .second => (⟨7189906237644480000000, 0⟩, ⟨7189909148134320000000, 0⟩)
  | .score .third => (⟨0, 3221635258089054846294⟩, ⟨0, 3221633953964552899416⟩)
  | .residual .third => (⟨3221633953964552899416, 0⟩, ⟨3221635258089054846294, 0⟩)
  | .score .fourth => (⟨1118433593945992554216, 0⟩, ⟨1118434046690368391994, 0⟩)
  | .residual .fourth => (⟨6071472643698487445784, 0⟩, ⟨6071475101443951608006, 0⟩)
  | .score .fifth => (⟨3292272985272850504296, 0⟩, ⟨3292274317992187506714, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0040_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0040 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0040_first hr
  · exact w150D6Samples0040_second hr
  · exact w150D6Samples0040_third hr
  · exact w150D6Samples0040_fourth hr
  · exact w150D6Samples0040_fifth hr

theorem w150D6Charge0040_checked :
    blockCheck w150D6Packet0040 w150D6Samples0040 MeshSide.shared 20000000 w150D6Charge0040 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0040_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0040 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0040 b :=
  blockPrices_sound w150D6Charge0040_checked w150D6Charge0040_columns hb

theorem w150D6Charge0040_peak :
    packetPeaks w150D6Packet0040 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0040_checked w150D6Charge0040_columns (by decide)

def w150D6Charge0041 : Component → Lanes × Lanes
  | .rough => (⟨6821120921834200000000, 0⟩, ⟨6821128491158340000000, 0⟩)
  | .score .first => (⟨0, 63961230058227541663686⟩, ⟨0, 63961159081220829154180⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 81853541893900080000000⟩, ⟨0, 81853451062010400000000⟩)
  | .residual .second => (⟨81853451062010400000000, 0⟩, ⟨81853541893900080000000, 0⟩)
  | .score .third => (⟨0, 36466835426824032468558⟩, ⟨0, 36466794960015928287540⟩)
  | .residual .third => (⟨36466794960015928287540, 0⟩, ⟨36466835426824032468558, 0⟩)
  | .score .fourth => (⟨13642284134618115372040, 0⟩, ⟨13642299273313325181708, 0⟩)
  | .residual .fourth => (⟨68211166927392284627960, 0⟩, ⟨68211242620586754818292, 0⟩)
  | .score .fifth => (⟨37218368572882662496400, 0⟩, ⟨37218409873703879192280, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0041_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0041 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0041_first hr
  · exact w150D6Samples0041_second hr
  · exact w150D6Samples0041_third hr
  · exact w150D6Samples0041_fourth hr
  · exact w150D6Samples0041_fifth hr

theorem w150D6Charge0041_checked :
    blockCheck w150D6Packet0041 w150D6Samples0041 MeshSide.shared 20000000 w150D6Charge0041 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0041_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0041 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0041 b :=
  blockPrices_sound w150D6Charge0041_checked w150D6Charge0041_columns hb

theorem w150D6Charge0041_peak :
    packetPeaks w150D6Packet0041 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0041_checked w150D6Charge0041_columns (by decide)

def w150D6Charge0042 : Component → Lanes × Lanes
  | .rough => (⟨33394819180784300000000, 0⟩, ⟨33394850389611340000000, 0⟩)
  | .score .first => (⟨0, 313141104334672444202386⟩, ⟨0, 313140811691751446551970⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 400738204675336080000000⟩, ⟨0, 400737830169411600000000⟩)
  | .residual .second => (⟨400737830169411600000000, 0⟩, ⟨400738204675336080000000, 0⟩)
  | .score .third => (⟨0, 177506637115011025716930⟩, ⟨0, 177506471227939469984850⟩)
  | .residual .third => (⟨177506471227939469984850, 0⟩, ⟨177506637115011025716930, 0⟩)
  | .score .fourth => (⟨71242486853724788169850, 0⟩, ⟨71242553432748261269930, 0⟩)
  | .residual .fourth => (⟨329495343315686811830150, 0⟩, ⟨329495651242587818730070, 0⟩)
  | .score .fifth => (⟨180928424991466764892130, 0⟩, ⟨180928594076494343882194, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0042_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0042 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0042_first hr
  · exact w150D6Samples0042_second hr
  · exact w150D6Samples0042_third hr
  · exact w150D6Samples0042_fourth hr
  · exact w150D6Samples0042_fifth hr

theorem w150D6Charge0042_checked :
    blockCheck w150D6Packet0042 w150D6Samples0042 MeshSide.shared 20000000 w150D6Charge0042 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0042_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0042 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0042 b :=
  blockPrices_sound w150D6Charge0042_checked w150D6Charge0042_columns hb

theorem w150D6Charge0042_peak :
    packetPeaks w150D6Packet0042 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0042_checked w150D6Charge0042_columns (by decide)

def w150D6Charge0043 : Component → Lanes × Lanes
  | .rough => (⟨4265321974465120000000, 0⟩, ⟨4265322866409820000000, 0⟩)
  | .score .first => (⟨0, 39995624988546213991978⟩, ⟨0, 39995616624845071304848⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 51183874396917840000000⟩, ⟨0, 51183863693581440000000⟩)
  | .residual .second => (⟨51183863693581440000000, 0⟩, ⟨51183874396917840000000, 0⟩)
  | .score .third => (⟨0, 22803092950565796958434⟩, ⟨0, 22803088182087879134544⟩)
  | .residual .third => (⟨22803088182087879134544, 0⟩, ⟨22803092950565796958434, 0⟩)
  | .score .fourth => (⟨8530670393926481683744, 0⟩, ⟨8530672177821411740884, 0⟩)
  | .residual .fourth => (⟨42653193299654958316256, 0⟩, ⟨42653202219096428259116, 0⟩)
  | .score .fifth => (⟨23273055432796961791040, 0⟩, ⟨23273060299552290078440, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0043_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0043 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0043_first hr
  · exact w150D6Samples0043_second hr
  · exact w150D6Samples0043_third hr
  · exact w150D6Samples0043_fourth hr
  · exact w150D6Samples0043_fifth hr

theorem w150D6Charge0043_checked :
    blockCheck w150D6Packet0043 w150D6Samples0043 MeshSide.shared 20000000 w150D6Charge0043 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0043_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0043 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0043 b :=
  blockPrices_sound w150D6Charge0043_checked w150D6Charge0043_columns hb

theorem w150D6Charge0043_peak :
    packetPeaks w150D6Packet0043 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0043_checked w150D6Charge0043_columns (by decide)

def w150D6Charge0044 : Component → Lanes × Lanes
  | .rough => (⟨35699139758953160000000, 0⟩, ⟨35699192154325700000000, 0⟩)
  | .score .first => (⟨0, 334748750919357762017030⟩, ⟨0, 334748259611727160797164⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 428390305851908400000000⟩, ⟨0, 428389677107437920000000⟩)
  | .residual .second => (⟨428389677107437920000000, 0⟩, ⟨428390305851908400000000, 0⟩)
  | .score .third => (⟨0, 188656675552350327031710⟩, ⟨0, 188656398662700976085148⟩)
  | .residual .third => (⟨188656398662700976085148, 0⟩, ⟨188656675552350327031710, 0⟩)
  | .score .fourth => (⟨80918269075017684246048, 0⟩, ⟨80918387838183466530960, 0⟩)
  | .residual .fourth => (⟨347471408032420235753952, 0⟩, ⟨347471918013724933469040, 0⟩)
  | .score .fifth => (⟨192039102779786365818792, 0⟩, ⟨192039384634206397628340, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0044_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0044 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0044_first hr
  · exact w150D6Samples0044_second hr
  · exact w150D6Samples0044_third hr
  · exact w150D6Samples0044_fourth hr
  · exact w150D6Samples0044_fifth hr

theorem w150D6Charge0044_checked :
    blockCheck w150D6Packet0044 w150D6Samples0044 MeshSide.shared 20000000 w150D6Charge0044 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0044_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0044 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0044 b :=
  blockPrices_sound w150D6Charge0044_checked w150D6Charge0044_columns hb

theorem w150D6Charge0044_peak :
    packetPeaks w150D6Packet0044 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0044_checked w150D6Charge0044_columns (by decide)

def w150D6Charge0045 : Component → Lanes × Lanes
  | .rough => (⟨9419887058680000000, 0⟩, ⟨9419887110820000000, 0⟩)
  | .score .first => (⟨0, 92025095569015178110⟩, ⟨0, 92025095059647239140⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 113038645329840000000⟩, ⟨0, 113038644704160000000⟩)
  | .residual .second => (⟨113038644704160000000, 0⟩, ⟨113038645329840000000, 0⟩)
  | .score .third => (⟨0, 54055704735244935366⟩, ⟨0, 54055704436041302484⟩)
  | .residual .third => (⟨54055704436041302484, 0⟩, ⟨54055704735244935366, 0⟩)
  | .score .fourth => (⟨7535968992232469684, 0⟩, ⟨7535969033944798166, 0⟩)
  | .residual .fourth => (⟨105502675711927530316, 0⟩, ⟨105502676295895201834, 0⟩)
  | .score .fifth => (⟨54346268388275934028, 0⟩, ⟨54346268689087866922, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0045_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0045 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0045_first hr
  · exact w150D6Samples0045_second hr
  · exact w150D6Samples0045_third hr
  · exact w150D6Samples0045_fourth hr
  · exact w150D6Samples0045_fifth hr

theorem w150D6Charge0045_checked :
    blockCheck w150D6Packet0045 w150D6Samples0045 MeshSide.shared 20000000 w150D6Charge0045 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0045_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0045 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0045 b :=
  blockPrices_sound w150D6Charge0045_checked w150D6Charge0045_columns hb

theorem w150D6Charge0045_peak :
    packetPeaks w150D6Packet0045 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0045_checked w150D6Charge0045_columns (by decide)

def w150D6Charge0046 : Component → Lanes × Lanes
  | .rough => (⟨298006961490220000000, 0⟩, ⟨298006975561240000000, 0⟩)
  | .score .first => (⟨0, 2911300324900498232020⟩, ⟨0, 2911300187437390126810⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3576083706734880000000⟩, ⟨0, 3576083537882640000000⟩)
  | .residual .second => (⟨3576083537882640000000, 0⟩, ⟨3576083706734880000000, 0⟩)
  | .score .third => (⟨0, 1700933550190660420404⟩, ⟨0, 1700933469877540372362⟩)
  | .residual .third => (⟨1700933469877540372362, 0⟩, ⟨1700933550190660420404, 0⟩)
  | .score .fourth => (⟨278141698234497338712, 0⟩, ⟨278141711367537517104, 0⟩)
  | .residual .fourth => (⟨3297941839648142661288, 0⟩, ⟨3297941995367342482896, 0⟩)
  | .score .fifth => (⟨1707826996711428290424, 0⟩, ⟨1707827077350040580208, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0046_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0046 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0046_first hr
  · exact w150D6Samples0046_second hr
  · exact w150D6Samples0046_third hr
  · exact w150D6Samples0046_fourth hr
  · exact w150D6Samples0046_fifth hr

theorem w150D6Charge0046_checked :
    blockCheck w150D6Packet0046 w150D6Samples0046 MeshSide.shared 20000000 w150D6Charge0046 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0046_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0046 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0046 b :=
  blockPrices_sound w150D6Charge0046_checked w150D6Charge0046_columns hb

theorem w150D6Charge0046_peak :
    packetPeaks w150D6Packet0046 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0046_checked w150D6Charge0046_columns (by decide)

def w150D6Charge0047 : Component → Lanes × Lanes
  | .rough => (⟨2795158767710440000000, 0⟩, ⟨2795159468246400000000, 0⟩)
  | .score .first => (⟨0, 27306571105353853627200⟩, ⟨0, 27306564261653084168620⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 33541913618956800000000⟩, ⟨0, 33541905212525280000000⟩)
  | .residual .second => (⟨33541905212525280000000, 0⟩, ⟨33541913618956800000000, 0⟩)
  | .score .third => (⟨0, 15867918770237152234560⟩, ⟨0, 15867914793345015957276⟩)
  | .residual .third => (⟨15867914793345015957276, 0⟩, ⟨15867918770237152234560, 0⟩)
  | .score .fourth => (⟨2981520108714121395076, 0⟩, ⟨2981520855956845402560, 0⟩)
  | .residual .fourth => (⟨30560385103811158604924, 0⟩, ⟨30560392762999954597440, 0⟩)
  | .score .fifth => (⟨15911011669289082605372, 0⟩, ⟨15911015656982362528320, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0047_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0047 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0047_first hr
  · exact w150D6Samples0047_second hr
  · exact w150D6Samples0047_third hr
  · exact w150D6Samples0047_fourth hr
  · exact w150D6Samples0047_fifth hr

theorem w150D6Charge0047_checked :
    blockCheck w150D6Packet0047 w150D6Samples0047 MeshSide.shared 20000000 w150D6Charge0047 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0047_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0047 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0047 b :=
  blockPrices_sound w150D6Charge0047_checked w150D6Charge0047_columns hb

theorem w150D6Charge0047_peak :
    packetPeaks w150D6Packet0047 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0047_checked w150D6Charge0047_columns (by decide)

def w150D6Charge0048 : Component → Lanes × Lanes
  | .rough => (⟨205016417519860000000, 0⟩, ⟨205016565266140000000, 0⟩)
  | .score .first => (⟨0, 2002855107486041835970⟩, ⟨0, 2002853664117838267030⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2460198783193680000000⟩, ⟨0, 2460197010238320000000⟩)
  | .residual .second => (⟨2460197010238320000000, 0⟩, ⟨2460198783193680000000, 0⟩)
  | .score .third => (⟨0, 1170172455021508006194⟩, ⟨0, 1170171611730494114406⟩)
  | .residual .third => (⟨1170171611730494114406, 0⟩, ⟨1170172455021508006194, 0⟩)
  | .score .fourth => (⟨191349941121419124456, 0⟩, ⟨191350079018873001144, 0⟩)
  | .residual .fourth => (⟨2268847069116900875544, 0⟩, ⟨2268848704174806998856, 0⟩)
  | .score .fifth => (⟨1174914072002205267912, 0⟩, ⟨1174914918710900883288, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0048_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0048 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0048_first hr
  · exact w150D6Samples0048_second hr
  · exact w150D6Samples0048_third hr
  · exact w150D6Samples0048_fourth hr
  · exact w150D6Samples0048_fifth hr

theorem w150D6Charge0048_checked :
    blockCheck w150D6Packet0048 w150D6Samples0048 MeshSide.shared 20000000 w150D6Charge0048 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0048_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0048 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0048 b :=
  blockPrices_sound w150D6Charge0048_checked w150D6Charge0048_columns hb

theorem w150D6Charge0048_peak :
    packetPeaks w150D6Packet0048 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0048_checked w150D6Charge0048_columns (by decide)

def w150D6ChargePage003 : Component → Lanes × Lanes
  | .rough => (⟨323608771621261540000000, 0⟩, ⟨323608984402239780000000, 0⟩)
  | .score .first => (⟨0, 2885724097564902055442310⟩, ⟨0, 2885722177833984717169534⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3883307812826877360000000⟩, ⟨0, 3883305259455138480000000⟩)
  | .residual .second => (⟨3883305259455138480000000, 0⟩, ⟨3883307812826877360000000, 0⟩)
  | .score .third => (⟨0, 1589484012280131272634222⟩, ⟨0, 1589482948906264777526022⟩)
  | .residual .third => (⟨1589482948906264777526022, 0⟩, ⟨1589484012280131272634222, 0⟩)
  | .score .fourth => (⟨1066840629549609642968622, 0⟩, ⟨1066841280363234388477072, 0⟩)
  | .residual .fourth => (⟨2816464629905528837031378, 0⟩, ⟨2816466532463642971522928, 0⟩)
  | .score .fifth => (⟨1657262056792201322378370, 0⟩, ⟨1657263159209162933705564, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage003_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page003.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage003 b := by
  have h1 := w150D6Charge0033_price hb
  have h2 := w150D6Charge0034_price hb
  have h3 := w150D6Charge0035_price hb
  have h4 := w150D6Charge0036_price hb
  have h5 := w150D6Charge0037_price hb
  have h6 := w150D6Charge0038_price hb
  have h7 := w150D6Charge0039_price hb
  have h8 := w150D6Charge0040_price hb
  have h9 := w150D6Charge0041_price hb
  have h10 := w150D6Charge0042_price hb
  have h11 := w150D6Charge0043_price hb
  have h12 := w150D6Charge0044_price hb
  have h13 := w150D6Charge0045_price hb
  have h14 := w150D6Charge0046_price hb
  have h15 := w150D6Charge0047_price hb
  have h16 := w150D6Charge0048_price hb
  simp only [w150D6Page003, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage003_peak :
    packetPeaks (w150D6Page003.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page003, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0033_peak, w150D6Charge0034_peak, w150D6Charge0035_peak, w150D6Charge0036_peak, w150D6Charge0037_peak, w150D6Charge0038_peak, w150D6Charge0039_peak, w150D6Charge0040_peak, w150D6Charge0041_peak, w150D6Charge0042_peak, w150D6Charge0043_peak, w150D6Charge0044_peak, w150D6Charge0045_peak, w150D6Charge0046_peak, w150D6Charge0047_peak, w150D6Charge0048_peak]


end Goldbach.DS7.Finite
