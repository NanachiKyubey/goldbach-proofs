import Goldbach.DoubleSieve7Data150DegreeD7Page006
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD7Part0033
import Goldbach.DoubleSieve7Data150SamplesD7Part0034
import Goldbach.DoubleSieve7Data150SamplesD7Part0035
import Goldbach.DoubleSieve7Data150SamplesD7Part0036

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Charge0081 : Component → Lanes × Lanes
  | .rough => (⟨6635217656076060000000, 0⟩, ⟨6635221857440940000000, 0⟩)
  | .score .first => (⟨0, 97512345750579076223424⟩, ⟨0, 97512284006608248259776⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 111471727205007792000000⟩, ⟨0, 111471656622077808000000⟩)
  | .residual .second => (⟨111471656622077808000000, 0⟩, ⟨111471727205007792000000, 0⟩)
  | .score .third => (⟨0, 39845440166126000896164⟩, ⟨0, 39845414936339184594036⟩)
  | .residual .third => (⟨39845414936339184594036, 0⟩, ⟨39845440166126000896164, 0⟩)
  | .score .fourth => (⟨221174029138554106562970, 0⟩, ⟨221174169184118028628530, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨68048338577226854433012, 0⟩, ⟨68048381664871398980388, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0081_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0081 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0081_first hr
  · exact w150D7Samples0081_second hr
  · exact w150D7Samples0081_third hr
  · exact w150D7Samples0081_fourth hr
  · exact w150D7Samples0081_fifth hr

theorem w150D7Charge0081_checked :
    blockCheck w150D7Packet0081 w150D7Samples0081 MeshSide.shared 20000000 w150D7Charge0081 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0081_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0081 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0081 b :=
  blockPrices_sound w150D7Charge0081_checked w150D7Charge0081_columns hb

theorem w150D7Charge0081_peak :
    packetPeaks w150D7Packet0081 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0081_checked w150D7Charge0081_columns (by decide)

def w150D7Charge0082 : Component → Lanes × Lanes
  | .rough => (⟨3112766297972520000000, 0⟩, ⟨3112768404507700000000, 0⟩)
  | .score .first => (⟨0, 40428890989418559217118⟩, ⟨0, 40428863822680613045886⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 42022886971223136000000⟩, ⟨0, 42022858905724464000000⟩)
  | .residual .second => (⟨42022858905724464000000, 0⟩, ⟨42022886971223136000000, 0⟩)
  | .score .third => (⟨0, 12920311181226585023940⟩, ⟨0, 12920302647188705446272⟩)
  | .residual .third => (⟨12920302647188705446272, 0⟩, ⟨12920311181226585023940, 0⟩)
  | .score .fourth => (⟨100905700418307312497214, 0⟩, ⟨100905768601654946423008, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨27045735089984672585172, 0⟩, ⟨27045753215770018142296, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0082_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0082 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0082_first hr
  · exact w150D7Samples0082_second hr
  · exact w150D7Samples0082_third hr
  · exact w150D7Samples0082_fourth hr
  · exact w150D7Samples0082_fifth hr

theorem w150D7Charge0082_checked :
    blockCheck w150D7Packet0082 w150D7Samples0082 MeshSide.shared 20000000 w150D7Charge0082 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0082_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0082 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0082 b :=
  blockPrices_sound w150D7Charge0082_checked w150D7Charge0082_columns hb

theorem w150D7Charge0082_peak :
    packetPeaks w150D7Packet0082 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0082_checked w150D7Charge0082_columns (by decide)

def w150D7Charge0083 : Component → Lanes × Lanes
  | .rough => (⟨5470681824925080000000, 0⟩, ⟨5470685345348900000000, 0⟩)
  | .score .first => (⟨0, 74630894412302011659430⟩, ⟨0, 74630846675690091530730⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 73855539757437600000000⟩, ⟨0, 73855492788979728000000⟩)
  | .residual .second => (⟨73855492788979728000000, 0⟩, ⟨73855539757437600000000, 0⟩)
  | .score .third => (⟨0, 25863806241488032100640⟩, ⟨0, 25863789911578797124968⟩)
  | .residual .third => (⟨25863789911578797124968, 0⟩, ⟨25863806241488032100640, 0⟩)
  | .score .fourth => (⟨170959253952793294474062, 0⟩, ⟨170959363811299528970590, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨49724798728415573550900, 0⟩, ⟨49724830461668275983660, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0083_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0083 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0083_first hr
  · exact w150D7Samples0083_second hr
  · exact w150D7Samples0083_third hr
  · exact w150D7Samples0083_fourth hr
  · exact w150D7Samples0083_fifth hr

theorem w150D7Charge0083_checked :
    blockCheck w150D7Packet0083 w150D7Samples0083 MeshSide.shared 20000000 w150D7Charge0083 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0083_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0083 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0083 b :=
  blockPrices_sound w150D7Charge0083_checked w150D7Charge0083_columns hb

theorem w150D7Charge0083_peak :
    packetPeaks w150D7Packet0083 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0083_checked w150D7Charge0083_columns (by decide)

def w150D7Charge0084 : Component → Lanes × Lanes
  | .rough => (⟨5494395913490340000000, 0⟩, ⟨5494400374810740000000, 0⟩)
  | .score .first => (⟨0, 75719549607893441861868⟩, ⟨0, 75719488001186856034308⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 65932804497728880000000⟩, ⟨0, 65932750961884080000000⟩)
  | .residual .second => (⟨65932750961884080000000, 0⟩, ⟨65932804497728880000000, 0⟩)
  | .score .third => (⟨0, 25783602670833236632284⟩, ⟨0, 25783581625528423647504⟩)
  | .residual .third => (⟨25783581625528423647504, 0⟩, ⟨25783602670833236632284, 0⟩)
  | .score .fourth => (⟨160432166461773666917604, 0⟩, ⟨160432296507202700875674, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨49109337093288860276256, 0⟩, ⟨49109377045057311809796, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0084_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0084 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0084_first hr
  · exact w150D7Samples0084_second hr
  · exact w150D7Samples0084_third hr
  · exact w150D7Samples0084_fourth hr
  · exact w150D7Samples0084_fifth hr

theorem w150D7Charge0084_checked :
    blockCheck w150D7Packet0084 w150D7Samples0084 MeshSide.shared 20000000 w150D7Charge0084 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0084_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0084 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0084 b :=
  blockPrices_sound w150D7Charge0084_checked w150D7Charge0084_columns hb

theorem w150D7Charge0084_peak :
    packetPeaks w150D7Packet0084 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0084_checked w150D7Charge0084_columns (by decide)

def w150D7Charge0085 : Component → Lanes × Lanes
  | .rough => (⟨3383417581622660000000, 0⟩, ⟨3383419680159980000000, 0⟩)
  | .score .first => (⟨0, 54590223320731746043408⟩, ⟨0, 54590189461609386066736⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 40601036161919760000000⟩, ⟨0, 40601010979471920000000⟩)
  | .residual .second => (⟨40601010979471920000000, 0⟩, ⟨40601036161919760000000, 0⟩)
  | .score .third => (⟨0, 23683977008788149855768⟩, ⟨0, 23683962319002566822856⟩)
  | .residual .third => (⟨23683962319002566822856, 0⟩, ⟨23683977008788149855768, 0⟩)
  | .score .fourth => (⟨96427443368965580283250, 0⟩, ⟨96427503177305431999750, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨33387361690397511520400, 0⟩, ⟨33387382398637873041200, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0085_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0085 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0085_first hr
  · exact w150D7Samples0085_second hr
  · exact w150D7Samples0085_third hr
  · exact w150D7Samples0085_fourth hr
  · exact w150D7Samples0085_fifth hr

theorem w150D7Charge0085_checked :
    blockCheck w150D7Packet0085 w150D7Samples0085 MeshSide.shared 20000000 w150D7Charge0085 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0085_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0085 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0085 b :=
  blockPrices_sound w150D7Charge0085_checked w150D7Charge0085_columns hb

theorem w150D7Charge0085_peak :
    packetPeaks w150D7Packet0085 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0085_checked w150D7Charge0085_columns (by decide)

def w150D7Charge0086 : Component → Lanes × Lanes
  | .rough => (⟨918723370895080000000, 0⟩, ⟨918723683075500000000, 0⟩)
  | .score .first => (⟨0, 14823266331170981334800⟩, ⟨0, 14823261294255536262368⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 11024684196906000000000⟩, ⟨0, 11024680450740960000000⟩)
  | .residual .second => (⟨11024680450740960000000, 0⟩, ⟨11024684196906000000000, 0⟩)
  | .score .third => (⟨0, 6431076438723223675800⟩, ⟨0, 6431074253456662382928⟩)
  | .residual .third => (⟨6431074253456662382928, 0⟩, ⟨6431076438723223675800, 0⟩)
  | .score .fourth => (⟨26183630402594365963248, 0⟩, ⟨26183639299741205977800, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨9022618600928224266252, 0⟩, ⟨9022621666796529753450, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0086_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0086 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0086_first hr
  · exact w150D7Samples0086_second hr
  · exact w150D7Samples0086_third hr
  · exact w150D7Samples0086_fourth hr
  · exact w150D7Samples0086_fifth hr

theorem w150D7Charge0086_checked :
    blockCheck w150D7Packet0086 w150D7Samples0086 MeshSide.shared 20000000 w150D7Charge0086 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0086_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0086 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0086 b :=
  blockPrices_sound w150D7Charge0086_checked w150D7Charge0086_columns hb

theorem w150D7Charge0086_peak :
    packetPeaks w150D7Packet0086 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0086_checked w150D7Charge0086_columns (by decide)

def w150D7Charge0087 : Component → Lanes × Lanes
  | .rough => (⟨6896918502811200000000, 0⟩, ⟨6896922133819480000000, 0⟩)
  | .score .first => (⟨0, 111279284009218943064608⟩, ⟨0, 111279225424245270731520⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 82763065605833760000000⟩, ⟨0, 82763022033734400000000⟩)
  | .residual .second => (⟨82763022033734400000000, 0⟩, ⟨82763065605833760000000, 0⟩)
  | .score .third => (⟨0, 54247020315194135804340⟩, ⟨0, 54246991755877949829600⟩)
  | .residual .third => (⟨54246991755877949829600, 0⟩, ⟨54247020315194135804340, 0⟩)
  | .score .fourth => (⟨201160239786479980936320, 0⟩, ⟨201160345690949632676528, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨72203160459457925896800, 0⟩, ⟨72203198472125954901220, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0087_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0087 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0087_first hr
  · exact w150D7Samples0087_second hr
  · exact w150D7Samples0087_third hr
  · exact w150D7Samples0087_fourth hr
  · exact w150D7Samples0087_fifth hr

theorem w150D7Charge0087_checked :
    blockCheck w150D7Packet0087 w150D7Samples0087 MeshSide.shared 20000000 w150D7Charge0087 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0087_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0087 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0087 b :=
  blockPrices_sound w150D7Charge0087_checked w150D7Charge0087_columns hb

theorem w150D7Charge0087_peak :
    packetPeaks w150D7Packet0087 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0087_checked w150D7Charge0087_columns (by decide)

def w150D7Charge0088 : Component → Lanes × Lanes
  | .rough => (⟨37808896302360000000, 0⟩, ⟨37808953021620000000, 0⟩)
  | .score .first => (⟨0, 610033452567639491952⟩, ⟨0, 610032537423388205856⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 453707436259440000000⟩, ⟨0, 453706755628320000000⟩)
  | .residual .second => (⟨453706755628320000000, 0⟩, ⟨453707436259440000000, 0⟩)
  | .score .third => (⟨0, 330101673547471276572⟩, ⟨0, 330101178344056422216⟩)
  | .residual .third => (⟨330101178344056422216, 0⟩, ⟨330101673547471276572, 0⟩)
  | .score .fourth => (⟨1020840771078054165636, 0⟩, ⟨1020842302498930626462, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨421811208516545406360, 0⟩, ⟨421811841299354389620, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0088_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0088 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0088_first hr
  · exact w150D7Samples0088_second hr
  · exact w150D7Samples0088_third hr
  · exact w150D7Samples0088_fourth hr
  · exact w150D7Samples0088_fifth hr

theorem w150D7Charge0088_checked :
    blockCheck w150D7Packet0088 w150D7Samples0088 MeshSide.shared 20000000 w150D7Charge0088 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0088_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0088 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0088 b :=
  blockPrices_sound w150D7Charge0088_checked w150D7Charge0088_columns hb

theorem w150D7Charge0088_peak :
    packetPeaks w150D7Packet0088 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0088_checked w150D7Charge0088_columns (by decide)

def w150D7ChargePage006 : Component → Lanes × Lanes
  | .rough => (⟨31949930044095300000000, 0⟩, ⟨31949950432184860000000, 0⟩)
  | .score .first => (⟨0, 469594487873882398896608⟩, ⟨0, 469594191223699390137180⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 428125451832316368000000⟩, ⟨0, 428125179498241680000000⟩)
  | .residual .second => (⟨428125179498241680000000, 0⟩, ⟨428125451832316368000000, 0⟩)
  | .score .third => (⟨0, 189105335695926835265508⟩, ⟨0, 189105218627316346270380⟩)
  | .residual .third => (⟨189105218627316346270380, 0⟩, ⟨189105335695926835265508, 0⟩)
  | .score .fourth => (⟨978263304300546361800304, 0⟩, ⟨978263928574770406178342, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨308963161448216167935152, 0⟩, ⟨308963356766226717001630, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D7ChargePage006_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D7Page006.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7ChargePage006 b := by
  have h1 := w150D7Charge0081_price hb
  have h2 := w150D7Charge0082_price hb
  have h3 := w150D7Charge0083_price hb
  have h4 := w150D7Charge0084_price hb
  have h5 := w150D7Charge0085_price hb
  have h6 := w150D7Charge0086_price hb
  have h7 := w150D7Charge0087_price hb
  have h8 := w150D7Charge0088_price hb
  simp only [w150D7Page006, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D7ChargePage006_peak :
    packetPeaks (w150D7Page006.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D7Page006, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D7Charge0081_peak, w150D7Charge0082_peak, w150D7Charge0083_peak, w150D7Charge0084_peak, w150D7Charge0085_peak, w150D7Charge0086_peak, w150D7Charge0087_peak, w150D7Charge0088_peak]


end Goldbach.DS7.Finite
