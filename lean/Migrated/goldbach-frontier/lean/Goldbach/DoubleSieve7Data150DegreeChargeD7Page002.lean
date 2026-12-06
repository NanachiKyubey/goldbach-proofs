import Goldbach.DoubleSieve7Data150DegreeD7Page002
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD7Part0009
import Goldbach.DoubleSieve7Data150SamplesD7Part0010
import Goldbach.DoubleSieve7Data150SamplesD7Part0011
import Goldbach.DoubleSieve7Data150SamplesD7Part0012
import Goldbach.DoubleSieve7Data150SamplesD7Part0013

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Charge0017 : Component → Lanes × Lanes
  | .rough => (⟨828716469794060000000, 0⟩, ⟨828716685458040000000, 0⟩)
  | .score .first => (⟨0, 14008899961171601649978⟩, ⟨0, 14008896376126204228906⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 20598077801172240000000⟩, ⟨0, 20598072557850528000000⟩)
  | .residual .second => (⟨20598072557850528000000, 0⟩, ⟨20598077801172240000000, 0⟩)
  | .score .third => (⟨0, 7293723247325393780424⟩, ⟨0, 7293721415018989650096⟩)
  | .residual .third => (⟨7293721415018989650096, 0⟩, ⟨7293723247325393780424, 0⟩)
  | .score .fourth => (⟨32378746342609268236250, 0⟩, ⟨32378754736282279474254, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨10672991551664457835652, 0⟩, ⟨10672994273585811854196, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0017_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0017 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0017_first hr
  · exact w150D7Samples0017_second hr
  · exact w150D7Samples0017_third hr
  · exact w150D7Samples0017_fourth hr
  · exact w150D7Samples0017_fifth hr

theorem w150D7Charge0017_checked :
    blockCheck w150D7Packet0017 w150D7Samples0017 MeshSide.shared 20000000 w150D7Charge0017 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0017_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0017 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0017 b :=
  blockPrices_sound w150D7Charge0017_checked w150D7Charge0017_columns hb

theorem w150D7Charge0017_peak :
    packetPeaks w150D7Packet0017 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0017_checked w150D7Charge0017_columns (by decide)

def w150D7Charge0018 : Component → Lanes × Lanes
  | .rough => (⟨1036734047688660000000, 0⟩, ⟨1036734320054760000000, 0⟩)
  | .score .first => (⟨0, 17066258718948738735372⟩, ⟨0, 17066254235379285159702⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 24881623681314240000000⟩, ⟨0, 24881617144527840000000⟩)
  | .residual .second => (⟨24881617144527840000000, 0⟩, ⟨24881623681314240000000, 0⟩)
  | .score .third => (⟨0, 8626174450414223981856⟩, ⟨0, 8626172184185116359696⟩)
  | .residual .third => (⟨8626172184185116359696, 0⟩, ⟨8626174450414223981856, 0⟩)
  | .score .fourth => (⟨40259855197749781891206, 0⟩, ⟨40259865774637626196716, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨12930919824332114647164, 0⟩, ⟨12930923221485135538104, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0018_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0018 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0018_first hr
  · exact w150D7Samples0018_second hr
  · exact w150D7Samples0018_third hr
  · exact w150D7Samples0018_fourth hr
  · exact w150D7Samples0018_fifth hr

theorem w150D7Charge0018_checked :
    blockCheck w150D7Packet0018 w150D7Samples0018 MeshSide.shared 20000000 w150D7Charge0018 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0018_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0018 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0018 b :=
  blockPrices_sound w150D7Charge0018_checked w150D7Charge0018_columns hb

theorem w150D7Charge0018_peak :
    packetPeaks w150D7Packet0018 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0018_checked w150D7Charge0018_columns (by decide)

def w150D7Charge0019 : Component → Lanes × Lanes
  | .rough => (⟨104012338016260000000, 0⟩, ⟨104012374226680000000, 0⟩)
  | .score .first => (⟨0, 2358282254794793566576⟩, ⟨0, 2358281433792566095432⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3744445472160480000000⟩, ⟨0, 3744444168585360000000⟩)
  | .residual .second => (⟨3744444168585360000000, 0⟩, ⟨3744445472160480000000, 0⟩)
  | .score .third => (⟨0, 1566854429181168124208⟩, ⟨0, 1566853883703215319656⟩)
  | .residual .third => (⟨1566853883703215319656, 0⟩, ⟨1566854429181168124208, 0⟩)
  | .score .fourth => (⟨4385855243615549059076, 0⟩, ⟨4385856770488836011768, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1890023005450393975424, 0⟩, ⟨1890023663435092159232, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0019_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0019 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0019_first hr
  · exact w150D7Samples0019_second hr
  · exact w150D7Samples0019_third hr
  · exact w150D7Samples0019_fourth hr
  · exact w150D7Samples0019_fifth hr

theorem w150D7Charge0019_checked :
    blockCheck w150D7Packet0019 w150D7Samples0019 MeshSide.shared 20000000 w150D7Charge0019 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0019_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0019 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0019 b :=
  blockPrices_sound w150D7Charge0019_checked w150D7Charge0019_columns hb

theorem w150D7Charge0019_peak :
    packetPeaks w150D7Packet0019 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0019_checked w150D7Charge0019_columns (by decide)

def w150D7Charge0020 : Component → Lanes × Lanes
  | .rough => (⟨132482818243300000000, 0⟩, ⟨132482876469300000000, 0⟩)
  | .score .first => (⟨0, 2839212108036565635150⟩, ⟨0, 2839210860207649112150⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4451424649368480000000⟩, ⟨0, 4451422692974880000000⟩)
  | .residual .second => (⟨4451422692974880000000, 0⟩, ⟨4451424649368480000000, 0⟩)
  | .score .third => (⟨0, 1817055325968133693680⟩, ⟨0, 1817054527375393036080⟩)
  | .residual .third => (⟨1817054527375393036080, 0⟩, ⟨1817055325968133693680, 0⟩)
  | .score .fourth => (⟨5498039063573760068470, 0⟩, ⟨5498041479953685861870, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2256376217046488947900, 0⟩, ⟨2256377208720453585900, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0020_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0020 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0020_first hr
  · exact w150D7Samples0020_second hr
  · exact w150D7Samples0020_third hr
  · exact w150D7Samples0020_fourth hr
  · exact w150D7Samples0020_fifth hr

theorem w150D7Charge0020_checked :
    blockCheck w150D7Packet0020 w150D7Samples0020 MeshSide.shared 20000000 w150D7Charge0020 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0020_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0020 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0020 b :=
  blockPrices_sound w150D7Charge0020_checked w150D7Charge0020_columns hb

theorem w150D7Charge0020_peak :
    packetPeaks w150D7Packet0020 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0020_checked w150D7Charge0020_columns (by decide)

def w150D7Charge0021 : Component → Lanes × Lanes
  | .rough => (⟨218243354767900000000, 0⟩, ⟨218243371002160000000, 0⟩)
  | .score .first => (⟨0, 4406001450474270912048⟩, ⟨0, 4406001122729273302620⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6809193175267392000000⟩, ⟨0, 6809192668758480000000⟩)
  | .residual .second => (⟨6809192668758480000000, 0⟩, ⟨6809193175267392000000, 0⟩)
  | .score .third => (⟨0, 2698945844007643627936⟩, ⟨0, 2698945643243751664840⟩)
  | .residual .third => (⟨2698945643243751664840, 0⟩, ⟨2698945844007643627936, 0⟩)
  | .score .fourth => (⟨8911607115817145650680, 0⟩, ⟨8911607778716353234272, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3468276166109495026440, 0⟩, ⟨3468276424100841852576, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0021_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0021 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0021_first hr
  · exact w150D7Samples0021_second hr
  · exact w150D7Samples0021_third hr
  · exact w150D7Samples0021_fourth hr
  · exact w150D7Samples0021_fifth hr

theorem w150D7Charge0021_checked :
    blockCheck w150D7Packet0021 w150D7Samples0021 MeshSide.shared 20000000 w150D7Charge0021 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0021_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0021 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0021 b :=
  blockPrices_sound w150D7Charge0021_checked w150D7Charge0021_columns hb

theorem w150D7Charge0021_peak :
    packetPeaks w150D7Packet0021 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0021_checked w150D7Charge0021_columns (by decide)

def w150D7Charge0022 : Component → Lanes × Lanes
  | .rough => (⟨157825410475520000000, 0⟩, ⟨157825487509680000000, 0⟩)
  | .score .first => (⟨0, 3186256350863351965104⟩, ⟨0, 3186254795660922963456⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4924155210302016000000⟩, ⟨0, 4924152806836224000000⟩)
  | .residual .second => (⟨4924152806836224000000, 0⟩, ⟨4924155210302016000000, 0⟩)
  | .score .third => (⟨0, 1951777236746014458528⟩, ⟨0, 1951776284089239483392⟩)
  | .residual .third => (⟨1951776284089239483392, 0⟩, ⟨1951777236746014458528, 0⟩)
  | .score .fourth => (⟨6444540098580246211584, 0⟩, ⟨6444543244143001820256, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2508127269858136937472, 0⟩, ⟨2508128494068337465248, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0022_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0022 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0022_first hr
  · exact w150D7Samples0022_second hr
  · exact w150D7Samples0022_third hr
  · exact w150D7Samples0022_fourth hr
  · exact w150D7Samples0022_fifth hr

theorem w150D7Charge0022_checked :
    blockCheck w150D7Packet0022 w150D7Samples0022 MeshSide.shared 20000000 w150D7Charge0022 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0022_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0022 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0022 b :=
  blockPrices_sound w150D7Charge0022_checked w150D7Charge0022_columns hb

theorem w150D7Charge0022_peak :
    packetPeaks w150D7Packet0022 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0022_checked w150D7Charge0022_columns (by decide)

def w150D7Charge0023 : Component → Lanes × Lanes
  | .rough => (⟨253236731355460000000, 0⟩, ⟨253236751251820000000, 0⟩)
  | .score .first => (⟨0, 4797866564788369654582⟩, ⟨0, 4797866187828548723746⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7293218436052416000000⟩, ⟨0, 7293217863037248000000⟩)
  | .residual .second => (⟨7293217863037248000000, 0⟩, ⟨7293218436052416000000, 0⟩)
  | .score .third => (⟨0, 2790152801001304690112⟩, ⟨0, 2790152581783974230336⟩)
  | .residual .third => (⟨2790152581783974230336, 0⟩, ⟨2790152801001304690112, 0⟩)
  | .score .fourth => (⟨10171679385692556461450, 0⟩, ⟨10171680184863331487150, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3735774648223153158932, 0⟩, ⟨3735774941736329079644, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0023_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0023 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0023_first hr
  · exact w150D7Samples0023_second hr
  · exact w150D7Samples0023_third hr
  · exact w150D7Samples0023_fourth hr
  · exact w150D7Samples0023_fifth hr

theorem w150D7Charge0023_checked :
    blockCheck w150D7Packet0023 w150D7Samples0023 MeshSide.shared 20000000 w150D7Charge0023 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0023_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0023 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0023 b :=
  blockPrices_sound w150D7Charge0023_checked w150D7Charge0023_columns hb

theorem w150D7Charge0023_peak :
    packetPeaks w150D7Packet0023 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0023_checked w150D7Charge0023_columns (by decide)

def w150D7Charge0024 : Component → Lanes × Lanes
  | .rough => (⟨301240467091180000000, 0⟩, ⟨301240485073660000000, 0⟩)
  | .score .first => (⟨0, 5333120097053330504384⟩, ⟨0, 5333119778693978973632⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7952748805944624000000⟩, ⟨0, 7952748331207152000000⟩)
  | .residual .second => (⟨7952748331207152000000, 0⟩, ⟨7952748805944624000000, 0⟩)
  | .score .third => (⟨0, 2912767632359382483576⟩, ⟨0, 2912767458482402831448⟩)
  | .residual .third => (⟨2912767458482402831448, 0⟩, ⟨2912767632359382483576, 0⟩)
  | .score .fourth => (⟨11899003209700990040644, 0⟩, ⟨11899003920009234163828, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4100613204995562493264, 0⟩, ⟨4100613449780719210768, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0024_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0024 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0024_first hr
  · exact w150D7Samples0024_second hr
  · exact w150D7Samples0024_third hr
  · exact w150D7Samples0024_fourth hr
  · exact w150D7Samples0024_fifth hr

theorem w150D7Charge0024_checked :
    blockCheck w150D7Packet0024 w150D7Samples0024 MeshSide.shared 20000000 w150D7Charge0024 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0024_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0024 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0024 b :=
  blockPrices_sound w150D7Charge0024_checked w150D7Charge0024_columns hb

theorem w150D7Charge0024_peak :
    packetPeaks w150D7Packet0024 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0024_checked w150D7Charge0024_columns (by decide)

def w150D7Charge0025 : Component → Lanes × Lanes
  | .rough => (⟨221371581051760000000, 0⟩, ⟨221371688420840000000, 0⟩)
  | .score .first => (⟨0, 4194145664145435024884⟩, ⟨0, 4194143629912581864376⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6375504626520192000000⟩, ⟨0, 6375501534290688000000⟩)
  | .residual .second => (⟨6375501534290688000000, 0⟩, ⟨6375504626520192000000, 0⟩)
  | .score .third => (⟨0, 2439064762347979759744⟩, ⟨0, 2439063579359579292416⟩)
  | .residual .third => (⟨2439063579359579292416, 0⟩, ⟨2439064762347979759744, 0⟩)
  | .score .fourth => (⟨8891762010629059986200, 0⟩, ⟨8891766323288806663300, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3265696630594309113392, 0⟩, ⟨3265698214514165131528, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0025_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0025 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0025_first hr
  · exact w150D7Samples0025_second hr
  · exact w150D7Samples0025_third hr
  · exact w150D7Samples0025_fourth hr
  · exact w150D7Samples0025_fifth hr

theorem w150D7Charge0025_checked :
    blockCheck w150D7Packet0025 w150D7Samples0025 MeshSide.shared 20000000 w150D7Charge0025 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0025_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0025 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0025 b :=
  blockPrices_sound w150D7Charge0025_checked w150D7Charge0025_columns hb

theorem w150D7Charge0025_peak :
    packetPeaks w150D7Packet0025 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0025_checked w150D7Charge0025_columns (by decide)

def w150D7Charge0026 : Component → Lanes × Lanes
  | .rough => (⟨317223819977280000000, 0⟩, ⟨317223847469200000000, 0⟩)
  | .score .first => (⟨0, 5616087345593305038080⟩, ⟨0, 5616086858880136246272⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 8374709573186880000000⟩, ⟨0, 8374708847400192000000⟩)
  | .residual .second => (⟨8374708847400192000000, 0⟩, ⟨8374709573186880000000, 0⟩)
  | .score .third => (⟨0, 3067314656908938297120⟩, ⟨0, 3067314391082866785408⟩)
  | .residual .third => (⟨3067314391082866785408, 0⟩, ⟨3067314656908938297120, 0⟩)
  | .score .fourth => (⟨12530345901238915641024, 0⟩, ⟨12530346987170190013360, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4318185394209461708544, 0⟩, ⟨4318185768441155316160, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0026_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0026 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0026_first hr
  · exact w150D7Samples0026_second hr
  · exact w150D7Samples0026_third hr
  · exact w150D7Samples0026_fourth hr
  · exact w150D7Samples0026_fifth hr

theorem w150D7Charge0026_checked :
    blockCheck w150D7Packet0026 w150D7Samples0026 MeshSide.shared 20000000 w150D7Charge0026 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0026_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0026 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0026 b :=
  blockPrices_sound w150D7Charge0026_checked w150D7Charge0026_columns hb

theorem w150D7Charge0026_peak :
    packetPeaks w150D7Packet0026 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0026_checked w150D7Charge0026_columns (by decide)

def w150D7Charge0027 : Component → Lanes × Lanes
  | .rough => (⟨317828478685980000000, 0⟩, ⟨317828503673560000000, 0⟩)
  | .score .first => (⟨0, 5231951298441458883732⟩, ⟨0, 5231950887107043893106⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7627884088165440000000⟩, ⟨0, 7627883488463520000000⟩)
  | .residual .second => (⟨7627883488463520000000, 0⟩, ⟨7627884088165440000000, 0⟩)
  | .score .third => (⟨0, 2644500201225550023136⟩, ⟨0, 2644499993315750951088⟩)
  | .residual .third => (⟨2644499993315750951088, 0⟩, ⟨2644500201225550023136, 0⟩)
  | .score .fourth => (⟨12342344266734570615618, 0⟩, ⟨12342345237085987919796, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3964193695519555089492, 0⟩, ⟨3964194007183278591624, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0027_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0027 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0027_first hr
  · exact w150D7Samples0027_second hr
  · exact w150D7Samples0027_third hr
  · exact w150D7Samples0027_fourth hr
  · exact w150D7Samples0027_fifth hr

theorem w150D7Charge0027_checked :
    blockCheck w150D7Packet0027 w150D7Samples0027 MeshSide.shared 20000000 w150D7Charge0027 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0027_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0027 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0027 b :=
  blockPrices_sound w150D7Charge0027_checked w150D7Charge0027_columns hb

theorem w150D7Charge0027_peak :
    packetPeaks w150D7Packet0027 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0027_checked w150D7Charge0027_columns (by decide)

def w150D7Charge0028 : Component → Lanes × Lanes
  | .rough => (⟨238660252884260000000, 0⟩, ⟨238660273303900000000, 0⟩)
  | .score .first => (⟨0, 3632229648499560163300⟩, ⟨0, 3632229337728015352220⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5155061903364240000000⟩, ⟨0, 5155061462300016000000⟩)
  | .residual .second => (⟨5155061462300016000000, 0⟩, ⟨5155061903364240000000, 0⟩)
  | .score .third => (⟨0, 1663893507238207129640⟩, ⟨0, 1663893364876405788376⟩)
  | .residual .third => (⟨1663893364876405788376, 0⟩, ⟨1663893507238207129640, 0⟩)
  | .score .fourth => (⟨9108870073337235379024, 0⟩, ⟨9108870852687149981360, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2704752397514008941160, 0⟩, ⟨2704752628931136757400, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0028_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0028 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0028_first hr
  · exact w150D7Samples0028_second hr
  · exact w150D7Samples0028_third hr
  · exact w150D7Samples0028_fourth hr
  · exact w150D7Samples0028_fifth hr

theorem w150D7Charge0028_checked :
    blockCheck w150D7Packet0028 w150D7Samples0028 MeshSide.shared 20000000 w150D7Charge0028 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0028_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0028 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0028 b :=
  blockPrices_sound w150D7Charge0028_checked w150D7Charge0028_columns hb

theorem w150D7Charge0028_peak :
    packetPeaks w150D7Packet0028 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0028_checked w150D7Charge0028_columns (by decide)

def w150D7Charge0029 : Component → Lanes × Lanes
  | .rough => (⟨195925026967680000000, 0⟩, ⟨195925115658980000000, 0⟩)
  | .score .first => (⟨0, 3712030568137208672498⟩, ⟨0, 3712028887776752482368⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5642643330978624000000⟩, ⟨0, 5642640776669184000000⟩)
  | .residual .second => (⟨5642640776669184000000, 0⟩, ⟨5642643330978624000000, 0⟩)
  | .score .third => (⟨0, 2158695400806200335168⟩, ⟨0, 2158694423608862681088⟩)
  | .residual .third => (⟨2158694423608862681088, 0⟩, ⟨2158695400806200335168, 0⟩)
  | .score .fourth => (⟨7869658352014740321600, 0⟩, ⟨7869661914450027933850, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2890306413215025392256, 0⟩, ⟨2890307721598324625716, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0029_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0029 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0029_first hr
  · exact w150D7Samples0029_second hr
  · exact w150D7Samples0029_third hr
  · exact w150D7Samples0029_fourth hr
  · exact w150D7Samples0029_fifth hr

theorem w150D7Charge0029_checked :
    blockCheck w150D7Packet0029 w150D7Samples0029 MeshSide.shared 20000000 w150D7Charge0029 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0029_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0029 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0029 b :=
  blockPrices_sound w150D7Charge0029_checked w150D7Charge0029_columns hb

theorem w150D7Charge0029_peak :
    packetPeaks w150D7Packet0029 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0029_checked w150D7Charge0029_columns (by decide)

def w150D7Charge0030 : Component → Lanes × Lanes
  | .rough => (⟨291589156671080000000, 0⟩, ⟨291589177629040000000, 0⟩)
  | .score .first => (⟨0, 5162254678073682404096⟩, ⟨0, 5162254307036842379392⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7697954289406656000000⟩, ⟨0, 7697953736116512000000⟩)
  | .residual .second => (⟨7697953736116512000000, 0⟩, ⟨7697954289406656000000, 0⟩)
  | .score .third => (⟨0, 2819446789618858194144⟩, ⟨0, 2819446586971237595088⟩)
  | .residual .third => (⟨2819446586971237595088, 0⟩, ⟨2819446789618858194144, 0⟩)
  | .score .fourth => (⟨11517776295616335403064, 0⟩, ⟨11517777123456086538832, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3969235467680494834784, 0⟩, ⟨3969235752969149296192, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0030_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0030 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0030_first hr
  · exact w150D7Samples0030_second hr
  · exact w150D7Samples0030_third hr
  · exact w150D7Samples0030_fourth hr
  · exact w150D7Samples0030_fifth hr

theorem w150D7Charge0030_checked :
    blockCheck w150D7Packet0030 w150D7Samples0030 MeshSide.shared 20000000 w150D7Charge0030 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0030_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0030 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0030 b :=
  blockPrices_sound w150D7Charge0030_checked w150D7Charge0030_columns hb

theorem w150D7Charge0030_peak :
    packetPeaks w150D7Packet0030 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0030_checked w150D7Charge0030_columns (by decide)

def w150D7Charge0031 : Component → Lanes × Lanes
  | .rough => (⟨311159653504420000000, 0⟩, ⟨311159674109460000000, 0⟩)
  | .score .first => (⟨0, 5122171995787049577462⟩, ⟨0, 5122171656596056521774⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7467832178627040000000⟩, ⟨0, 7467831684106080000000⟩)
  | .residual .second => (⟨7467831684106080000000, 0⟩, ⟨7467832178627040000000, 0⟩)
  | .score .third => (⟨0, 2589012034115419132176⟩, ⟨0, 2589011862670656323152⟩)
  | .residual .third => (⟨2589011862670656323152, 0⟩, ⟨2589012034115419132176, 0⟩)
  | .score .fourth => (⟨12083371450372180253022, 0⟩, ⟨12083372250534891792486, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3881015136912848434668, 0⟩, ⟨3881015393914266311484, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0031_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0031 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0031_first hr
  · exact w150D7Samples0031_second hr
  · exact w150D7Samples0031_third hr
  · exact w150D7Samples0031_fourth hr
  · exact w150D7Samples0031_fifth hr

theorem w150D7Charge0031_checked :
    blockCheck w150D7Packet0031 w150D7Samples0031 MeshSide.shared 20000000 w150D7Charge0031 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0031_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0031 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0031 b :=
  blockPrices_sound w150D7Charge0031_checked w150D7Charge0031_columns hb

theorem w150D7Charge0031_peak :
    packetPeaks w150D7Packet0031 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0031_checked w150D7Charge0031_columns (by decide)

def w150D7Charge0032 : Component → Lanes × Lanes
  | .rough => (⟨259624557515980000000, 0⟩, ⟨259624920316200000000, 0⟩)
  | .score .first => (⟨0, 4596363864888969290880⟩, ⟨0, 4596357441923795721152⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6854097896347680000000⟩, ⟨0, 6854088318421872000000⟩)
  | .residual .second => (⟨6854088318421872000000, 0⟩, ⟨6854097896347680000000, 0⟩)
  | .score .third => (⟨0, 2510376599167926826320⟩, ⟨0, 2510373091164221512728⟩)
  | .residual .third => (⟨2510373091164221512728, 0⟩, ⟨2510376599167926826320, 0⟩)
  | .score .fourth => (⟨10255174123949218752484, 0⟩, ⟨10255188454563640995960, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3534119765419552548304, 0⟩, ⟨3534124704010264721760, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D7Charge0032_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D7Samples0032 := by
  intro row hr i hi
  cases i
  · exact w150D7Samples0032_first hr
  · exact w150D7Samples0032_second hr
  · exact w150D7Samples0032_third hr
  · exact w150D7Samples0032_fourth hr
  · exact w150D7Samples0032_fifth hr

theorem w150D7Charge0032_checked :
    blockCheck w150D7Packet0032 w150D7Samples0032 MeshSide.shared 20000000 w150D7Charge0032 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D7Charge0032_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D7Packet0032 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7Charge0032 b :=
  blockPrices_sound w150D7Charge0032_checked w150D7Charge0032_columns hb

theorem w150D7Charge0032_peak :
    packetPeaks w150D7Packet0032 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D7Charge0032_checked w150D7Charge0032_columns (by decide)

def w150D7ChargePage002 : Component → Lanes × Lanes
  | .rough => (⟨5185874164690780000000, 0⟩, ⟨5185875551627280000000, 0⟩)
  | .score .first => (⟨0, 91263132569697691678126⟩, ⟨0, 91263107797379653020304⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 135850575118178640000000⟩, ⟨0, 135850538081545776000000⟩)
  | .residual .second => (⟨135850538081545776000000, 0⟩, ⟨135850575118178640000000, 0⟩)
  | .score .third => (⟨0, 49549754918432344537768⟩, ⟨0, 49549741270931663504888⟩)
  | .residual .third => (⟨49549741270931663504888, 0⟩, ⟨49549754918432344537768, 0⟩)
  | .score .fourth => (⟨204548628131231553971396, 0⟩, ⟨204548683032331130089058, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨70090606788745059084848, 0⟩, ⟨70090625868474461497532, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D7ChargePage002_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D7Page002.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D7ChargePage002 b := by
  have h1 := w150D7Charge0017_price hb
  have h2 := w150D7Charge0018_price hb
  have h3 := w150D7Charge0019_price hb
  have h4 := w150D7Charge0020_price hb
  have h5 := w150D7Charge0021_price hb
  have h6 := w150D7Charge0022_price hb
  have h7 := w150D7Charge0023_price hb
  have h8 := w150D7Charge0024_price hb
  have h9 := w150D7Charge0025_price hb
  have h10 := w150D7Charge0026_price hb
  have h11 := w150D7Charge0027_price hb
  have h12 := w150D7Charge0028_price hb
  have h13 := w150D7Charge0029_price hb
  have h14 := w150D7Charge0030_price hb
  have h15 := w150D7Charge0031_price hb
  have h16 := w150D7Charge0032_price hb
  simp only [w150D7Page002, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D7ChargePage002_peak :
    packetPeaks (w150D7Page002.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D7Page002, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D7Charge0017_peak, w150D7Charge0018_peak, w150D7Charge0019_peak, w150D7Charge0020_peak, w150D7Charge0021_peak, w150D7Charge0022_peak, w150D7Charge0023_peak, w150D7Charge0024_peak, w150D7Charge0025_peak, w150D7Charge0026_peak, w150D7Charge0027_peak, w150D7Charge0028_peak, w150D7Charge0029_peak, w150D7Charge0030_peak, w150D7Charge0031_peak, w150D7Charge0032_peak]


end Goldbach.DS7.Finite
