import Goldbach.DoubleSieve7Data150DegreeD5Page014
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0042
import Goldbach.DoubleSieve7Data150SamplesD5Part0043
import Goldbach.DoubleSieve7Data150SamplesD5Part0044

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0209 : Component → Lanes × Lanes
  | .rough => (⟨43035425274715520000000, 0⟩, ⟨43035430245253620000000, 0⟩)
  | .score .first => (⟨3808265046541791286392, 7774816033579265031200⟩, ⟨3808265056716676392820, 7774814892172574240960⟩)
  | .residual .first => (⟨3808265046541791286392, 0⟩, ⟨3808265056716676392820, 0⟩)
  | .score .second => (⟨208882301766040880000000, 0⟩, ⟨208882332431678600000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨220026095076663344513480, 1851477099204486256384⟩, ⟨220026127378301460913100, 1851477093935896083330⟩)
  | .residual .third => (⟨5659742140477687369722, 0⟩, ⟨5659742155921162649204, 0⟩)
  | .score .fourth => (⟨0, 204390235883757405089572⟩, ⟨0, 204390205877597069361232⟩)
  | .residual .fourth => (⟨204390205877597069361232, 0⟩, ⟨204390235883757405089572, 0⟩)
  | .score .fifth => (⟨32142320967461494347386, 0⟩, ⟨32142323395573513652700, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0209_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0209 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0209_first hr
  · exact w150D5Samples0209_second hr
  · exact w150D5Samples0209_third hr
  · exact w150D5Samples0209_fourth hr
  · exact w150D5Samples0209_fifth hr

theorem w150D5Charge0209_checked :
    blockCheck w150D5Packet0209 w150D5Samples0209 MeshSide.shared 20000000 w150D5Charge0209 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0209_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0209 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0209 b :=
  blockPrices_sound w150D5Charge0209_checked w150D5Charge0209_columns hb

theorem w150D5Charge0209_peak :
    packetPeaks w150D5Packet0209 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0209_checked w150D5Charge0209_columns (by decide)

def w150D5Charge0210 : Component → Lanes × Lanes
  | .rough => (⟨46140401244179700000000, 0⟩, ⟨46140458504426440000000, 0⟩)
  | .score .first => (⟨318529505677328064444, 9715550742869321793296⟩, ⟨318529605759507142230, 9715537821828870904656⟩)
  | .residual .first => (⟨318529505677328064444, 0⟩, ⟨318529605759507142230, 0⟩)
  | .score .second => (⟨286070487713914140000000, 0⟩, ⟨286070842727443928000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨302583072645656901956358, 0⟩, ⟨302583446992038578056298, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 279918769289398134819616⟩, ⟨0, 279918421910583181552080⟩)
  | .residual .fourth => (⟨279918421910583181552080, 0⟩, ⟨279918769289398134819616, 0⟩)
  | .score .fifth => (⟨22257756630932341131942, 0⟩, ⟨22257784252811814380376, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0210_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0210 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0210_first hr
  · exact w150D5Samples0210_second hr
  · exact w150D5Samples0210_third hr
  · exact w150D5Samples0210_fourth hr
  · exact w150D5Samples0210_fifth hr

theorem w150D5Charge0210_checked :
    blockCheck w150D5Packet0210 w150D5Samples0210 MeshSide.shared 20000000 w150D5Charge0210 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0210_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0210 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0210 b :=
  blockPrices_sound w150D5Charge0210_checked w150D5Charge0210_columns hb

theorem w150D5Charge0210_peak :
    packetPeaks w150D5Packet0210 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0210_checked w150D5Charge0210_columns (by decide)

def w150D5Charge0211 : Component → Lanes × Lanes
  | .rough => (⟨2111912581636280000000, 0⟩, ⟨2111914467013760000000, 0⟩)
  | .score .first => (⟨239831849780486733382, 0⟩, ⟨239832043215307589414, 0⟩)
  | .residual .first => (⟨239831849780486733382, 0⟩, ⟨239832043215307589414, 0⟩)
  | .score .second => (⟨13093858006144936000000, 0⟩, ⟨13093869695485312000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨13313218924228777996184, 0⟩, ⟨13313230870238659622158, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨12579371208718907103008, 0⟩, ⟨12579380723173345870336, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨32043462011902500042076, 0⟩, ⟨32043488522027632465120, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0211_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0211 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0211_first hr
  · exact w150D5Samples0211_second hr
  · exact w150D5Samples0211_third hr
  · exact w150D5Samples0211_fourth hr
  · exact w150D5Samples0211_fifth hr

theorem w150D5Charge0211_checked :
    blockCheck w150D5Packet0211 w150D5Samples0211 MeshSide.shared 20000000 w150D5Charge0211 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0211_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0211 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0211 b :=
  blockPrices_sound w150D5Charge0211_checked w150D5Charge0211_columns hb

theorem w150D5Charge0211_peak :
    packetPeaks w150D5Packet0211 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0211_checked w150D5Charge0211_columns (by decide)

def w150D5Charge0212 : Component → Lanes × Lanes
  | .rough => (⟨685438037392318440000000, 0⟩, ⟨685438337641151420000000, 0⟩)
  | .score .first => (⟨308998856354923462801544, 0⟩, ⟨308998993530810363714800, 0⟩)
  | .residual .first => (⟨308998856354923462801544, 0⟩, ⟨308998993530810363714800, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 638601399227834137674468⟩, ⟨0, 638601115729476470826218⟩)
  | .residual .third => (⟨947599972084399933627762, 0⟩, ⟨947600392758644501389268, 0⟩)
  | .score .fourth => (⟨1092451125529569136599262, 0⟩, ⟨1092451605118994024121108, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1383547674384932372579982, 0⟩, ⟨1383548285018440689572670, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0212_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0212 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0212_first hr
  · exact w150D5Samples0212_second hr
  · exact w150D5Samples0212_third hr
  · exact w150D5Samples0212_fourth hr
  · exact w150D5Samples0212_fifth hr

theorem w150D5Charge0212_checked :
    blockCheck w150D5Packet0212 w150D5Samples0212 MeshSide.shared 20000000 w150D5Charge0212 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0212_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0212 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0212 b :=
  blockPrices_sound w150D5Charge0212_checked w150D5Charge0212_columns hb

theorem w150D5Charge0212_peak :
    packetPeaks w150D5Packet0212 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0212_checked w150D5Charge0212_columns (by decide)

def w150D5Charge0213 : Component → Lanes × Lanes
  | .rough => (⟨206835178293993460000000, 0⟩, ⟨206835258630542240000000, 0⟩)
  | .score .first => (⟨22806407082578615413440, 129608332645655208⟩, ⟨22806412540342504107200, 129608264622320256⟩)
  | .residual .first => (⟨22806407082578615413440, 0⟩, ⟨22806412540342504107200, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 47133775128551943377902⟩, ⟨0, 47133763849008099777496⟩)
  | .residual .third => (⟨69940170931586715190936, 0⟩, ⟨69940187668894447485102, 0⟩)
  | .score .fourth => (⟨40755263849538497704754, 0⟩, ⟨40755277714522613722730, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨264803676646238485695856, 0⟩, ⟨264803769088123637229136, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0213_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0213 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0213_first hr
  · exact w150D5Samples0213_second hr
  · exact w150D5Samples0213_third hr
  · exact w150D5Samples0213_fourth hr
  · exact w150D5Samples0213_fifth hr

theorem w150D5Charge0213_checked :
    blockCheck w150D5Packet0213 w150D5Samples0213 MeshSide.shared 20000000 w150D5Charge0213 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0213_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0213 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0213 b :=
  blockPrices_sound w150D5Charge0213_checked w150D5Charge0213_columns hb

theorem w150D5Charge0213_peak :
    packetPeaks w150D5Packet0213 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0213_checked w150D5Charge0213_columns (by decide)

def w150D5Charge0214 : Component → Lanes × Lanes
  | .rough => (⟨1944561512394651820000000, 0⟩, ⟨1944562663963490680000000, 0⟩)
  | .score .first => (⟨0, 2333475196756188816⟩, ⟨0, 2333473814873582184⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 2527931463152537884⟩, ⟨0, 2527929966113047366⟩)
  | .residual .third => (⟨2527929966113047366, 0⟩, ⟨2527931463152537884, 0⟩)
  | .score .fourth => (⟨259276164693628505767880, 0⟩, ⟨259276318236908066327120, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1833142804682068017878368, 0⟩, ⟨1833143890268776176413632, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0214_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0214 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0214_first hr
  · exact w150D5Samples0214_second hr
  · exact w150D5Samples0214_third hr
  · exact w150D5Samples0214_fourth hr
  · exact w150D5Samples0214_fifth hr

theorem w150D5Charge0214_checked :
    blockCheck w150D5Packet0214 w150D5Samples0214 MeshSide.shared 20000000 w150D5Charge0214 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0214_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0214 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0214 b :=
  blockPrices_sound w150D5Charge0214_checked w150D5Charge0214_columns hb

theorem w150D5Charge0214_peak :
    packetPeaks w150D5Packet0214 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0214_checked w150D5Charge0214_columns (by decide)

def w150D5Charge0215 : Component → Lanes × Lanes
  | .rough => (⟨219076188699373400000000, 0⟩, ⟨219076262852939920000000, 0⟩)
  | .score .first => (⟨0, 50556316809078086514368⟩, ⟨0, 50556299696629879267360⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨104482210251644820800120, 0⟩, ⟨104482245617097241938256, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨153353332089561380, 0⟩, ⟨153353383997057944, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨108592386258309244906880, 0⟩, ⟨108592423014986388953344, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0215_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0215 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0215_first hr
  · exact w150D5Samples0215_second hr
  · exact w150D5Samples0215_third hr
  · exact w150D5Samples0215_fourth hr
  · exact w150D5Samples0215_fifth hr

theorem w150D5Charge0215_checked :
    blockCheck w150D5Packet0215 w150D5Samples0215 MeshSide.shared 20000000 w150D5Charge0215 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0215_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0215 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0215 b :=
  blockPrices_sound w150D5Charge0215_checked w150D5Charge0215_columns hb

theorem w150D5Charge0215_peak :
    packetPeaks w150D5Packet0215 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0215_checked w150D5Charge0215_columns (by decide)

def w150D5Charge0216 : Component → Lanes × Lanes
  | .rough => (⟨1079644531164196840000000, 0⟩, ⟨1079644598197430480000000, 0⟩)
  | .score .first => (⟨17216253056209013917160, 1192275371493806400⟩, ⟨17216254425705352889824, 1192275299270953368⟩)
  | .residual .first => (⟨17216253056209013917160, 0⟩, ⟨17216254425705352889824, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 10596083227691270676736⟩, ⟨0, 10596082384832251031222⟩)
  | .residual .third => (⟨27812335441041264948382, 0⟩, ⟨27812337653396623566560, 0⟩)
  | .score .fourth => (⟨729309439966049781464560, 0⟩, ⟨729309495467013859620320, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1732998941444637447740306, 0⟩, ⟨1732999061530065799623448, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0216_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0216 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0216_first hr
  · exact w150D5Samples0216_second hr
  · exact w150D5Samples0216_third hr
  · exact w150D5Samples0216_fourth hr
  · exact w150D5Samples0216_fifth hr

theorem w150D5Charge0216_checked :
    blockCheck w150D5Packet0216 w150D5Samples0216 MeshSide.shared 20000000 w150D5Charge0216 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0216_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0216 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0216 b :=
  blockPrices_sound w150D5Charge0216_checked w150D5Charge0216_columns hb

theorem w150D5Charge0216_peak :
    packetPeaks w150D5Packet0216 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0216_checked w150D5Charge0216_columns (by decide)

def w150D5Charge0217 : Component → Lanes × Lanes
  | .rough => (⟨250338772203933220000000, 0⟩, ⟨250338862554193680000000, 0⟩)
  | .score .first => (⟨0, 57770799447176297211072⟩, ⟨0, 57770778597010550752688⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨119392017849289798362196, 0⟩, ⟨119392060939298647414224, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨175237140542753254, 0⟩, ⟨175237203787935576, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨124088723690116671075904, 0⟩, ⟨124088768475222896722176, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0217_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0217 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0217_first hr
  · exact w150D5Samples0217_second hr
  · exact w150D5Samples0217_third hr
  · exact w150D5Samples0217_fourth hr
  · exact w150D5Samples0217_fifth hr

theorem w150D5Charge0217_checked :
    blockCheck w150D5Packet0217 w150D5Samples0217 MeshSide.shared 20000000 w150D5Charge0217 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0217_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0217 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0217 b :=
  blockPrices_sound w150D5Charge0217_checked w150D5Charge0217_columns hb

theorem w150D5Charge0217_peak :
    packetPeaks w150D5Packet0217 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0217_checked w150D5Charge0217_columns (by decide)

def w150D5Charge0218 : Component → Lanes × Lanes
  | .rough => (⟨9831942028584980000000, 0⟩, ⟨9831943252560380000000, 0⟩)
  | .score .first => (⟨526011908571729001652, 97248798114543347280⟩, ⟨526011969365104915632, 97248784177853773200⟩)
  | .residual .first => (⟨526011908571729001652, 0⟩, ⟨526011969365104915632, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨6365678448732451567658, 0⟩, ⟨6365679215457311931558, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨21491171521408820009486, 0⟩, ⟨21491174601301036792266, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨31132438189935513267634, 0⟩, ⟨31132442559794791349974, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0218_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0218 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0218_first hr
  · exact w150D5Samples0218_second hr
  · exact w150D5Samples0218_third hr
  · exact w150D5Samples0218_fourth hr
  · exact w150D5Samples0218_fifth hr

theorem w150D5Charge0218_checked :
    blockCheck w150D5Packet0218 w150D5Samples0218 MeshSide.shared 20000000 w150D5Charge0218 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0218_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0218 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0218 b :=
  blockPrices_sound w150D5Charge0218_checked w150D5Charge0218_columns hb

theorem w150D5Charge0218_peak :
    packetPeaks w150D5Packet0218 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0218_checked w150D5Charge0218_columns (by decide)

def w150D5Charge0219 : Component → Lanes × Lanes
  | .rough => (⟨10617370595238220000000, 0⟩, ⟨10617371667963980000000, 0⟩)
  | .score .first => (⟨881123409104889941058, 0⟩, ⟨881123525347414999892, 0⟩)
  | .residual .first => (⟨881123409104889941058, 0⟩, ⟨881123525347414999892, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4191929141212598509220, 10646110474565627838618⟩, ⟨4191929150661263567864, 10646103352349403603036⟩)
  | .residual .third => (⟨10814086271837292541204, 0⟩, ⟨10814093508688613513442, 0⟩)
  | .score .fourth => (⟨83100919665168740959350, 0⟩, ⟨83100934255918502122764, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨106461596795782134446160, 0⟩, ⟨106461614929092947437950, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0219_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0219 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0219_first hr
  · exact w150D5Samples0219_second hr
  · exact w150D5Samples0219_third hr
  · exact w150D5Samples0219_fourth hr
  · exact w150D5Samples0219_fifth hr

theorem w150D5Charge0219_checked :
    blockCheck w150D5Packet0219 w150D5Samples0219 MeshSide.shared 20000000 w150D5Charge0219 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0219_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0219 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0219 b :=
  blockPrices_sound w150D5Charge0219_checked w150D5Charge0219_columns hb

theorem w150D5Charge0219_peak :
    packetPeaks w150D5Packet0219 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0219_checked w150D5Charge0219_columns (by decide)

def w150D5Charge0220 : Component → Lanes × Lanes
  | .rough => (⟨1152324873177701540000000, 0⟩, ⟨1152325397981219980000000, 0⟩)
  | .score .first => (⟨531840334526842200126672, 0⟩, ⟨531840576742978729665264, 0⟩)
  | .residual .first => (⟨531840334526842200126672, 0⟩, ⟨531840576742978729665264, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 1099143391446130513605038⟩, ⟨0, 1099142890863291576296074⟩)
  | .residual .third => (⟨1630983225390133776422746, 0⟩, ⟨1630983968189109243270302, 0⟩)
  | .score .fourth => (⟨2765579810858971013770154, 0⟩, ⟨2765581070387467750121998, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1630982188297747916491360, 0⟩, ⟨1630982931096251060172320, 0⟩)
  | .residual .fifth => (⟨1037092385859931386, 0⟩, ⟨1037092858183097982, 0⟩)

private theorem w150D5Charge0220_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0220 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0220_first hr
  · exact w150D5Samples0220_second hr
  · exact w150D5Samples0220_third hr
  · exact w150D5Samples0220_fourth hr
  · exact w150D5Samples0220_fifth hr

theorem w150D5Charge0220_checked :
    blockCheck w150D5Packet0220 w150D5Samples0220 MeshSide.shared 20000000 w150D5Charge0220 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0220_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0220 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0220 b :=
  blockPrices_sound w150D5Charge0220_checked w150D5Charge0220_columns hb

theorem w150D5Charge0220_peak :
    packetPeaks w150D5Packet0220 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0220_checked w150D5Charge0220_columns (by decide)

def w150D5Charge0221 : Component → Lanes × Lanes
  | .rough => (⟨44284505973297280000000, 0⟩, ⟨44284517046731640000000, 0⟩)
  | .score .first => (⟨10097893919459698179744, 842650691531616⟩, ⟨10097896417456416314088, 842650293602944⟩)
  | .residual .first => (⟨10097893919459698179744, 0⟩, ⟨10097896417456416314088, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 20869218554998486125294⟩, ⟨0, 20869213392414163875496⟩)
  | .residual .third => (⟨30967107311873862055240, 0⟩, ⟨30967114972454902439382, 0⟩)
  | .score .fourth => (⟨88358353801644421329728, 0⟩, ⟨88358375849032080673164, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨39988180961930550528424, 0⟩, ⟨39988190901806474563890, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0221_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0221 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0221_first hr
  · exact w150D5Samples0221_second hr
  · exact w150D5Samples0221_third hr
  · exact w150D5Samples0221_fourth hr
  · exact w150D5Samples0221_fifth hr

theorem w150D5Charge0221_checked :
    blockCheck w150D5Packet0221 w150D5Samples0221 MeshSide.shared 20000000 w150D5Charge0221 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0221_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0221 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0221 b :=
  blockPrices_sound w150D5Charge0221_checked w150D5Charge0221_columns hb

theorem w150D5Charge0221_peak :
    packetPeaks w150D5Packet0221 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0221_checked w150D5Charge0221_columns (by decide)

def w150D5Charge0222 : Component → Lanes × Lanes
  | .rough => (⟨132986212977895480000000, 0⟩, ⟨132986231779440100000000, 0⟩)
  | .score .first => (⟨31180216964876532695360, 550441647236280⟩, ⟨31180221216247610777600, 550440824352552⟩)
  | .residual .first => (⟨31180216964876532695360, 0⟩, ⟨31180221216247610777600, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 63573104471752324873892⟩, ⟨0, 63573095788291927594110⟩)
  | .residual .third => (⟨94753312753168460289470, 0⟩, ⟨94753325687999935651492, 0⟩)
  | .score .fourth => (⟨126690655970687041789548, 0⟩, ⟨126690673419881321944010, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨169975686492328233528078, 0⟩, ⟨169975709644185375876596, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0222_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0222 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0222_first hr
  · exact w150D5Samples0222_second hr
  · exact w150D5Samples0222_third hr
  · exact w150D5Samples0222_fourth hr
  · exact w150D5Samples0222_fifth hr

theorem w150D5Charge0222_checked :
    blockCheck w150D5Packet0222 w150D5Samples0222 MeshSide.shared 20000000 w150D5Charge0222 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0222_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0222 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0222 b :=
  blockPrices_sound w150D5Charge0222_checked w150D5Charge0222_columns hb

theorem w150D5Charge0222_peak :
    packetPeaks w150D5Packet0222 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0222_checked w150D5Charge0222_columns (by decide)

def w150D5Charge0223 : Component → Lanes × Lanes
  | .rough => (⟨126766541510864440000000, 0⟩, ⟨126766626948257140000000, 0⟩)
  | .score .first => (⟨303619428600822030056, 150298222976730384⟩, ⟨303619738467002821816, 150298122311067384⟩)
  | .residual .first => (⟨303619428600822030056, 0⟩, ⟨303619738467002821816, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 187046828613776573382⟩, ⟨0, 187046637789087883682⟩)
  | .residual .third => (⟨490666066389909913738, 0⟩, ⟨490666567080779395198, 0⟩)
  | .score .fourth => (⟨61636994292819591086444, 0⟩, ⟨61637039623034654825714, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨68625641324745498762470, 0⟩, ⟨68625692025715593973790, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0223_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0223 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0223_first hr
  · exact w150D5Samples0223_second hr
  · exact w150D5Samples0223_third hr
  · exact w150D5Samples0223_fourth hr
  · exact w150D5Samples0223_fifth hr

theorem w150D5Charge0223_checked :
    blockCheck w150D5Packet0223 w150D5Samples0223 MeshSide.shared 20000000 w150D5Charge0223 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0223_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0223 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0223 b :=
  blockPrices_sound w150D5Charge0223_checked w150D5Charge0223_columns hb

theorem w150D5Charge0223_peak :
    packetPeaks w150D5Packet0223 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0223_checked w150D5Charge0223_columns (by decide)

def w150D5Charge0224 : Component → Lanes × Lanes
  | .rough => (⟨1045741056918287260000000, 0⟩, ⟨1045741151147543860000000, 0⟩)
  | .score .first => (⟨598165447501188907552, 1251300364113177264⟩, ⟨598165954961964124632, 1251300254082852264⟩)
  | .residual .first => (⟨598165447501188907552, 0⟩, ⟨598165954961964124632, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 369777451578721303342⟩, ⟨0, 369777139142585353992⟩)
  | .residual .third => (⟨967942586643774261544, 0⟩, ⟨967943406540685427974, 0⟩)
  | .score .fourth => (⟨438634274582944467828726, 0⟩, ⟨438634329528426410754386, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨485075438512084770539812, 0⟩, ⟨485075501063409291281522, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0224_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0224 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0224_first hr
  · exact w150D5Samples0224_second hr
  · exact w150D5Samples0224_third hr
  · exact w150D5Samples0224_fourth hr
  · exact w150D5Samples0224_fifth hr

theorem w150D5Charge0224_checked :
    blockCheck w150D5Packet0224 w150D5Samples0224 MeshSide.shared 20000000 w150D5Charge0224 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0224_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0224 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0224 b :=
  blockPrices_sound w150D5Charge0224_checked w150D5Charge0224_columns hb

theorem w150D5Charge0224_peak :
    packetPeaks w150D5Packet0224 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0224_checked w150D5Charge0224_columns (by decide)

def w150D5ChargePage014 : Component → Lanes × Lanes
  | .rough => (⟨6999734462430867880000000, 0⟩, ⟨6999737026880159320000000, 0⟩)
  | .score .first => (⟨928815508500667759098456, 125919790181397838223184⟩, ⟨928815902767373955455212, 125919738140666007669816⟩)
  | .residual .first => (⟨928815508500667759098456, 0⟩, ⟨928815902767373955455212, 0⟩)
  | .score .second => (⟨508046647486099956000000, 0⟩, ⟨508047044854607840000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨770354222337428693705216, 1892973911842384440842940⟩, ⟨770354720163093163443458, 1892973094160497575372022⟩)
  | .residual .third => (⟨2819991088907518789668110, 0⟩, ⟨2819992300500194047325808, 0⟩)
  | .score .fourth => (⟨5719863874531621557727534, 484309005173155539909188⟩, ⟨5719866003516261451889436, 484308627788180250913312⟩)
  | .residual .fourth => (⟨484308627788180250913312, 0⟩, ⟨484309005173155539909188, 0⟩)
  | .score .fifth => (⟨8065858917291153192962638, 0⟩, ⟨8065861875786284083668644, 0⟩)
  | .residual .fifth => (⟨1037092385859931386, 0⟩, ⟨1037092858183097982, 0⟩)

theorem w150D5ChargePage014_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page014.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage014 b := by
  have h1 := w150D5Charge0209_price hb
  have h2 := w150D5Charge0210_price hb
  have h3 := w150D5Charge0211_price hb
  have h4 := w150D5Charge0212_price hb
  have h5 := w150D5Charge0213_price hb
  have h6 := w150D5Charge0214_price hb
  have h7 := w150D5Charge0215_price hb
  have h8 := w150D5Charge0216_price hb
  have h9 := w150D5Charge0217_price hb
  have h10 := w150D5Charge0218_price hb
  have h11 := w150D5Charge0219_price hb
  have h12 := w150D5Charge0220_price hb
  have h13 := w150D5Charge0221_price hb
  have h14 := w150D5Charge0222_price hb
  have h15 := w150D5Charge0223_price hb
  have h16 := w150D5Charge0224_price hb
  simp only [w150D5Page014, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage014_peak :
    packetPeaks (w150D5Page014.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page014, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0209_peak, w150D5Charge0210_peak, w150D5Charge0211_peak, w150D5Charge0212_peak, w150D5Charge0213_peak, w150D5Charge0214_peak, w150D5Charge0215_peak, w150D5Charge0216_peak, w150D5Charge0217_peak, w150D5Charge0218_peak, w150D5Charge0219_peak, w150D5Charge0220_peak, w150D5Charge0221_peak, w150D5Charge0222_peak, w150D5Charge0223_peak, w150D5Charge0224_peak]


end Goldbach.DS7.Finite
