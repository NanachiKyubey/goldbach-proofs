import Goldbach.DoubleSieve7Data150DegreeD6Page024
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0083
import Goldbach.DoubleSieve7Data150SamplesD6Part0084
import Goldbach.DoubleSieve7Data150SamplesD6Part0085
import Goldbach.DoubleSieve7Data150SamplesD6Part0086
import Goldbach.DoubleSieve7Data150SamplesD6Part0087
import Goldbach.DoubleSieve7Data150SamplesD6Part0088

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0369 : Component → Lanes × Lanes
  | .rough => (⟨7580027953600000000, 0⟩, ⟨7580027980140000000, 0⟩)
  | .score .first => (⟨0, 66121201843041601410⟩, ⟨0, 66121201611531018400⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 90960335761680000000⟩, ⟨0, 90960335443200000000⟩)
  | .residual .second => (⟨90960335443200000000, 0⟩, ⟨90960335761680000000, 0⟩)
  | .score .third => (⟨0, 29387223474991007934⟩, ⟨0, 29387223372097336160⟩)
  | .residual .third => (⟨29387223372097336160, 0⟩, ⟨29387223474991007934, 0⟩)
  | .score .fourth => (⟨29309480331396828480, 0⟩, ⟨29309480434018298052, 0⟩)
  | .residual .fourth => (⟨61650855111803171520, 0⟩, ⟨61650855327661701948, 0⟩)
  | .score .fifth => (⟨30633163936872498560, 0⟩, ⟨30633164044128589944, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0369_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0369 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0369_first hr
  · exact w150D6Samples0369_second hr
  · exact w150D6Samples0369_third hr
  · exact w150D6Samples0369_fourth hr
  · exact w150D6Samples0369_fifth hr

theorem w150D6Charge0369_checked :
    blockCheck w150D6Packet0369 w150D6Samples0369 MeshSide.shared 20000000 w150D6Charge0369 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0369_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0369 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0369 b :=
  blockPrices_sound w150D6Charge0369_checked w150D6Charge0369_columns hb

theorem w150D6Charge0369_peak :
    packetPeaks w150D6Packet0369 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0369_checked w150D6Charge0369_columns (by decide)

def w150D6Charge0370 : Component → Lanes × Lanes
  | .rough => (⟨53016711468960000000, 0⟩, ⟨53016713087680000000, 0⟩)
  | .score .first => (⟨0, 462469109125949285920⟩, ⟨0, 462469095005722800240⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 636200557052160000000⟩, ⟨0, 636200537627520000000⟩)
  | .residual .second => (⟨636200537627520000000, 0⟩, ⟨636200557052160000000, 0⟩)
  | .score .third => (⟨0, 194123001197559634080⟩, ⟨0, 194122995270545939760⟩)
  | .residual .third => (⟨194122995270545939760, 0⟩, ⟨194123001197559634080, 0⟩)
  | .score .fourth => (⟨204998223165764207328, 0⟩, ⟨204998229424823183424, 0⟩)
  | .residual .fourth => (⟨431202314461755792672, 0⟩, ⟨431202327627336816576, 0⟩)
  | .score .fifth => (⟨198995983891846222992, 0⟩, ⟨198995989967643271136, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0370_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0370 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0370_first hr
  · exact w150D6Samples0370_second hr
  · exact w150D6Samples0370_third hr
  · exact w150D6Samples0370_fourth hr
  · exact w150D6Samples0370_fifth hr

theorem w150D6Charge0370_checked :
    blockCheck w150D6Packet0370 w150D6Samples0370 MeshSide.shared 20000000 w150D6Charge0370 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0370_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0370 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0370 b :=
  blockPrices_sound w150D6Charge0370_checked w150D6Charge0370_columns hb

theorem w150D6Charge0370_peak :
    packetPeaks w150D6Packet0370 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0370_checked w150D6Charge0370_columns (by decide)

def w150D6Charge0371 : Component → Lanes × Lanes
  | .rough => (⟨3792924055380000000, 0⟩, ⟨3792924063300000000, 0⟩)
  | .score .first => (⟨0, 34077981018314039670⟩, ⟨0, 34077980947155850062⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 45515088759600000000⟩, ⟨0, 45515088664560000000⟩)
  | .residual .second => (⟨45515088664560000000, 0⟩, ⟨45515088759600000000, 0⟩)
  | .score .third => (⟨0, 15638536553466684270⟩, ⟨0, 15638536520811875622⟩)
  | .residual .third => (⟨15638536520811875622, 0⟩, ⟨15638536553466684270, 0⟩)
  | .score .fourth => (⟨11505222564760286130, 0⟩, ⟨11505222588784327050, 0⟩)
  | .residual .fourth => (⟨34009866099799713870, 0⟩, ⟨34009866170815672950, 0⟩)
  | .score .fifth => (⟨16065531394317173268, 0⟩, ⟨16065531427863589380, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0371_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0371 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0371_first hr
  · exact w150D6Samples0371_second hr
  · exact w150D6Samples0371_third hr
  · exact w150D6Samples0371_fourth hr
  · exact w150D6Samples0371_fifth hr

theorem w150D6Charge0371_checked :
    blockCheck w150D6Packet0371 w150D6Samples0371 MeshSide.shared 20000000 w150D6Charge0371 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0371_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0371 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0371 b :=
  blockPrices_sound w150D6Charge0371_checked w150D6Charge0371_columns hb

theorem w150D6Charge0371_peak :
    packetPeaks w150D6Packet0371 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0371_checked w150D6Charge0371_columns (by decide)

def w150D6Charge0372 : Component → Lanes × Lanes
  | .rough => (⟨16436922629320000000, 0⟩, ⟨16436924353820000000, 0⟩)
  | .score .first => (⟨0, 147679517644125813018⟩, ⟨0, 147679502150148795468⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 197243092245840000000⟩, ⟨0, 197243071551840000000⟩)
  | .residual .second => (⟨197243071551840000000, 0⟩, ⟨197243092245840000000, 0⟩)
  | .score .third => (⟨0, 64230524917726658686⟩, ⟨0, 64230518178902664836⟩)
  | .residual .third => (⟨64230518178902664836, 0⟩, ⟨64230524917726658686, 0⟩)
  | .score .fourth => (⟨49858750233037584820, 0⟩, ⟨49858755464029828070, 0⟩)
  | .residual .fourth => (⟨147384321318802415180, 0⟩, ⟨147384336781810171930, 0⟩)
  | .score .fifth => (⟨64889957652637405644, 0⟩, ⟨64889964460647304794, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0372_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0372 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0372_first hr
  · exact w150D6Samples0372_second hr
  · exact w150D6Samples0372_third hr
  · exact w150D6Samples0372_fourth hr
  · exact w150D6Samples0372_fifth hr

theorem w150D6Charge0372_checked :
    blockCheck w150D6Packet0372 w150D6Samples0372 MeshSide.shared 20000000 w150D6Charge0372 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0372_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0372 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0372 b :=
  blockPrices_sound w150D6Charge0372_checked w150D6Charge0372_columns hb

theorem w150D6Charge0372_peak :
    packetPeaks w150D6Packet0372 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0372_checked w150D6Charge0372_columns (by decide)

def w150D6Charge0373 : Component → Lanes × Lanes
  | .rough => (⟨19046920376611000000000, 0⟩, ⟨19046921736114300000000, 0⟩)
  | .score .first => (⟨0, 171568897876939398155670⟩, ⟨0, 171568885630945737205900⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 228563060833371600000000⟩, ⟨0, 228563044519332000000000⟩)
  | .residual .second => (⟨228563044519332000000000, 0⟩, ⟨228563060833371600000000, 0⟩)
  | .score .third => (⟨0, 92304407384381592750840⟩, ⟨0, 92304400796012711826800⟩)
  | .residual .third => (⟨92304400796012711826800, 0⟩, ⟨92304407384381592750840, 0⟩)
  | .score .fourth => (⟨74283088512768858377200, 0⟩, ⟨74283093814838797794360, 0⟩)
  | .residual .fourth => (⟨154279956006563141622800, 0⟩, ⟨154279967018532802205640, 0⟩)
  | .score .fifth => (⟨95064410030721830070600, 0⟩, ⟨95064416816090624283780, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0373_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0373 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0373_first hr
  · exact w150D6Samples0373_second hr
  · exact w150D6Samples0373_third hr
  · exact w150D6Samples0373_fourth hr
  · exact w150D6Samples0373_fifth hr

theorem w150D6Charge0373_checked :
    blockCheck w150D6Packet0373 w150D6Samples0373 MeshSide.shared 20000000 w150D6Charge0373 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0373_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0373 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0373 b :=
  blockPrices_sound w150D6Charge0373_checked w150D6Charge0373_columns hb

theorem w150D6Charge0373_peak :
    packetPeaks w150D6Packet0373 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0373_checked w150D6Charge0373_columns (by decide)

def w150D6Charge0374 : Component → Lanes × Lanes
  | .rough => (⟨10929850511521440000000, 0⟩, ⟨10929850927660620000000, 0⟩)
  | .score .first => (⟨0, 98452784318550691026078⟩, ⟨0, 98452780570095089371536⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 131158211131927440000000⟩, ⟨0, 131158206138257280000000⟩)
  | .residual .second => (⟨131158206138257280000000, 0⟩, ⟨131158211131927440000000, 0⟩)
  | .score .third => (⟨0, 55321914825884488600908⟩, ⟨0, 55321912719577968590496⟩)
  | .residual .third => (⟨55321912719577968590496, 0⟩, ⟨55321914825884488600908, 0⟩)
  | .score .fourth => (⟨42626473830156275911488, 0⟩, ⟨42626475453101241835224, 0⟩)
  | .residual .fourth => (⟨88531732308101004088512, 0⟩, ⟨88531735678826198164776, 0⟩)
  | .score .fifth => (⟨57697658909298854505360, 0⟩, ⟨57697661106058676712030, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0374_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0374 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0374_first hr
  · exact w150D6Samples0374_second hr
  · exact w150D6Samples0374_third hr
  · exact w150D6Samples0374_fourth hr
  · exact w150D6Samples0374_fifth hr

theorem w150D6Charge0374_checked :
    blockCheck w150D6Packet0374 w150D6Samples0374 MeshSide.shared 20000000 w150D6Charge0374 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0374_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0374 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0374 b :=
  blockPrices_sound w150D6Charge0374_checked w150D6Charge0374_columns hb

theorem w150D6Charge0374_peak :
    packetPeaks w150D6Packet0374 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0374_checked w150D6Charge0374_columns (by decide)

def w150D6Charge0375 : Component → Lanes × Lanes
  | .rough => (⟨7478405156769100000000, 0⟩, ⟨7478406948151920000000, 0⟩)
  | .score .first => (⟨0, 67363223083806510513048⟩, ⟨0, 67363206947573036085790⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 89740883377823040000000⟩, ⟨0, 89740861881229200000000⟩)
  | .residual .second => (⟨89740861881229200000000, 0⟩, ⟨89740883377823040000000, 0⟩)
  | .score .third => (⟨0, 34630813952602648816464⟩, ⟨0, 34630805657113303637220⟩)
  | .residual .third => (⟨34630805657113303637220, 0⟩, ⟨34630813952602648816464, 0⟩)
  | .score .fourth => (⟨29165818999106305199320, 0⟩, ⟨29165825985508618389984, 0⟩)
  | .residual .fourth => (⟨60575042882122894800680, 0⟩, ⟨60575057392314421610016, 0⟩)
  | .score .fifth => (⟨35172604893113489778570, 0⟩, ⟨35172613318385833192584, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0375_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0375 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0375_first hr
  · exact w150D6Samples0375_second hr
  · exact w150D6Samples0375_third hr
  · exact w150D6Samples0375_fourth hr
  · exact w150D6Samples0375_fifth hr

theorem w150D6Charge0375_checked :
    blockCheck w150D6Packet0375 w150D6Samples0375 MeshSide.shared 20000000 w150D6Charge0375 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0375_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0375 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0375 b :=
  blockPrices_sound w150D6Charge0375_checked w150D6Charge0375_columns hb

theorem w150D6Charge0375_peak :
    packetPeaks w150D6Packet0375 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0375_checked w150D6Charge0375_columns (by decide)

def w150D6Charge0376 : Component → Lanes × Lanes
  | .rough => (⟨592822764138980000000, 0⟩, ⟨592822794422660000000, 0⟩)
  | .score .first => (⟨0, 5339968047570331771754⟩, ⟨0, 5339967774784121315162⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7113873533071920000000⟩, ⟨0, 7113873169667760000000⟩)
  | .residual .second => (⟨7113873169667760000000, 0⟩, ⟨7113873533071920000000, 0⟩)
  | .score .third => (⟨0, 2617543601136750968336⟩, ⟨0, 2617543467422505246608⟩)
  | .residual .third => (⟨2617543467422505246608, 0⟩, ⟨2617543601136750968336, 0⟩)
  | .score .fourth => (⟨2312011862820395522696, 0⟩, ⟨2312011980926904997832, 0⟩)
  | .residual .fourth => (⟨4801861306847364477304, 0⟩, ⟨4801861552145015002168, 0⟩)
  | .score .fifth => (⟨2617538250582180823584, 0⟩, ⟨2617538384296160048928, 0⟩)
  | .residual .fifth => (⟨5216840324423024, 0⟩, ⟨5216840590919408, 0⟩)

private theorem w150D6Charge0376_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0376 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0376_first hr
  · exact w150D6Samples0376_second hr
  · exact w150D6Samples0376_third hr
  · exact w150D6Samples0376_fourth hr
  · exact w150D6Samples0376_fifth hr

theorem w150D6Charge0376_checked :
    blockCheck w150D6Packet0376 w150D6Samples0376 MeshSide.shared 20000000 w150D6Charge0376 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0376_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0376 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0376 b :=
  blockPrices_sound w150D6Charge0376_checked w150D6Charge0376_columns hb

theorem w150D6Charge0376_peak :
    packetPeaks w150D6Packet0376 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0376_checked w150D6Charge0376_columns (by decide)

def w150D6Charge0377 : Component → Lanes × Lanes
  | .rough => (⟨46043366251921380000000, 0⟩, ⟨46043371416428680000000, 0⟩)
  | .score .first => (⟨0, 238540278484891169983980⟩, ⟨0, 238540251728748609587430⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 331512274198286496000000⟩, ⟨0, 331512237013833936000000⟩)
  | .residual .second => (⟨331512237013833936000000, 0⟩, ⟨331512274198286496000000, 0⟩)
  | .score .third => (⟨0, 80989309597686878189116⟩, ⟨0, 80989300513428541494606⟩)
  | .residual .third => (⟨80989300513428541494606, 0⟩, ⟨80989309597686878189116, 0⟩)
  | .score .fourth => (⟨331512476439338445991176, 0⟩, ⟨331512513623817861429136, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨186020922848187489027534, 0⟩, ⟨186020943713438929284924, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0377_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0377 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0377_first hr
  · exact w150D6Samples0377_second hr
  · exact w150D6Samples0377_third hr
  · exact w150D6Samples0377_fourth hr
  · exact w150D6Samples0377_fifth hr

theorem w150D6Charge0377_checked :
    blockCheck w150D6Packet0377 w150D6Samples0377 MeshSide.shared 20000000 w150D6Charge0377 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0377_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0377 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0377 b :=
  blockPrices_sound w150D6Charge0377_checked w150D6Charge0377_columns hb

theorem w150D6Charge0377_peak :
    packetPeaks w150D6Packet0377 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0377_checked w150D6Charge0377_columns (by decide)

def w150D6Charge0378 : Component → Lanes × Lanes
  | .rough => (⟨163787570639526140000000, 0⟩, ⟨163787615501787040000000, 0⟩)
  | .score .first => (⟨0, 848546538019847499475440⟩, ⟨0, 848546305598635078669290⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1179270831612866688000000⟩, ⟨0, 1179270508604588208000000⟩)
  | .residual .second => (⟨1179270508604588208000000, 0⟩, ⟨1179270831612866688000000, 0⟩)
  | .score .third => (⟨0, 288098926991433215296048⟩, ⟨0, 288098848079671858353218⟩)
  | .residual .third => (⟨288098848079671858353218, 0⟩, ⟨288098926991433215296048, 0⟩)
  | .score .fourth => (⟨1179271360299955533535928, 0⟩, ⟨1179271683308467297292608, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨661722144178716098699202, 0⟩, ⟨661722325427826513729072, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0378_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0378 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0378_first hr
  · exact w150D6Samples0378_second hr
  · exact w150D6Samples0378_third hr
  · exact w150D6Samples0378_fourth hr
  · exact w150D6Samples0378_fifth hr

theorem w150D6Charge0378_checked :
    blockCheck w150D6Packet0378 w150D6Samples0378 MeshSide.shared 20000000 w150D6Charge0378 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0378_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0378 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0378 b :=
  blockPrices_sound w150D6Charge0378_checked w150D6Charge0378_columns hb

theorem w150D6Charge0378_peak :
    packetPeaks w150D6Packet0378 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0378_checked w150D6Charge0378_columns (by decide)

def w150D6Charge0379 : Component → Lanes × Lanes
  | .rough => (⟨214156713838413680000000, 0⟩, ⟨214156844471161780000000, 0⟩)
  | .score .first => (⟨0, 1744358325163082180285238⟩, ⟨0, 1744357290116729743640052⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2528610955726446288000000⟩, ⟨0, 2528609458361245344000000⟩)
  | .residual .second => (⟨2528609458361245344000000, 0⟩, ⟨2528610955726446288000000, 0⟩)
  | .score .third => (⟨0, 1193134192635073190784430⟩, ⟨0, 1193133502118887961926412⟩)
  | .residual .third => (⟨1193133502118887961926412, 0⟩, ⟨1193134192635073190784430, 0⟩)
  | .score .fourth => (⟨1596745365592361566478042, 0⟩, ⟨1596746337082849814246140, 0⟩)
  | .residual .fourth => (⟨931864137479250452217342, 0⟩, ⟨931864663354039228540188, 0⟩)
  | .score .fifth => (⟨1213615448810149719437856, 0⟩, ⟨1213616173191305184423702, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0379_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0379 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0379_first hr
  · exact w150D6Samples0379_second hr
  · exact w150D6Samples0379_third hr
  · exact w150D6Samples0379_fourth hr
  · exact w150D6Samples0379_fifth hr

theorem w150D6Charge0379_checked :
    blockCheck w150D6Packet0379 w150D6Samples0379 MeshSide.shared 20000000 w150D6Charge0379 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0379_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0379 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0379 b :=
  blockPrices_sound w150D6Charge0379_checked w150D6Charge0379_columns hb

theorem w150D6Charge0379_peak :
    packetPeaks w150D6Packet0379 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0379_checked w150D6Charge0379_columns (by decide)

def w150D6Charge0380 : Component → Lanes × Lanes
  | .rough => (⟨235690882074039780000000, 0⟩, ⟨235691050132222020000000, 0⟩)
  | .score .first => (⟨0, 1949841701997345987753994⟩, ⟨0, 1949840312241057912414446⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2828292601586664240000000⟩, ⟨0, 2828290584888477360000000⟩)
  | .residual .second => (⟨2828290584888477360000000, 0⟩, ⟨2828292601586664240000000, 0⟩)
  | .score .third => (⟨0, 1369542747641869752323678⟩, ⟨0, 1369541783580037311320044⟩)
  | .residual .third => (⟨1369541783580037311320044, 0⟩, ⟨1369542747641869752323678, 0⟩)
  | .score .fourth => (⟨1787055708454356188159734, 0⟩, ⟨1787056964674382354630762, 0⟩)
  | .residual .fourth => (⟨1041234876434121171840266, 0⟩, ⟨1041235636912281885369238, 0⟩)
  | .score .fifth => (⟨1370380298113104411491400, 0⟩, ⟨1370381262876860760923010, 0⟩)
  | .residual .fifth => (⟨245060007689890140, 0⟩, ⟨245060020150244904, 0⟩)

private theorem w150D6Charge0380_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0380 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0380_first hr
  · exact w150D6Samples0380_second hr
  · exact w150D6Samples0380_third hr
  · exact w150D6Samples0380_fourth hr
  · exact w150D6Samples0380_fifth hr

theorem w150D6Charge0380_checked :
    blockCheck w150D6Packet0380 w150D6Samples0380 MeshSide.shared 20000000 w150D6Charge0380 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0380_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0380 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0380 b :=
  blockPrices_sound w150D6Charge0380_checked w150D6Charge0380_columns hb

theorem w150D6Charge0380_peak :
    packetPeaks w150D6Packet0380 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0380_checked w150D6Charge0380_columns (by decide)

def w150D6Charge0381 : Component → Lanes × Lanes
  | .rough => (⟨245896501484947700000000, 0⟩, ⟨245896578938064760000000, 0⟩)
  | .score .first => (⟨0, 2034928460844593528993972⟩, ⟨0, 2034927820039938491123790⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2950758947256777120000000⟩, ⟨0, 2950758017819372400000000⟩)
  | .residual .second => (⟨2950758017819372400000000, 0⟩, ⟨2950758947256777120000000, 0⟩)
  | .score .third => (⟨0, 1443314654037790812809904⟩, ⟨0, 1443314202986923502291320⟩)
  | .residual .third => (⟨1443314202986923502291320, 0⟩, ⟨1443314654037790812809904, 0⟩)
  | .score .fourth => (⟨1885337988572657186117190, 0⟩, ⟨1885338577267552417894276, 0⟩)
  | .residual .fourth => (⟨1065420029246715213882810, 0⟩, ⟨1065420369989224702105724, 0⟩)
  | .score .fifth => (⟨1444068441100991143805300, 0⟩, ⟨1444068892419163707893080, 0⟩)
  | .residual .fifth => (⟨443782277000447220, 0⟩, ⟨443782370400405432, 0⟩)

private theorem w150D6Charge0381_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0381 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0381_first hr
  · exact w150D6Samples0381_second hr
  · exact w150D6Samples0381_third hr
  · exact w150D6Samples0381_fourth hr
  · exact w150D6Samples0381_fifth hr

theorem w150D6Charge0381_checked :
    blockCheck w150D6Packet0381 w150D6Samples0381 MeshSide.shared 20000000 w150D6Charge0381 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0381_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0381 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0381 b :=
  blockPrices_sound w150D6Charge0381_checked w150D6Charge0381_columns hb

theorem w150D6Charge0381_peak :
    packetPeaks w150D6Packet0381 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0381_checked w150D6Charge0381_columns (by decide)

def w150D6Charge0382 : Component → Lanes × Lanes
  | .rough => (⟨316201574393384620000000, 0⟩, ⟨316201749539174600000000, 0⟩)
  | .score .first => (⟨0, 2607959445026389690340260⟩, ⟨0, 2607958000718022619766554⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3794420994470095200000000⟩, ⟨0, 3794418892720615440000000⟩)
  | .residual .second => (⟨3794418892720615440000000, 0⟩, ⟨3794420994470095200000000, 0⟩)
  | .score .third => (⟨0, 1662759329033169322969476⟩, ⟨0, 1662758413608003849903484⟩)
  | .residual .third => (⟨1662758413608003849903484, 0⟩, ⟨1662759329033169322969476, 0⟩)
  | .score .fourth => (⟨2145287758680098447652050, 0⟩, ⟨2145288938898315508346948, 0⟩)
  | .residual .fourth => (⟨1649131134040516992347950, 0⟩, ⟨1649132055571779691653052, 0⟩)
  | .score .fifth => (⟨1665338464086705170022640, 0⟩, ⟨1665339380987523946119980, 0⟩)
  | .residual .fifth => (⟨72877859559105744, 0⟩, ⟨72877863618470196, 0⟩)

private theorem w150D6Charge0382_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0382 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0382_first hr
  · exact w150D6Samples0382_second hr
  · exact w150D6Samples0382_third hr
  · exact w150D6Samples0382_fourth hr
  · exact w150D6Samples0382_fifth hr

theorem w150D6Charge0382_checked :
    blockCheck w150D6Packet0382 w150D6Samples0382 MeshSide.shared 20000000 w150D6Charge0382 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0382_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0382 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0382 b :=
  blockPrices_sound w150D6Charge0382_checked w150D6Charge0382_columns hb

theorem w150D6Charge0382_peak :
    packetPeaks w150D6Packet0382 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0382_checked w150D6Charge0382_columns (by decide)

def w150D6Charge0383 : Component → Lanes × Lanes
  | .rough => (⟨391632893874608380000000, 0⟩, ⟨391633041377822860000000, 0⟩)
  | .score .first => (⟨0, 3229635242484821201987122⟩, ⟨0, 3229634025867973038765506⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4699596496533874320000000⟩, ⟨0, 4699594726495300560000000⟩)
  | .residual .second => (⟨4699594726495300560000000, 0⟩, ⟨4699596496533874320000000, 0⟩)
  | .score .third => (⟨0, 2049205769719934838837736⟩, ⟨0, 2049204993096196996325220⟩)
  | .residual .third => (⟨2049204993096196996325220, 0⟩, ⟨2049205769719934838837736, 0⟩)
  | .score .fourth => (⟨2642305242110350844605882, 0⟩, ⟨2642306244258799130184122, 0⟩)
  | .residual .fourth => (⟨2057289484384949715394118, 0⟩, ⟨2057290252275075189815878, 0⟩)
  | .score .fifth => (⟨2052485626773029849403880, 0⟩, ⟨2052486404592219486543340, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0383_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0383 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0383_first hr
  · exact w150D6Samples0383_second hr
  · exact w150D6Samples0383_third hr
  · exact w150D6Samples0383_fourth hr
  · exact w150D6Samples0383_fifth hr

theorem w150D6Charge0383_checked :
    blockCheck w150D6Packet0383 w150D6Samples0383 MeshSide.shared 20000000 w150D6Charge0383 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0383_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0383 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0383 b :=
  blockPrices_sound w150D6Charge0383_checked w150D6Charge0383_columns hb

theorem w150D6Charge0383_peak :
    packetPeaks w150D6Packet0383 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0383_checked w150D6Charge0383_columns (by decide)

def w150D6Charge0384 : Component → Lanes × Lanes
  | .rough => (⟨48717850282949300000000, 0⟩, ⟨48717870748024640000000, 0⟩)
  | .score .first => (⟨0, 401112837702671078089428⟩, ⟨0, 401112668963770427982330⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 584614448976295680000000⟩, ⟨0, 584614203395391600000000⟩)
  | .residual .second => (⟨584614203395391600000000, 0⟩, ⟨584614448976295680000000, 0⟩)
  | .score .third => (⟨0, 240763398662758034001934⟩, ⟨0, 240763292197895477780458⟩)
  | .residual .third => (⟨240763292197895477780458, 0⟩, ⟨240763398662758034001934, 0⟩)
  | .score .fourth => (⟨308253641089432876145034, 0⟩, ⟨308253778272575931548988, 0⟩)
  | .residual .fourth => (⟨276360562305958723854966, 0⟩, ⟨276360670703719748451012, 0⟩)
  | .score .fifth => (⟨241289319003503922960590, 0⟩, ⟨241289425644947747177510, 0⟩)
  | .residual .fifth => (⟨24088456716341028, 0⟩, ⟨24088459577754924, 0⟩)

private theorem w150D6Charge0384_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0384 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0384_first hr
  · exact w150D6Samples0384_second hr
  · exact w150D6Samples0384_third hr
  · exact w150D6Samples0384_fourth hr
  · exact w150D6Samples0384_fifth hr

theorem w150D6Charge0384_checked :
    blockCheck w150D6Packet0384 w150D6Samples0384 MeshSide.shared 20000000 w150D6Charge0384 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0384_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0384 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0384 b :=
  blockPrices_sound w150D6Charge0384_checked w150D6Charge0384_columns hb

theorem w150D6Charge0384_peak :
    packetPeaks w150D6Packet0384 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0384_checked w150D6Charge0384_columns (by decide)

def w150D6ChargePage024 : Component → Lanes × Lanes
  | .rough => (⟨1700256178234938760000000, 0⟩, ⟨1700256951120520820000000, 0⟩)
  | .score .first => (⟨0, 13398358050860140699116002⟩, ⟨0, 13398351863977988464391956⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 19354623498311319312000000⟩, ⟨0, 19354614534040598208000000⟩)
  | .residual .second => (⟨19354614534040598208000000, 0⟩, ⟨19354623498311319312000000, 0⟩)
  | .score .third => (⟨0, 8512986387369865270333840⟩, ⟨0, 8512982378094514346512264⟩)
  | .residual .third => (⟨8512982378094514346512264, 0⟩, ⟨8512986387369865270333840, 0⟩)
  | .score .fourth => (⟨12024452606119697882602498, 0⟩, ⟨12024458116309047534226976, 0⟩)
  | .residual .fourth => (⟨7330163063752138835619990, 0⟩, ⟨7330166517833846507281096, 0⟩)
  | .score .fifth => (⟨9025783461634979833326980, 0⟩, ⟨9025787623128017853087194, 0⟩)
  | .residual .fifth => (⟨791025441290207156, 0⟩, ⟨791025554337794864, 0⟩)

theorem w150D6ChargePage024_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page024.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage024 b := by
  have h1 := w150D6Charge0369_price hb
  have h2 := w150D6Charge0370_price hb
  have h3 := w150D6Charge0371_price hb
  have h4 := w150D6Charge0372_price hb
  have h5 := w150D6Charge0373_price hb
  have h6 := w150D6Charge0374_price hb
  have h7 := w150D6Charge0375_price hb
  have h8 := w150D6Charge0376_price hb
  have h9 := w150D6Charge0377_price hb
  have h10 := w150D6Charge0378_price hb
  have h11 := w150D6Charge0379_price hb
  have h12 := w150D6Charge0380_price hb
  have h13 := w150D6Charge0381_price hb
  have h14 := w150D6Charge0382_price hb
  have h15 := w150D6Charge0383_price hb
  have h16 := w150D6Charge0384_price hb
  simp only [w150D6Page024, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage024_peak :
    packetPeaks (w150D6Page024.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page024, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0369_peak, w150D6Charge0370_peak, w150D6Charge0371_peak, w150D6Charge0372_peak, w150D6Charge0373_peak, w150D6Charge0374_peak, w150D6Charge0375_peak, w150D6Charge0376_peak, w150D6Charge0377_peak, w150D6Charge0378_peak, w150D6Charge0379_peak, w150D6Charge0380_peak, w150D6Charge0381_peak, w150D6Charge0382_peak, w150D6Charge0383_peak, w150D6Charge0384_peak]


end Goldbach.DS7.Finite
