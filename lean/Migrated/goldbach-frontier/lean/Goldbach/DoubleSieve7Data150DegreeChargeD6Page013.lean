import Goldbach.DoubleSieve7Data150DegreeD6Page013
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0050
import Goldbach.DoubleSieve7Data150SamplesD6Part0051
import Goldbach.DoubleSieve7Data150SamplesD6Part0052
import Goldbach.DoubleSieve7Data150SamplesD6Part0053
import Goldbach.DoubleSieve7Data150SamplesD6Part0054
import Goldbach.DoubleSieve7Data150SamplesD6Part0055

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0193 : Component → Lanes × Lanes
  | .rough => (⟨527809686208298720000000, 0⟩, ⟨527809778183112000000000, 0⟩)
  | .score .first => (⟨0, 1228541521190065342621088⟩, ⟨0, 1228541328341729077289038⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2901430915901851872000000⟩, ⟨0, 2901430450097472624000000⟩)
  | .residual .second => (⟨2901430450097472624000000, 0⟩, ⟨2901430915901851872000000, 0⟩)
  | .score .third => (⟨25445689267573630712800, 391296190586763416194398⟩, ⟨25445692436716233658944, 391296114763620744563804⟩)
  | .residual .third => (⟨391296114763620744563804, 0⟩, ⟨391296190586763416194398, 0⟩)
  | .score .fourth => (⟨6036113073851358808461026, 0⟩, ⟨6036114167523028632174282, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2058246997287894725405268, 0⟩, ⟨2058247367279402686493854, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0193_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0193 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0193_first hr
  · exact w150D6Samples0193_second hr
  · exact w150D6Samples0193_third hr
  · exact w150D6Samples0193_fourth hr
  · exact w150D6Samples0193_fifth hr

theorem w150D6Charge0193_checked :
    blockCheck w150D6Packet0193 w150D6Samples0193 MeshSide.shared 20000000 w150D6Charge0193 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0193_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0193 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0193 b :=
  blockPrices_sound w150D6Charge0193_checked w150D6Charge0193_columns hb

theorem w150D6Charge0193_peak :
    packetPeaks w150D6Packet0193 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0193_checked w150D6Charge0193_columns (by decide)

def w150D6Charge0194 : Component → Lanes × Lanes
  | .rough => (⟨204437519126787660000000, 0⟩, ⟨204437540063776740000000, 0⟩)
  | .score .first => (⟨0, 666964290175686421148066⟩, ⟨0, 666964222189835386071114⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1471950288459192528000000⟩, ⟨0, 1471950137712871152000000⟩)
  | .residual .second => (⟨1471950137712871152000000, 0⟩, ⟨1471950288459192528000000, 0⟩)
  | .score .third => (⟨1645253725971930263438, 182836268399950517514168⟩, ⟨1645254310044964632524, 182836256293566273179312⟩)
  | .residual .third => (⟨182836256293566273179312, 0⟩, ⟨182836268399950517514168, 0⟩)
  | .score .fourth => (⟨2079864457995959864759616, 0⟩, ⟨2079864664534858958461606, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨808220939289436112321460, 0⟩, ⟨808221015463617152381874, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0194_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0194 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0194_first hr
  · exact w150D6Samples0194_second hr
  · exact w150D6Samples0194_third hr
  · exact w150D6Samples0194_fourth hr
  · exact w150D6Samples0194_fifth hr

theorem w150D6Charge0194_checked :
    blockCheck w150D6Packet0194 w150D6Samples0194 MeshSide.shared 20000000 w150D6Charge0194 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0194_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0194 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0194 b :=
  blockPrices_sound w150D6Charge0194_checked w150D6Charge0194_columns hb

theorem w150D6Charge0194_peak :
    packetPeaks w150D6Packet0194 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0194_checked w150D6Charge0194_columns (by decide)

def w150D6Charge0195 : Component → Lanes × Lanes
  | .rough => (⟨888917309406848180000000, 0⟩, ⟨888917639170576920000000, 0⟩)
  | .score .first => (⟨0, 1482029045783721357669154⟩, ⟨0, 1482028424636151282041034⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3249419648461744560000000⟩, ⟨0, 3249418314101190672000000⟩)
  | .residual .second => (⟨3249418314101190672000000, 0⟩, ⟨3249419648461744560000000, 0⟩)
  | .score .third => (⟨143254546631278343491236, 65580698271084309747326⟩, ⟨143254579829435823629720, 65580666367083993627240⟩)
  | .residual .third => (⟨65580666367083993627240, 0⟩, ⟨65580698271084309747326, 0⟩)
  | .score .fourth => (⟨10007386648021208616084436, 0⟩, ⟨10007390276759820260229480, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2863123268891416667053418, 0⟩, ⟨2863124347202219051116514, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0195_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0195 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0195_first hr
  · exact w150D6Samples0195_second hr
  · exact w150D6Samples0195_third hr
  · exact w150D6Samples0195_fourth hr
  · exact w150D6Samples0195_fifth hr

theorem w150D6Charge0195_checked :
    blockCheck w150D6Packet0195 w150D6Samples0195 MeshSide.shared 20000000 w150D6Charge0195 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0195_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0195 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0195 b :=
  blockPrices_sound w150D6Charge0195_checked w150D6Charge0195_columns hb

theorem w150D6Charge0195_peak :
    packetPeaks w150D6Packet0195 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0195_checked w150D6Charge0195_columns (by decide)

def w150D6Charge0196 : Component → Lanes × Lanes
  | .rough => (⟨421675606097293180000000, 0⟩, ⟨421675695103072720000000, 0⟩)
  | .score .first => (⟨0, 768621128318221518803760⟩, ⟨0, 768621007825624312898936⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1486437467382986112000000⟩, ⟨0, 1486437238593801216000000⟩)
  | .residual .second => (⟨1486437238593801216000000, 0⟩, ⟨1486437467382986112000000, 0⟩)
  | .score .third => (⟨283655866239356079793170, 135006228799415750515968⟩, ⟨283655941664654483908168, 135006211405326197479218⟩)
  | .residual .third => (⟨135006211405326197479218, 0⟩, ⟨135006228799415750515968, 0⟩)
  | .score .fourth => (⟨4418997468030675598156238, 0⟩, ⟨4418998432798235655516754, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1234902897792344697059786, 0⟩, ⟨1234903138535062821406664, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0196_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0196 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0196_first hr
  · exact w150D6Samples0196_second hr
  · exact w150D6Samples0196_third hr
  · exact w150D6Samples0196_fourth hr
  · exact w150D6Samples0196_fifth hr

theorem w150D6Charge0196_checked :
    blockCheck w150D6Packet0196 w150D6Samples0196 MeshSide.shared 20000000 w150D6Charge0196 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0196_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0196 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0196 b :=
  blockPrices_sound w150D6Charge0196_checked w150D6Charge0196_columns hb

theorem w150D6Charge0196_peak :
    packetPeaks w150D6Packet0196 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0196_checked w150D6Charge0196_columns (by decide)

def w150D6Charge0197 : Component → Lanes × Lanes
  | .rough => (⟨295668793069100820000000, 0⟩, ⟨295668877362733440000000, 0⟩)
  | .score .first => (⟨248871573433765815542016, 114437805600648506564914⟩, ⟨248871647882666625464690, 114437786461659830539910⟩)
  | .residual .first => (⟨248871573433765815542016, 0⟩, ⟨248871647882666625464690, 0⟩)
  | .score .second => (⟨647129950340091648000000, 187425490422961584000000⟩, ⟨647130142196239728000000, 187425459077250960000000⟩)
  | .residual .second => (⟨187425459077250960000000, 0⟩, ⟨187425490422961584000000, 0⟩)
  | .score .third => (⟨693082455196616309032078, 25363966227462962409970⟩, ⟨693082661341768121112470, 25363961985502363300550⟩)
  | .residual .third => (⟨25363961985502363300550, 0⟩, ⟨25363966227462962409970, 0⟩)
  | .score .fourth => (⟨3423076842162333832200370, 0⟩, ⟨3423077832789249341893964, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨399054054339483047635420, 0⟩, ⟨399054159921745769558948, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0197_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0197 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0197_first hr
  · exact w150D6Samples0197_second hr
  · exact w150D6Samples0197_third hr
  · exact w150D6Samples0197_fourth hr
  · exact w150D6Samples0197_fifth hr

theorem w150D6Charge0197_checked :
    blockCheck w150D6Packet0197 w150D6Samples0197 MeshSide.shared 20000000 w150D6Charge0197 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0197_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0197 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0197 b :=
  blockPrices_sound w150D6Charge0197_checked w150D6Charge0197_columns hb

theorem w150D6Charge0197_peak :
    packetPeaks w150D6Packet0197 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0197_checked w150D6Charge0197_columns (by decide)

def w150D6Charge0198 : Component → Lanes × Lanes
  | .rough => (⟨409691551743124820000000, 0⟩, ⟨409691677149869320000000, 0⟩)
  | .score .first => (⟨263145662098557383823158, 0⟩, ⟨263145742647547648987708, 0⟩)
  | .residual .first => (⟨263145662098557383823158, 0⟩, ⟨263145742647547648987708, 0⟩)
  | .score .second => (⟨983259724183499568000000, 0⟩, ⟨983260025159686368000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨938086846904216405159426, 0⟩, ⟨938087134052967771868276, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨4891175856106258499186510, 0⟩, ⟨4891177347973177728281260, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨456699560390130961846800, 0⟩, ⟨456699700186045325776800, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0198_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0198 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0198_first hr
  · exact w150D6Samples0198_second hr
  · exact w150D6Samples0198_third hr
  · exact w150D6Samples0198_fourth hr
  · exact w150D6Samples0198_fifth hr

theorem w150D6Charge0198_checked :
    blockCheck w150D6Packet0198 w150D6Samples0198 MeshSide.shared 20000000 w150D6Charge0198 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0198_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0198 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0198 b :=
  blockPrices_sound w150D6Charge0198_checked w150D6Charge0198_columns hb

theorem w150D6Charge0198_peak :
    packetPeaks w150D6Packet0198 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0198_checked w150D6Charge0198_columns (by decide)

def w150D6Charge0199 : Component → Lanes × Lanes
  | .rough => (⟨27110766102797120000000, 0⟩, ⟨27110771562074720000000, 0⟩)
  | .score .first => (⟨0, 243579977680970614598928⟩, ⟨0, 243579928631436450014688⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 325329258744896640000000⟩, ⟨0, 325329193233565440000000⟩)
  | .residual .second => (⟨325329193233565440000000, 0⟩, ⟨325329258744896640000000, 0⟩)
  | .score .third => (⟨0, 130548927427990361110912⟩, ⟨0, 130548901139441782557952⟩)
  | .residual .third => (⟨130548901139441782557952, 0⟩, ⟨130548927427990361110912, 0⟩)
  | .score .fourth => (⟨108443129477027126713088, 0⟩, ⟨108443151314150628979328, 0⟩)
  | .residual .fourth => (⟨216886063756538313286912, 0⟩, ⟨216886107430746011020672, 0⟩)
  | .score .fifth => (⟨144567517718009006108256, 0⟩, ⟨144567546829477423229136, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0199_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0199 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0199_first hr
  · exact w150D6Samples0199_second hr
  · exact w150D6Samples0199_third hr
  · exact w150D6Samples0199_fourth hr
  · exact w150D6Samples0199_fifth hr

theorem w150D6Charge0199_checked :
    blockCheck w150D6Packet0199 w150D6Samples0199 MeshSide.shared 20000000 w150D6Charge0199 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0199_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0199 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0199 b :=
  blockPrices_sound w150D6Charge0199_checked w150D6Charge0199_columns hb

theorem w150D6Charge0199_peak :
    packetPeaks w150D6Packet0199 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0199_checked w150D6Charge0199_columns (by decide)

def w150D6Charge0200 : Component → Lanes × Lanes
  | .rough => (⟨49290268928112500000000, 0⟩, ⟨49290294629619360000000, 0⟩)
  | .score .first => (⟨0, 442854562006141231281264⟩, ⟨0, 442854331087871236938750⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 591483535555432320000000⟩, ⟨0, 591483227137350000000000⟩)
  | .residual .second => (⟨591483227137350000000000, 0⟩, ⟨591483535555432320000000, 0⟩)
  | .score .third => (⟨0, 224460662418416215117296⟩, ⟨0, 224460545377580929048750⟩)
  | .residual .third => (⟨224460545377580929048750, 0⟩, ⟨224460662418416215117296, 0⟩)
  | .score .fourth => (⟨203733228223168129866250, 0⟩, ⟨203733334456123978099152, 0⟩)
  | .residual .fourth => (⟨387749998914181870133750, 0⟩, ⟨387750201099308341900848, 0⟩)
  | .score .fifth => (⟨251190677933403909043750, 0⟩, ⟨251190808912176645893040, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0200_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0200 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0200_first hr
  · exact w150D6Samples0200_second hr
  · exact w150D6Samples0200_third hr
  · exact w150D6Samples0200_fourth hr
  · exact w150D6Samples0200_fifth hr

theorem w150D6Charge0200_checked :
    blockCheck w150D6Packet0200 w150D6Samples0200 MeshSide.shared 20000000 w150D6Charge0200 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0200_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0200 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0200 b :=
  blockPrices_sound w150D6Charge0200_checked w150D6Charge0200_columns hb

theorem w150D6Charge0200_peak :
    packetPeaks w150D6Packet0200 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0200_checked w150D6Charge0200_columns (by decide)

def w150D6Charge0201 : Component → Lanes × Lanes
  | .rough => (⟨37281594676730980000000, 0⟩, ⟨37281604720277660000000, 0⟩)
  | .score .first => (⟨0, 334961047673740597561434⟩, ⟨0, 334960957436291229854502⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 447379256643331920000000⟩, ⟨0, 447379136120771760000000⟩)
  | .residual .second => (⟨447379136120771760000000, 0⟩, ⟨447379256643331920000000, 0⟩)
  | .score .third => (⟨0, 169774876665201614296426⟩, ⟨0, 169774830928385517677078⟩)
  | .residual .third => (⟨169774830928385517677078, 0⟩, ⟨169774876665201614296426, 0⟩)
  | .score .fourth => (⟨154097346230262118929986, 0⟩, ⟨154097387743612165990462, 0⟩)
  | .residual .fourth => (⟨293281789890509641070014, 0⟩, ⟨293281868899719754009538, 0⟩)
  | .score .fifth => (⟨189992654634214598823470, 0⟩, ⟨189992705817650077425490, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0201_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0201 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0201_first hr
  · exact w150D6Samples0201_second hr
  · exact w150D6Samples0201_third hr
  · exact w150D6Samples0201_fourth hr
  · exact w150D6Samples0201_fifth hr

theorem w150D6Charge0201_checked :
    blockCheck w150D6Packet0201 w150D6Samples0201 MeshSide.shared 20000000 w150D6Charge0201 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0201_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0201 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0201 b :=
  blockPrices_sound w150D6Charge0201_checked w150D6Charge0201_columns hb

theorem w150D6Charge0201_peak :
    packetPeaks w150D6Packet0201 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0201_checked w150D6Charge0201_columns (by decide)

def w150D6Charge0202 : Component → Lanes × Lanes
  | .rough => (⟨7329792986438500000000, 0⟩, ⟨7329795992902020000000, 0⟩)
  | .score .first => (⟨0, 67772454057077753309766⟩, ⟨0, 67772426258840124214550⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 87957551914824240000000⟩, ⟨0, 87957515837262000000000⟩)
  | .residual .second => (⟨87957515837262000000000, 0⟩, ⟨87957551914824240000000, 0⟩)
  | .score .third => (⟨0, 37212846510652066594560⟩, ⟨0, 37212831247053240928000⟩)
  | .residual .third => (⟨37212831247053240928000, 0⟩, ⟨37212846510652066594560, 0⟩)
  | .score .fourth => (⟨20523437953530967452400, 0⟩, ⟨20523446371636038964848, 0⟩)
  | .residual .fourth => (⟨67434077883731032547600, 0⟩, ⟨67434105543188201035152, 0⟩)
  | .score .fifth => (⟨40691453512170233395950, 0⟩, ⟨40691470202596659689694, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0202_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0202 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0202_first hr
  · exact w150D6Samples0202_second hr
  · exact w150D6Samples0202_third hr
  · exact w150D6Samples0202_fourth hr
  · exact w150D6Samples0202_fifth hr

theorem w150D6Charge0202_checked :
    blockCheck w150D6Packet0202 w150D6Samples0202 MeshSide.shared 20000000 w150D6Charge0202 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0202_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0202 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0202 b :=
  blockPrices_sound w150D6Charge0202_checked w150D6Charge0202_columns hb

theorem w150D6Charge0202_peak :
    packetPeaks w150D6Packet0202 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0202_checked w150D6Charge0202_columns (by decide)

def w150D6Charge0203 : Component → Lanes × Lanes
  | .rough => (⟨51202273785766780000000, 0⟩, ⟨51202293222789600000000, 0⟩)
  | .score .first => (⟨0, 473424508460929809193680⟩, ⟨0, 473424328743139934761274⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 614427518673475200000000⟩, ⟨0, 614427285429201360000000⟩)
  | .residual .second => (⟨614427285429201360000000, 0⟩, ⟨614427518673475200000000, 0⟩)
  | .score .third => (⟨0, 246558985160942200549200⟩, ⟨0, 246558891564106601860810⟩)
  | .residual .third => (⟨246558891564106601860810, 0⟩, ⟨246558985160942200549200, 0⟩)
  | .score .fourth => (⟨150193457616963847648046, 0⟩, ⟨150193514632276787268720, 0⟩)
  | .residual .fourth => (⟨464233827812237512351954, 0⟩, ⟨464234004041198412731280, 0⟩)
  | .score .fifth => (⟨272149808483142352811522, 0⟩, ⟨272149911794609731745040, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0203_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0203 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0203_first hr
  · exact w150D6Samples0203_second hr
  · exact w150D6Samples0203_third hr
  · exact w150D6Samples0203_fourth hr
  · exact w150D6Samples0203_fifth hr

theorem w150D6Charge0203_checked :
    blockCheck w150D6Packet0203 w150D6Samples0203 MeshSide.shared 20000000 w150D6Charge0203 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0203_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0203 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0203 b :=
  blockPrices_sound w150D6Charge0203_checked w150D6Charge0203_columns hb

theorem w150D6Charge0203_peak :
    packetPeaks w150D6Packet0203 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0203_checked w150D6Charge0203_columns (by decide)

def w150D6Charge0204 : Component → Lanes × Lanes
  | .rough => (⟨12981512130610880000000, 0⟩, ⟨12981514927784720000000, 0⟩)
  | .score .first => (⟨0, 120029141996110589441176⟩, ⟨0, 120029116132998472182304⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 155778179133416640000000⟩, ⟨0, 155778145567330560000000⟩)
  | .residual .second => (⟨155778145567330560000000, 0⟩, ⟨155778179133416640000000, 0⟩)
  | .score .third => (⟨0, 62511050677347798948440⟩, ⟨0, 62511037207866260137760⟩)
  | .residual .third => (⟨62511037207866260137760, 0⟩, ⟨62511050677347798948440, 0⟩)
  | .score .fourth => (⟨38079132972703957112416, 0⟩, ⟨38079141177753841090504, 0⟩)
  | .residual .fourth => (⟨117699012594626602887584, 0⟩, ⟨117699037955662798909496, 0⟩)
  | .score .fifth => (⟨68999202163350430206112, 0⟩, ⟨68999217030860573118328, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0204_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0204 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0204_first hr
  · exact w150D6Samples0204_second hr
  · exact w150D6Samples0204_third hr
  · exact w150D6Samples0204_fourth hr
  · exact w150D6Samples0204_fifth hr

theorem w150D6Charge0204_checked :
    blockCheck w150D6Packet0204 w150D6Samples0204 MeshSide.shared 20000000 w150D6Charge0204 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0204_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0204 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0204 b :=
  blockPrices_sound w150D6Charge0204_checked w150D6Charge0204_columns hb

theorem w150D6Charge0204_peak :
    packetPeaks w150D6Packet0204 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0204_checked w150D6Charge0204_columns (by decide)

def w150D6Charge0205 : Component → Lanes × Lanes
  | .rough => (⟨44495828955447920000000, 0⟩, ⟨44495839419895880000000, 0⟩)
  | .score .first => (⟨0, 411415574967737475997804⟩, ⟨0, 411415478211795115725736⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 533950073038750560000000⟩, ⟨0, 533949947465375040000000⟩)
  | .residual .second => (⟨533949947465375040000000, 0⟩, ⟨533950073038750560000000, 0⟩)
  | .score .third => (⟨0, 214264797936252711645260⟩, ⟨0, 214264747545859881764840⟩)
  | .residual .third => (⟨214264747545859881764840, 0⟩, ⟨214264797936252711645260, 0⟩)
  | .score .fourth => (⟨130521203576109093226744, 0⟩, ⟨130521234271847875086916, 0⟩)
  | .residual .fourth => (⟨403428743889265946773256, 0⟩, ⟨403428838766902684913084, 0⟩)
  | .score .fifth => (⟨236503780656124334360008, 0⟩, ⟨236503836276652440427612, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0205_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0205 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0205_first hr
  · exact w150D6Samples0205_second hr
  · exact w150D6Samples0205_third hr
  · exact w150D6Samples0205_fourth hr
  · exact w150D6Samples0205_fifth hr

theorem w150D6Charge0205_checked :
    blockCheck w150D6Packet0205 w150D6Samples0205 MeshSide.shared 20000000 w150D6Charge0205 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0205_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0205 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0205 b :=
  blockPrices_sound w150D6Charge0205_checked w150D6Charge0205_columns hb

theorem w150D6Charge0205_peak :
    packetPeaks w150D6Packet0205 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0205_checked w150D6Charge0205_columns (by decide)

def w150D6Charge0206 : Component → Lanes × Lanes
  | .rough => (⟨511441933688360000000, 0⟩, ⟨511441960099260000000, 0⟩)
  | .score .first => (⟨0, 4862635036277265974442⟩, ⟨0, 4862634785170439200412⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6137303521191120000000⟩, ⟨0, 6137303204260320000000⟩)
  | .residual .second => (⟨6137303204260320000000, 0⟩, ⟨6137303521191120000000, 0⟩)
  | .score .third => (⟨0, 2730315719540040174864⟩, ⟨0, 2730315578546337931104⟩)
  | .residual .third => (⟨2730315578546337931104, 0⟩, ⟨2730315719540040174864, 0⟩)
  | .score .fourth => (⟨818308321362016852064, 0⟩, ⟨818308363619520238224, 0⟩)
  | .residual .fourth => (⟨5318994882898303147936, 0⟩, ⟨5318995157571599761776, 0⟩)
  | .score .fifth => (⟨2951302835915360231916, 0⟩, ⟨2951302988320861100706, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0206_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0206 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0206_first hr
  · exact w150D6Samples0206_second hr
  · exact w150D6Samples0206_third hr
  · exact w150D6Samples0206_fourth hr
  · exact w150D6Samples0206_fifth hr

theorem w150D6Charge0206_checked :
    blockCheck w150D6Packet0206 w150D6Samples0206 MeshSide.shared 20000000 w150D6Charge0206 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0206_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0206 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0206 b :=
  blockPrices_sound w150D6Charge0206_checked w150D6Charge0206_columns hb

theorem w150D6Charge0206_peak :
    packetPeaks w150D6Packet0206 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0206_checked w150D6Charge0206_columns (by decide)

def w150D6Charge0207 : Component → Lanes × Lanes
  | .rough => (⟨11720739925900460000000, 0⟩, ⟨11720749314033360000000, 0⟩)
  | .score .first => (⟨0, 111437329574562240561912⟩, ⟨0, 111437240315042048070482⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 140648991768400320000000⟩, ⟨0, 140648879110805520000000⟩)
  | .residual .second => (⟨140648879110805520000000, 0⟩, ⟨140648991768400320000000, 0⟩)
  | .score .third => (⟨0, 59505399201321826914744⟩, ⟨0, 59505351538447977996834⟩)
  | .residual .third => (⟨59505351538447977996834, 0⟩, ⟨59505399201321826914744, 0⟩)
  | .score .fourth => (⟨20315976943978621964422, 0⟩, ⟨20315993216764533878952, 0⟩)
  | .residual .fourth => (⟨120332902166826898035578, 0⟩, ⟨120332998551635786121048, 0⟩)
  | .score .fifth => (⟨64865250594858228715018, 0⟩, ⟨64865302550929008056088, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0207_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0207 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0207_first hr
  · exact w150D6Samples0207_second hr
  · exact w150D6Samples0207_third hr
  · exact w150D6Samples0207_fourth hr
  · exact w150D6Samples0207_fifth hr

theorem w150D6Charge0207_checked :
    blockCheck w150D6Packet0207 w150D6Samples0207 MeshSide.shared 20000000 w150D6Charge0207 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0207_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0207 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0207 b :=
  blockPrices_sound w150D6Charge0207_checked w150D6Charge0207_columns hb

theorem w150D6Charge0207_peak :
    packetPeaks w150D6Packet0207 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0207_checked w150D6Charge0207_columns (by decide)

def w150D6Charge0208 : Component → Lanes × Lanes
  | .rough => (⟨5422376766286320000000, 0⟩, ⟨5422378703682100000000, 0⟩)
  | .score .first => (⟨0, 51554332107148580019070⟩, ⟨0, 51554313686977115919144⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 65068544444185200000000⟩, ⟨0, 65068521195435840000000⟩)
  | .residual .second => (⟨65068521195435840000000, 0⟩, ⟨65068544444185200000000, 0⟩)
  | .score .third => (⟨0, 27529025725089486220590⟩, ⟨0, 27529015889070797396328⟩)
  | .residual .third => (⟨27529015889070797396328, 0⟩, ⟨27529025725089486220590, 0⟩)
  | .score .fourth => (⟨9398799227854634877624, 0⟩, ⟨9398802586011905380970, 0⟩)
  | .residual .fourth => (⟨55669721967581205122376, 0⟩, ⟨55669741858173294619030, 0⟩)
  | .score .fifth => (⟨30008670953244238046856, 0⟩, ⟨30008681675234792023430, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0208_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0208 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0208_first hr
  · exact w150D6Samples0208_second hr
  · exact w150D6Samples0208_third hr
  · exact w150D6Samples0208_fourth hr
  · exact w150D6Samples0208_fifth hr

theorem w150D6Charge0208_checked :
    blockCheck w150D6Packet0208 w150D6Samples0208 MeshSide.shared 20000000 w150D6Charge0208 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0208_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0208 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0208 b :=
  blockPrices_sound w150D6Charge0208_checked w150D6Charge0208_columns hb

theorem w150D6Charge0208_peak :
    packetPeaks w150D6Packet0208 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0208_checked w150D6Charge0208_columns (by decide)

def w150D6ChargePage013 : Component → Lanes × Lanes
  | .rough => (⟨2995547061843233200000000, 0⟩, ⟨2995547891486299820000000, 0⟩)
  | .score .first => (⟨512017235532323199365174, 6522485354629039304746458⟩, ⟨512017390530214274452398, 6522483524744562055721874⟩)
  | .residual .first => (⟨512017235532323199365174, 0⟩, ⟨512017390530214274452398, 0⟩)
  | .score .second => (⟨1630389674523591216000000, 12264824024066640816000000⟩, ⟨1630390167355926096000000, 12264820753883944464000000⟩)
  | .residual .second => (⟨12264820753883944464000000, 0⟩, ⟨12264824024066640816000000, 0⟩)
  | .score .third => (⟨2085170657965012698452148, 1975180239727431277954122⟩, ⟨2085171263635587398810102, 1975179678831458899449580⟩)
  | .residual .third => (⟨1975179678831458899449580, 0⟩, ⟨1975180239727431277954122, 0⟩)
  | .score .fourth => (⟨31692738366710755733491236, 0⟩, ⟨31692747036512167851535422, 0⟩)
  | .residual .fourth => (⟨2132035133758397325356960, 0⟩, ⟨2132035899304106885021924, 0⟩)
  | .score .fifth => (⟨9122168037475138903065010, 0⟩, ⟨9122170512666601019443218, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage013_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page013.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage013 b := by
  have h1 := w150D6Charge0193_price hb
  have h2 := w150D6Charge0194_price hb
  have h3 := w150D6Charge0195_price hb
  have h4 := w150D6Charge0196_price hb
  have h5 := w150D6Charge0197_price hb
  have h6 := w150D6Charge0198_price hb
  have h7 := w150D6Charge0199_price hb
  have h8 := w150D6Charge0200_price hb
  have h9 := w150D6Charge0201_price hb
  have h10 := w150D6Charge0202_price hb
  have h11 := w150D6Charge0203_price hb
  have h12 := w150D6Charge0204_price hb
  have h13 := w150D6Charge0205_price hb
  have h14 := w150D6Charge0206_price hb
  have h15 := w150D6Charge0207_price hb
  have h16 := w150D6Charge0208_price hb
  simp only [w150D6Page013, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage013_peak :
    packetPeaks (w150D6Page013.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page013, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0193_peak, w150D6Charge0194_peak, w150D6Charge0195_peak, w150D6Charge0196_peak, w150D6Charge0197_peak, w150D6Charge0198_peak, w150D6Charge0199_peak, w150D6Charge0200_peak, w150D6Charge0201_peak, w150D6Charge0202_peak, w150D6Charge0203_peak, w150D6Charge0204_peak, w150D6Charge0205_peak, w150D6Charge0206_peak, w150D6Charge0207_peak, w150D6Charge0208_peak]


end Goldbach.DS7.Finite
