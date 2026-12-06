import Goldbach.DoubleSieve7Data150DegreeD6Page021
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0075
import Goldbach.DoubleSieve7Data150SamplesD6Part0076
import Goldbach.DoubleSieve7Data150SamplesD6Part0077

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0321 : Component → Lanes × Lanes
  | .rough => (⟨80662386022161560000000, 0⟩, ⟨80662398973026820000000, 0⟩)
  | .score .first => (⟨0, 682528365459662174885942⟩, ⟨0, 682528255875357595103236⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 967948787676321840000000⟩, ⟨0, 967948632265938720000000⟩)
  | .residual .second => (⟨967948632265938720000000, 0⟩, ⟨967948787676321840000000, 0⟩)
  | .score .third => (⟨0, 325442120078313571205718⟩, ⟨0, 325442067826494870991044⟩)
  | .residual .third => (⟨325442067826494870991044, 0⟩, ⟨325442120078313571205718, 0⟩)
  | .score .fourth => (⟨405104925892262816020304, 0⟩, ⟨405104990934466129365688, 0⟩)
  | .residual .fourth => (⟨562843706373675903979696, 0⟩, ⟨562843796741855710634312, 0⟩)
  | .score .fifth => (⟨357914913402854411979632, 0⟩, ⟨357914970868397481228904, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0321_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0321 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0321_first hr
  · exact w150D6Samples0321_second hr
  · exact w150D6Samples0321_third hr
  · exact w150D6Samples0321_fourth hr
  · exact w150D6Samples0321_fifth hr

theorem w150D6Charge0321_checked :
    blockCheck w150D6Packet0321 w150D6Samples0321 MeshSide.shared 20000000 w150D6Charge0321 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0321_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0321 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0321 b :=
  blockPrices_sound w150D6Charge0321_checked w150D6Charge0321_columns hb

theorem w150D6Charge0321_peak :
    packetPeaks w150D6Packet0321 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0321_checked w150D6Charge0321_columns (by decide)

def w150D6Charge0322 : Component → Lanes × Lanes
  | .rough => (⟨17068705912310720000000, 0⟩, ⟨17068715723064300000000, 0⟩)
  | .score .first => (⟨0, 144427673752356238521330⟩, ⟨0, 144427590738241977872032⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 204824588676771600000000⟩, ⟨0, 204824470947728640000000⟩)
  | .residual .second => (⟨204824470947728640000000, 0⟩, ⟨204824588676771600000000, 0⟩)
  | .score .third => (⟨0, 68143642019521426274460⟩, ⟨0, 68143602851930217646784⟩)
  | .residual .third => (⟨68143602851930217646784, 0⟩, ⟨68143642019521426274460, 0⟩)
  | .score .fourth => (⟨80223023613837040326464, 0⟩, ⟨80223069724439692998660, 0⟩)
  | .residual .fourth => (⟨124601447333891599673536, 0⟩, ⟨124601518952331907001340, 0⟩)
  | .score .fifth => (⟨73778324047702232533184, 0⟩, ⟨73778366454019412990460, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0322_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0322 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0322_first hr
  · exact w150D6Samples0322_second hr
  · exact w150D6Samples0322_third hr
  · exact w150D6Samples0322_fourth hr
  · exact w150D6Samples0322_fifth hr

theorem w150D6Charge0322_checked :
    blockCheck w150D6Packet0322 w150D6Samples0322 MeshSide.shared 20000000 w150D6Charge0322 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0322_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0322 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0322 b :=
  blockPrices_sound w150D6Charge0322_checked w150D6Charge0322_columns hb

theorem w150D6Charge0322_peak :
    packetPeaks w150D6Packet0322 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0322_checked w150D6Charge0322_columns (by decide)

def w150D6Charge0323 : Component → Lanes × Lanes
  | .rough => (⟨216096347258783860000000, 0⟩, ⟨216096369130914600000000, 0⟩)
  | .score .first => (⟨0, 1890013095693486341564100⟩, ⟨0, 1890012904396364156801810⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2593156429570975200000000⟩, ⟨0, 2593156167105406320000000⟩)
  | .residual .second => (⟨2593156167105406320000000, 0⟩, ⟨2593156429570975200000000, 0⟩)
  | .score .third => (⟨0, 1018978463549491177870860⟩, ⟨0, 1018978360413884292699926⟩)
  | .residual .third => (⟨1018978360413884292699926, 0⟩, ⟨1018978463549491177870860, 0⟩)
  | .score .fourth => (⟨1104493778941177763806778, 0⟩, ⟨1104493890732203576882580, 0⟩)
  | .residual .fourth => (⟨1488662388164228556193222, 0⟩, ⟨1488662538838771623117420, 0⟩)
  | .score .fifth => (⟨1128617802715585729409808, 0⟩, ⟨1128617916948317793710880, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0323_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0323 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0323_first hr
  · exact w150D6Samples0323_second hr
  · exact w150D6Samples0323_third hr
  · exact w150D6Samples0323_fourth hr
  · exact w150D6Samples0323_fifth hr

theorem w150D6Charge0323_checked :
    blockCheck w150D6Packet0323 w150D6Samples0323 MeshSide.shared 20000000 w150D6Charge0323 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0323_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0323 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0323 b :=
  blockPrices_sound w150D6Charge0323_checked w150D6Charge0323_columns hb

theorem w150D6Charge0323_peak :
    packetPeaks w150D6Packet0323 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0323_checked w150D6Charge0323_columns (by decide)

def w150D6Charge0324 : Component → Lanes × Lanes
  | .rough => (⟨74419870631863420000000, 0⟩, ⟨74419882021301580000000, 0⟩)
  | .score .first => (⟨0, 650888083709603994980430⟩, ⟨0, 650887984095772621672070⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 893038584255618960000000⟩, ⟨0, 893038447582361040000000⟩)
  | .residual .second => (⟨893038447582361040000000, 0⟩, ⟨893038584255618960000000, 0⟩)
  | .score .third => (⟨0, 347770166463938817288612⟩, ⟨0, 347770113240167195342388⟩)
  | .residual .third => (⟨347770113240167195342388, 0⟩, ⟨347770166463938817288612, 0⟩)
  | .score .fourth => (⟨356388953811564635907242, 0⟩, ⟨356389008354389232084258, 0⟩)
  | .residual .fourth => (⟨536649493770796404092758, 0⟩, ⟨536649575901229727915742, 0⟩)
  | .score .fifth => (⟨380135791265136640626276, 0⟩, ⟨380135849442247810760724, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0324_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0324 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0324_first hr
  · exact w150D6Samples0324_second hr
  · exact w150D6Samples0324_third hr
  · exact w150D6Samples0324_fourth hr
  · exact w150D6Samples0324_fifth hr

theorem w150D6Charge0324_checked :
    blockCheck w150D6Packet0324 w150D6Samples0324 MeshSide.shared 20000000 w150D6Charge0324 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0324_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0324 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0324 b :=
  blockPrices_sound w150D6Charge0324_checked w150D6Charge0324_columns hb

theorem w150D6Charge0324_peak :
    packetPeaks w150D6Packet0324 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0324_checked w150D6Charge0324_columns (by decide)

def w150D6Charge0325 : Component → Lanes × Lanes
  | .rough => (⟨1871879329382920000000, 0⟩, ⟨1871880292804120000000, 0⟩)
  | .score .first => (⟨0, 16371761733891242973020⟩, ⟨0, 16371753307656725512820⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 22462563513649440000000⟩, ⟨0, 22462551952595040000000⟩)
  | .residual .second => (⟨22462551952595040000000, 0⟩, ⟨22462563513649440000000, 0⟩)
  | .score .third => (⟨0, 8668254029465618147644⟩, ⟨0, 8668249568080063165204⟩)
  | .residual .third => (⟨8668249568080063165204, 0⟩, ⟨8668254029465618147644, 0⟩)
  | .score .fourth => (⟨8361072672624862486868, 0⟩, ⟨8361076975912227812348, 0⟩)
  | .residual .fourth => (⟨14101479279970177513132, 0⟩, ⟨14101486537737212187652, 0⟩)
  | .score .fifth => (⟨9346710546323506074576, 0⟩, ⟨9346715356900207917936, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0325_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0325 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0325_first hr
  · exact w150D6Samples0325_second hr
  · exact w150D6Samples0325_third hr
  · exact w150D6Samples0325_fourth hr
  · exact w150D6Samples0325_fifth hr

theorem w150D6Charge0325_checked :
    blockCheck w150D6Packet0325 w150D6Samples0325 MeshSide.shared 20000000 w150D6Charge0325 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0325_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0325 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0325 b :=
  blockPrices_sound w150D6Charge0325_checked w150D6Charge0325_columns hb

theorem w150D6Charge0325_peak :
    packetPeaks w150D6Packet0325 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0325_checked w150D6Charge0325_columns (by decide)

def w150D6Charge0326 : Component → Lanes × Lanes
  | .rough => (⟨130110643203275000000000, 0⟩, ⟨130110655224523660000000, 0⟩)
  | .score .first => (⟨0, 1134965849541920684858290⟩, ⟨0, 1134965744679588891912500⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1561327862694283920000000⟩, ⟨0, 1561327718439300000000000⟩)
  | .residual .second => (⟨1561327718439300000000000, 0⟩, ⟨1561327862694283920000000, 0⟩)
  | .score .third => (⟨0, 547466187634131485706288⟩, ⟨0, 547466137052361967020000⟩)
  | .residual .third => (⟨547466137052361967020000, 0⟩, ⟨547466187634131485706288, 0⟩)
  | .score .fourth => (⟨586944373468421269157500, 0⟩, ⟨586944427697684066885318, 0⟩)
  | .residual .fourth => (⟨974383344970878730842500, 0⟩, ⟨974383434996599853114682, 0⟩)
  | .score .fifth => (⟨611778110527250516290000, 0⟩, ⟨611778167050964567131976, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0326_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0326 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0326_first hr
  · exact w150D6Samples0326_second hr
  · exact w150D6Samples0326_third hr
  · exact w150D6Samples0326_fourth hr
  · exact w150D6Samples0326_fifth hr

theorem w150D6Charge0326_checked :
    blockCheck w150D6Packet0326 w150D6Samples0326 MeshSide.shared 20000000 w150D6Charge0326 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0326_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0326 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0326 b :=
  blockPrices_sound w150D6Charge0326_checked w150D6Charge0326_columns hb

theorem w150D6Charge0326_peak :
    packetPeaks w150D6Packet0326 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0326_checked w150D6Charge0326_columns (by decide)

def w150D6Charge0327 : Component → Lanes × Lanes
  | .rough => (⟨61204267984243300000000, 0⟩, ⟨61204279999253640000000, 0⟩)
  | .score .first => (⟨0, 533889922582309440891660⟩, ⟨0, 533889817774395021728950⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 734451359991043680000000⟩, ⟨0, 734451215810919600000000⟩)
  | .residual .second => (⟨734451215810919600000000, 0⟩, ⟨734451359991043680000000, 0⟩)
  | .score .third => (⟨0, 254939640782239120191324⟩, ⟨0, 254939590735046013568030⟩)
  | .residual .third => (⟨254939590735046013568030, 0⟩, ⟨254939640782239120191324, 0⟩)
  | .score .fourth => (⟨256378258258283636577830, 0⟩, ⟨256378308587901576253164, 0⟩)
  | .residual .fourth => (⟨478072957552635963422170, 0⟩, ⟨478073051403142103746836, 0⟩)
  | .score .fifth => (⟨280757356496705372685380, 0⟩, ⟨280757411612184283525704, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0327_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0327 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0327_first hr
  · exact w150D6Samples0327_second hr
  · exact w150D6Samples0327_third hr
  · exact w150D6Samples0327_fourth hr
  · exact w150D6Samples0327_fifth hr

theorem w150D6Charge0327_checked :
    blockCheck w150D6Packet0327 w150D6Samples0327 MeshSide.shared 20000000 w150D6Charge0327 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0327_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0327 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0327 b :=
  blockPrices_sound w150D6Charge0327_checked w150D6Charge0327_columns hb

theorem w150D6Charge0327_peak :
    packetPeaks w150D6Packet0327 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0327_checked w150D6Charge0327_columns (by decide)

def w150D6Charge0328 : Component → Lanes × Lanes
  | .rough => (⟨5125310756710280000000, 0⟩, ⟨5125311362674720000000, 0⟩)
  | .score .first => (⟨0, 44708508729487640549680⟩, ⟨0, 44708503443610444327820⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 61503736352096640000000⟩, ⟨0, 61503729080523360000000⟩)
  | .residual .second => (⟨61503729080523360000000, 0⟩, ⟨61503736352096640000000, 0⟩)
  | .score .third => (⟨0, 21132075948652792282208⟩, ⟨0, 21132073450212080656792⟩)
  | .residual .third => (⟨21132073450212080656792, 0⟩, ⟨21132075948652792282208, 0⟩)
  | .score .fourth => (⟨19817900207050132827412, 0⟩, ⟨19817902550116411339088, 0⟩)
  | .residual .fourth => (⟨41685828873473227172588, 0⟩, ⟨41685833801980228660912, 0⟩)
  | .score .fifth => (⟨22922714544967615943008, 0⟩, ⟨22922717255115457092992, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0328_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0328 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0328_first hr
  · exact w150D6Samples0328_second hr
  · exact w150D6Samples0328_third hr
  · exact w150D6Samples0328_fourth hr
  · exact w150D6Samples0328_fifth hr

theorem w150D6Charge0328_checked :
    blockCheck w150D6Packet0328 w150D6Samples0328 MeshSide.shared 20000000 w150D6Charge0328 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0328_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0328 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0328 b :=
  blockPrices_sound w150D6Charge0328_checked w150D6Charge0328_columns hb

theorem w150D6Charge0328_peak :
    packetPeaks w150D6Packet0328 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0328_checked w150D6Charge0328_columns (by decide)

def w150D6Charge0329 : Component → Lanes × Lanes
  | .rough => (⟨209116612585562080000000, 0⟩, ⟨209116663586165460000000, 0⟩)
  | .score .first => (⟨0, 1878833737077867556608654⟩, ⟨0, 1878833278856831516653392⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2509399963033985520000000⟩, ⟨0, 2509399351026744960000000⟩)
  | .residual .second => (⟨2509399351026744960000000, 0⟩, ⟨2509399963033985520000000, 0⟩)
  | .score .third => (⟨0, 916092780070021331016402⟩, ⟨0, 916092556647919359781296⟩)
  | .residual .third => (⟨916092556647919359781296, 0⟩, ⟨916092780070021331016402, 0⟩)
  | .score .fourth => (⟨836467746865246350484896, 0⟩, ⟨836467950867976074225852, 0⟩)
  | .residual .fourth => (⟨1672931604161498609515104, 0⟩, ⟨1672932012166009445774148, 0⟩)
  | .score .fifth => (⟨1038634117891592172081600, 0⟩, ⟨1038634371199859021764200, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0329_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0329 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0329_first hr
  · exact w150D6Samples0329_second hr
  · exact w150D6Samples0329_third hr
  · exact w150D6Samples0329_fourth hr
  · exact w150D6Samples0329_fifth hr

theorem w150D6Charge0329_checked :
    blockCheck w150D6Packet0329 w150D6Samples0329 MeshSide.shared 20000000 w150D6Charge0329 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0329_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0329 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0329 b :=
  blockPrices_sound w150D6Charge0329_checked w150D6Charge0329_columns hb

theorem w150D6Charge0329_peak :
    packetPeaks w150D6Packet0329 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0329_checked w150D6Charge0329_columns (by decide)

def w150D6Charge0330 : Component → Lanes × Lanes
  | .rough => (⟨91554774714251260000000, 0⟩, ⟨91554795687200480000000, 0⟩)
  | .score .first => (⟨0, 822585039271655607897552⟩, ⟨0, 822584850837678684196074⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1098657548246405760000000⟩, ⟨0, 1098657296571015120000000⟩)
  | .residual .second => (⟨1098657296571015120000000, 0⟩, ⟨1098657548246405760000000, 0⟩)
  | .score .third => (⟨0, 397207368225865917663680⟩, ⟨0, 397207277235438806967160⟩)
  | .residual .third => (⟨397207277235438806967160, 0⟩, ⟨397207368225865917663680, 0⟩)
  | .score .fourth => (⟨336718685567677856007840, 0⟩, ⟨336718762701654930136320, 0⟩)
  | .residual .fourth => (⟨761938611003337263992160, 0⟩, ⟨761938785544750829863680, 0⟩)
  | .score .fifth => (⟨444224224687420684776300, 0⟩, ⟨444224326448275164962400, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0330_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0330 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0330_first hr
  · exact w150D6Samples0330_second hr
  · exact w150D6Samples0330_third hr
  · exact w150D6Samples0330_fourth hr
  · exact w150D6Samples0330_fifth hr

theorem w150D6Charge0330_checked :
    blockCheck w150D6Packet0330 w150D6Samples0330 MeshSide.shared 20000000 w150D6Charge0330 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0330_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0330 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0330 b :=
  blockPrices_sound w150D6Charge0330_checked w150D6Charge0330_columns hb

theorem w150D6Charge0330_peak :
    packetPeaks w150D6Packet0330 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0330_checked w150D6Charge0330_columns (by decide)

def w150D6Charge0331 : Component → Lanes × Lanes
  | .rough => (⟨15001105206420240000000, 0⟩, ⟨15001106853545020000000, 0⟩)
  | .score .first => (⟨0, 134779243158386972237898⟩, ⟨0, 134779228359596896066776⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 180013282242540240000000⟩, ⟨0, 180013262477042880000000⟩)
  | .residual .second => (⟨180013262477042880000000, 0⟩, ⟨180013282242540240000000, 0⟩)
  | .score .third => (⟨0, 64447129718044322096666⟩, ⟨0, 64447122641735527363992⟩)
  | .residual .third => (⟨64447122641735527363992, 0⟩, ⟨64447129718044322096666, 0⟩)
  | .score .fourth => (⟨50337135588444872090832, 0⟩, ⟨50337141115473863692236, 0⟩)
  | .residual .fourth => (⟨129676126888598007909168, 0⟩, ⟨129676141127066376307764, 0⟩)
  | .score .fifth => (⟨71063835628062217737600, 0⟩, ⟨71063843430887610544800, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0331_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0331 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0331_first hr
  · exact w150D6Samples0331_second hr
  · exact w150D6Samples0331_third hr
  · exact w150D6Samples0331_fourth hr
  · exact w150D6Samples0331_fifth hr

theorem w150D6Charge0331_checked :
    blockCheck w150D6Packet0331 w150D6Samples0331 MeshSide.shared 20000000 w150D6Charge0331 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0331_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0331 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0331 b :=
  blockPrices_sound w150D6Charge0331_checked w150D6Charge0331_columns hb

theorem w150D6Charge0331_peak :
    packetPeaks w150D6Packet0331 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0331_checked w150D6Charge0331_columns (by decide)

def w150D6Charge0332 : Component → Lanes × Lanes
  | .rough => (⟨530238539811720000000, 0⟩, ⟨530238811097960000000, 0⟩)
  | .score .first => (⟨0, 4763994173943072265404⟩, ⟨0, 4763991736539321765228⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6362865733175520000000⟩, ⟨0, 6362862477740640000000⟩)
  | .residual .second => (⟨6362862477740640000000, 0⟩, ⟨6362865733175520000000, 0⟩)
  | .score .third => (⟨0, 2255556684732343804776⟩, ⟨0, 2255555530721209009032⟩)
  | .residual .third => (⟨2255555530721209009032, 0⟩, ⟨2255556684732343804776, 0⟩)
  | .score .fourth => (⟨1608393560257066820112, 0⟩, ⟨1608394383160361547216, 0⟩)
  | .residual .fourth => (⟨4754468917483573179888, 0⟩, ⟨4754471350015158452784, 0⟩)
  | .score .fifth => (⟨2451014394316180407000, 0⟩, ⟨2451015648330042651000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0332_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0332 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0332_first hr
  · exact w150D6Samples0332_second hr
  · exact w150D6Samples0332_third hr
  · exact w150D6Samples0332_fourth hr
  · exact w150D6Samples0332_fifth hr

theorem w150D6Charge0332_checked :
    blockCheck w150D6Packet0332 w150D6Samples0332 MeshSide.shared 20000000 w150D6Charge0332 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0332_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0332 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0332 b :=
  blockPrices_sound w150D6Charge0332_checked w150D6Charge0332_columns hb

theorem w150D6Charge0332_peak :
    packetPeaks w150D6Packet0332 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0332_checked w150D6Charge0332_columns (by decide)

def w150D6Charge0333 : Component → Lanes × Lanes
  | .rough => (⟨87577569139947760000000, 0⟩, ⟨87577654331066780000000, 0⟩)
  | .score .first => (⟨0, 788872965427221807898982⟩, ⟨0, 788872198051443103913944⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1050931851972801360000000⟩, ⟨0, 1050930829679373120000000⟩)
  | .residual .second => (⟨1050930829679373120000000, 0⟩, ⟨1050931851972801360000000, 0⟩)
  | .score .third => (⟨0, 424415176431030223751274⟩, ⟨0, 424414763581381698690408⟩)
  | .residual .third => (⟨424414763581381698690408, 0⟩, ⟨424415176431030223751274, 0⟩)
  | .score .fourth => (⟨374637924025762288563840, 0⟩, ⟨374638288454968174415520, 0⟩)
  | .residual .fourth => (⟨676292905653610831436160, 0⟩, ⟨676293563517833185584480, 0⟩)
  | .score .fifth => (⟨470534503973827514275792, 0⟩, ⟨470534961686473854061076, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0333_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0333 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0333_first hr
  · exact w150D6Samples0333_second hr
  · exact w150D6Samples0333_third hr
  · exact w150D6Samples0333_fourth hr
  · exact w150D6Samples0333_fifth hr

theorem w150D6Charge0333_checked :
    blockCheck w150D6Packet0333 w150D6Samples0333 MeshSide.shared 20000000 w150D6Charge0333 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0333_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0333 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0333 b :=
  blockPrices_sound w150D6Charge0333_checked w150D6Charge0333_columns hb

theorem w150D6Charge0333_peak :
    packetPeaks w150D6Packet0333 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0333_checked w150D6Charge0333_columns (by decide)

def w150D6Charge0334 : Component → Lanes × Lanes
  | .rough => (⟨130523092982118000000000, 0⟩, ⟨130523142530322740000000, 0⟩)
  | .score .first => (⟨0, 1175712906348646301097506⟩, ⟨0, 1175712460033436064034200⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1566277710363872880000000⟩, ⟨0, 1566277115785416000000000⟩)
  | .residual .second => (⟨1566277115785416000000000, 0⟩, ⟨1566277710363872880000000, 0⟩)
  | .score .third => (⟨0, 638057944472636683516840⟩, ⟨0, 638057702257922450988000⟩)
  | .residual .third => (⟨638057702257922450988000, 0⟩, ⟨638057944472636683516840, 0⟩)
  | .score .fourth => (⟨600407036960919289131600, 0⟩, ⟨600407264882968292000988, 0⟩)
  | .residual .fourth => (⟨965870078824496710868400, 0⟩, ⟨965870445480904587999012, 0⟩)
  | .score .fifth => (⟨716250589244617424025600, 0⟩, ⟨716250861142333224401408, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0334_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0334 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0334_first hr
  · exact w150D6Samples0334_second hr
  · exact w150D6Samples0334_third hr
  · exact w150D6Samples0334_fourth hr
  · exact w150D6Samples0334_fifth hr

theorem w150D6Charge0334_checked :
    blockCheck w150D6Packet0334 w150D6Samples0334 MeshSide.shared 20000000 w150D6Charge0334 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0334_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0334 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0334 b :=
  blockPrices_sound w150D6Charge0334_checked w150D6Charge0334_columns hb

theorem w150D6Charge0334_peak :
    packetPeaks w150D6Packet0334 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0334_checked w150D6Charge0334_columns (by decide)

def w150D6Charge0335 : Component → Lanes × Lanes
  | .rough => (⟨11915508778945600000000, 0⟩, ⟨11915522204261820000000, 0⟩)
  | .score .first => (⟨0, 107331412421210362802358⟩, ⟨0, 107331291490031066388640⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 142986266451141840000000⟩, ⟨0, 142986105347347200000000⟩)
  | .residual .second => (⟨142986105347347200000000, 0⟩, ⟨142986266451141840000000, 0⟩)
  | .score .third => (⟨0, 57240388490256466564092⟩, ⟨0, 57240323997043087927360⟩)
  | .residual .third => (⟨57240323997043087927360, 0⟩, ⟨57240388490256466564092, 0⟩)
  | .score .fourth => (⟨47132531353561859638080, 0⟩, ⟨47132584458229852390476, 0⟩)
  | .residual .fourth => (⟨95853573993785340361920, 0⟩, ⟨95853681992911987609524, 0⟩)
  | .score .fifth => (⟨62651854782376731099520, 0⟩, ⟨62651925372812928768744, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0335_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0335 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0335_first hr
  · exact w150D6Samples0335_second hr
  · exact w150D6Samples0335_third hr
  · exact w150D6Samples0335_fourth hr
  · exact w150D6Samples0335_fifth hr

theorem w150D6Charge0335_checked :
    blockCheck w150D6Packet0335 w150D6Samples0335 MeshSide.shared 20000000 w150D6Charge0335 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0335_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0335 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0335 b :=
  blockPrices_sound w150D6Charge0335_checked w150D6Charge0335_columns hb

theorem w150D6Charge0335_peak :
    packetPeaks w150D6Packet0335 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0335_checked w150D6Charge0335_columns (by decide)

def w150D6Charge0336 : Component → Lanes × Lanes
  | .rough => (⟨165864931507000000000, 0⟩, ⟨165864980289920000000, 0⟩)
  | .score .first => (⟨0, 1494061468776073485248⟩, ⟨0, 1494061029354316228300⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1990379763479040000000⟩, ⟨0, 1990379178084000000000⟩)
  | .residual .second => (⟨1990379178084000000000, 0⟩, ⟨1990379763479040000000, 0⟩)
  | .score .third => (⟨0, 789773219258108517568⟩, ⟨0, 789772986976142150300⟩)
  | .residual .third => (⟨789772986976142150300, 0⟩, ⟨789773219258108517568, 0⟩)
  | .score .fourth => (⟨602643623895670777200, 0⟩, ⟨602643801140585816832, 0⟩)
  | .residual .fourth => (⟨1387735554188329222800, 0⟩, ⟨1387735962338454183168, 0⟩)
  | .score .fifth => (⟨853083846956775009400, 0⟩, ⟨853084097859245358464, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0336_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0336 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0336_first hr
  · exact w150D6Samples0336_second hr
  · exact w150D6Samples0336_third hr
  · exact w150D6Samples0336_fourth hr
  · exact w150D6Samples0336_fifth hr

theorem w150D6Charge0336_checked :
    blockCheck w150D6Packet0336 w150D6Samples0336 MeshSide.shared 20000000 w150D6Charge0336 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0336_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0336 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0336 b :=
  blockPrices_sound w150D6Charge0336_checked w150D6Charge0336_columns hb

theorem w150D6Charge0336_peak :
    packetPeaks w150D6Packet0336 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0336_checked w150D6Charge0336_columns (by decide)

def w150D6ChargePage021 : Component → Lanes × Lanes
  | .rough => (⟨1132944177977294720000000, 0⟩, ⟨1132944481711513620000000, 0⟩)
  | .score .first => (⟨0, 10012166620550425513518054⟩, ⟨0, 10012163914705898404177792⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 13595333780538163440000000⟩, ⟨0, 13595330135727536640000000⟩)
  | .residual .second => (⟨13595330135727536640000000, 0⟩, ⟨13595333780538163440000000, 0⟩)
  | .score .third => (⟨0, 5093046667817599405898412⟩, ⟨0, 5093045270017314983967716⟩)
  | .residual .third => (⟨5093045270017314983967716, 0⟩, ⟨5093046667817599405898412, 0⟩)
  | .score .fourth => (⟨5065624384410987410624798, 0⟩, ⟨5065625706222685047846544, 0⟩)
  | .residual .fourth => (⟨8529705751316549229375202, 0⟩, ⟨8529708074315478392153456, 0⟩)
  | .score .fifth => (⟨5671914947995695724954676, 0⟩, ⟨5671916504014978106871668, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage021_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page021.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage021 b := by
  have h1 := w150D6Charge0321_price hb
  have h2 := w150D6Charge0322_price hb
  have h3 := w150D6Charge0323_price hb
  have h4 := w150D6Charge0324_price hb
  have h5 := w150D6Charge0325_price hb
  have h6 := w150D6Charge0326_price hb
  have h7 := w150D6Charge0327_price hb
  have h8 := w150D6Charge0328_price hb
  have h9 := w150D6Charge0329_price hb
  have h10 := w150D6Charge0330_price hb
  have h11 := w150D6Charge0331_price hb
  have h12 := w150D6Charge0332_price hb
  have h13 := w150D6Charge0333_price hb
  have h14 := w150D6Charge0334_price hb
  have h15 := w150D6Charge0335_price hb
  have h16 := w150D6Charge0336_price hb
  simp only [w150D6Page021, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage021_peak :
    packetPeaks (w150D6Page021.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page021, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0321_peak, w150D6Charge0322_peak, w150D6Charge0323_peak, w150D6Charge0324_peak, w150D6Charge0325_peak, w150D6Charge0326_peak, w150D6Charge0327_peak, w150D6Charge0328_peak, w150D6Charge0329_peak, w150D6Charge0330_peak, w150D6Charge0331_peak, w150D6Charge0332_peak, w150D6Charge0333_peak, w150D6Charge0334_peak, w150D6Charge0335_peak, w150D6Charge0336_peak]


end Goldbach.DS7.Finite
