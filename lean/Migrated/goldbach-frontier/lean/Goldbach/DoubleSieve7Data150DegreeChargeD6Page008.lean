import Goldbach.DoubleSieve7Data150DegreeD6Page008
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0024
import Goldbach.DoubleSieve7Data150SamplesD6Part0025
import Goldbach.DoubleSieve7Data150SamplesD6Part0026
import Goldbach.DoubleSieve7Data150SamplesD6Part0027

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0113 : Component → Lanes × Lanes
  | .rough => (⟨823672422033046300000000, 0⟩, ⟨823672554499281380000000, 0⟩)
  | .score .first => (⟨0, 5831676566299643195176194⟩, ⟨0, 5831675628822999184332730⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9884070653991376560000000⟩, ⟨0, 9884069064396555600000000⟩)
  | .residual .second => (⟨9884069064396555600000000, 0⟩, ⟨9884070653991376560000000, 0⟩)
  | .score .third => (⟨0, 2712067191272251940258460⟩, ⟨0, 2712066763826535869945246⟩)
  | .residual .third => (⟨2712066763826535869945246, 0⟩, ⟨2712067191272251940258460, 0⟩)
  | .score .fourth => (⟨6897697920553281133332744, 0⟩, ⟨6897699014983329497588946, 0⟩)
  | .residual .fourth => (⟨2986371143843274466667256, 0⟩, ⟨2986371639008047062411054, 0⟩)
  | .score .fifth => (⟨3257850764214581322730888, 0⟩, ⟨3257851279975991389803938, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0113_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0113 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0113_first hr
  · exact w150D6Samples0113_second hr
  · exact w150D6Samples0113_third hr
  · exact w150D6Samples0113_fourth hr
  · exact w150D6Samples0113_fifth hr

theorem w150D6Charge0113_checked :
    blockCheck w150D6Packet0113 w150D6Samples0113 MeshSide.shared 20000000 w150D6Charge0113 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0113_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0113 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0113 b :=
  blockPrices_sound w150D6Charge0113_checked w150D6Charge0113_columns hb

theorem w150D6Charge0113_peak :
    packetPeaks w150D6Packet0113 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0113_checked w150D6Charge0113_columns (by decide)

def w150D6Charge0114 : Component → Lanes × Lanes
  | .rough => (⟨342765826972154160000000, 0⟩, ⟨342765867907494400000000, 0⟩)
  | .score .first => (⟨0, 2415182907878963206257920⟩, ⟨0, 2415182619442034875517688⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4113190414889932800000000⟩, ⟨0, 4113189923665849920000000⟩)
  | .residual .second => (⟨4113189923665849920000000, 0⟩, ⟨4113190414889932800000000, 0⟩)
  | .score .third => (⟨0, 872736468018651615508480⟩, ⟨0, 872736363790758458302272⟩)
  | .residual .third => (⟨872736363790758458302272, 0⟩, ⟨872736468018651615508480, 0⟩)
  | .score .fourth => (⟨2433639256714342882847880, 0⟩, ⟨2433639547355483731219200, 0⟩)
  | .residual .fourth => (⟨1679550666951507037152120, 0⟩, ⟨1679550867534449068780800, 0⟩)
  | .score .fifth => (⟨1115723572680059000557512, 0⟩, ⟨1115723705927076256910080, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0114_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0114 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0114_first hr
  · exact w150D6Samples0114_second hr
  · exact w150D6Samples0114_third hr
  · exact w150D6Samples0114_fourth hr
  · exact w150D6Samples0114_fifth hr

theorem w150D6Charge0114_checked :
    blockCheck w150D6Packet0114 w150D6Samples0114 MeshSide.shared 20000000 w150D6Charge0114 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0114_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0114 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0114 b :=
  blockPrices_sound w150D6Charge0114_checked w150D6Charge0114_columns hb

theorem w150D6Charge0114_peak :
    packetPeaks w150D6Packet0114 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0114_checked w150D6Charge0114_columns (by decide)

def w150D6Charge0115 : Component → Lanes × Lanes
  | .rough => (⟨173963461506949760000000, 0⟩, ⟨173963569655456080000000, 0⟩)
  | .score .first => (⟨0, 1221760466892050693875384⟩, ⟨0, 1221759707356190186445248⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2087562835865472960000000⟩, ⟨0, 2087561538083397120000000⟩)
  | .residual .second => (⟨2087561538083397120000000, 0⟩, ⟨2087562835865472960000000, 0⟩)
  | .score .third => (⟨0, 354618978548491623483752⟩, ⟨0, 354618758091341205722944⟩)
  | .residual .third => (⟨354618758091341205722944, 0⟩, ⟨354618978548491623483752, 0⟩)
  | .score .fourth => (⟨1084373194393576408658688, 0⟩, ⟨1084373868519857015159904, 0⟩)
  | .residual .fourth => (⟨1003188343689820711341312, 0⟩, ⟨1003188967345615944840096, 0⟩)
  | .score .fifth => (⟨483417112471664490537728, 0⟩, ⟨483417412999362608624224, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0115_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0115 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0115_first hr
  · exact w150D6Samples0115_second hr
  · exact w150D6Samples0115_third hr
  · exact w150D6Samples0115_fourth hr
  · exact w150D6Samples0115_fifth hr

theorem w150D6Charge0115_checked :
    blockCheck w150D6Packet0115 w150D6Samples0115 MeshSide.shared 20000000 w150D6Charge0115 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0115_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0115 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0115 b :=
  blockPrices_sound w150D6Charge0115_checked w150D6Charge0115_columns hb

theorem w150D6Charge0115_peak :
    packetPeaks w150D6Packet0115 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0115_checked w150D6Charge0115_columns (by decide)

def w150D6Charge0116 : Component → Lanes × Lanes
  | .rough => (⟨418818338651327500000000, 0⟩, ⟨418818403934502880000000, 0⟩)
  | .score .first => (⟨0, 3125031907085225963796432⟩, ⟨0, 3125031419971946934527250⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5025820847214034560000000⟩, ⟨0, 5025820063815930000000000⟩)
  | .residual .second => (⟨5025820063815930000000000, 0⟩, ⟨5025820847214034560000000, 0⟩)
  | .score .third => (⟨0, 1527078534753263479888208⟩, ⟨0, 1527078296720419491205250⟩)
  | .residual .third => (⟨1527078296720419491205250, 0⟩, ⟨1527078534753263479888208, 0⟩)
  | .score .fourth => (⟨2987573189016721857522500, 0⟩, ⟨2987573654703742839516320, 0⟩)
  | .residual .fourth => (⟨2038246874799208142477500, 0⟩, ⟨2038247192510291720483680, 0⟩)
  | .score .fifth => (⟨1800076193703341779070000, 0⟩, ⟨1800076474289646164205440, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0116_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0116 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0116_first hr
  · exact w150D6Samples0116_second hr
  · exact w150D6Samples0116_third hr
  · exact w150D6Samples0116_fourth hr
  · exact w150D6Samples0116_fifth hr

theorem w150D6Charge0116_checked :
    blockCheck w150D6Packet0116 w150D6Samples0116 MeshSide.shared 20000000 w150D6Charge0116 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0116_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0116 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0116 b :=
  blockPrices_sound w150D6Charge0116_checked w150D6Charge0116_columns hb

theorem w150D6Charge0116_peak :
    packetPeaks w150D6Packet0116 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0116_checked w150D6Charge0116_columns (by decide)

def w150D6Charge0117 : Component → Lanes × Lanes
  | .rough => (⟨1131125526102316300000000, 0⟩, ⟨1131125792302101140000000, 0⟩)
  | .score .first => (⟨0, 8439944755684409718350046⟩, ⟨0, 8439942769423028964135570⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 13573509507625213680000000⟩, ⟨0, 13573506313227795600000000⟩)
  | .residual .second => (⟨13573506313227795600000000, 0⟩, ⟨13573509507625213680000000, 0⟩)
  | .score .third => (⟨0, 3845833688793843077136042⟩, ⟨0, 3845832783713163762276390⟩)
  | .residual .third => (⟨3845832783713163762276390, 0⟩, ⟨3845833688793843077136042, 0⟩)
  | .score .fourth => (⟨8219518528350628823048490, 0⟩, ⟨8219520462737231585836422, 0⟩)
  | .residual .fourth => (⟨5353987784877166776951510, 0⟩, ⟨5353989044887982094163578, 0⟩)
  | .score .fifth => (⟨4492449626601209083470160, 0⟩, ⟨4492450683857098380416048, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0117_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0117 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0117_first hr
  · exact w150D6Samples0117_second hr
  · exact w150D6Samples0117_third hr
  · exact w150D6Samples0117_fourth hr
  · exact w150D6Samples0117_fifth hr

theorem w150D6Charge0117_checked :
    blockCheck w150D6Packet0117 w150D6Samples0117 MeshSide.shared 20000000 w150D6Charge0117 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0117_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0117 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0117 b :=
  blockPrices_sound w150D6Charge0117_checked w150D6Charge0117_columns hb

theorem w150D6Charge0117_peak :
    packetPeaks w150D6Packet0117 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0117_checked w150D6Charge0117_columns (by decide)

def w150D6Charge0118 : Component → Lanes × Lanes
  | .rough => (⟨189546444403000160000000, 0⟩, ⟨189546457357034160000000, 0⟩)
  | .score .first => (⟨0, 1409935049062560081329304⟩, ⟨0, 1409934952704406950854704⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2274557488284409920000000⟩, ⟨0, 2274557332836001920000000⟩)
  | .residual .second => (⟨2274557332836001920000000, 0⟩, ⟨2274557488284409920000000, 0⟩)
  | .score .third => (⟨0, 594885263472667457625888⟩, ⟨0, 594885222816861822554688⟩)
  | .residual .third => (⟨594885222816861822554688, 0⟩, ⟨594885263472667457625888, 0⟩)
  | .score .fourth => (⟨1187825452703771139567568, 0⟩, ⟨1187825533882457180625768, 0⟩)
  | .residual .fourth => (⟨1086731880132230780432432, 0⟩, ⟨1086731954401952739374232, 0⟩)
  | .score .fifth => (⟨724402933780698361783216, 0⟩, ⟨724402983288038177366616, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0118_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0118 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0118_first hr
  · exact w150D6Samples0118_second hr
  · exact w150D6Samples0118_third hr
  · exact w150D6Samples0118_fourth hr
  · exact w150D6Samples0118_fifth hr

theorem w150D6Charge0118_checked :
    blockCheck w150D6Packet0118 w150D6Samples0118 MeshSide.shared 20000000 w150D6Charge0118 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0118_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0118 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0118 b :=
  blockPrices_sound w150D6Charge0118_checked w150D6Charge0118_columns hb

theorem w150D6Charge0118_peak :
    packetPeaks w150D6Packet0118 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0118_checked w150D6Charge0118_columns (by decide)

def w150D6Charge0119 : Component → Lanes × Lanes
  | .rough => (⟨830347966620458940000000, 0⟩, ⟨830348138317694360000000, 0⟩)
  | .score .first => (⟨0, 6176517142352791181176684⟩, ⟨0, 6176515865188588687999086⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9964177659812332320000000⟩, ⟨0, 9964175599445507280000000⟩)
  | .residual .second => (⟨9964175599445507280000000, 0⟩, ⟨9964177659812332320000000, 0⟩)
  | .score .third => (⟨0, 2401626714982065527454680⟩, ⟨0, 2401626218379919458128220⟩)
  | .residual .third => (⟨2401626218379919458128220, 0⟩, ⟨2401626714982065527454680, 0⟩)
  | .score .fourth => (⟨5314231636319550290570064, 0⟩, ⟨5314232735182818483088416, 0⟩)
  | .residual .fourth => (⟨4649943963125956989429936, 0⟩, ⟨4649944924629513836911584, 0⟩)
  | .score .fifth => (⟨2902435897288040085665982, 0⟩, ⟨2902436497446334657498508, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0119_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0119 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0119_first hr
  · exact w150D6Samples0119_second hr
  · exact w150D6Samples0119_third hr
  · exact w150D6Samples0119_fourth hr
  · exact w150D6Samples0119_fifth hr

theorem w150D6Charge0119_checked :
    blockCheck w150D6Packet0119 w150D6Samples0119 MeshSide.shared 20000000 w150D6Charge0119 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0119_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0119 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0119 b :=
  blockPrices_sound w150D6Charge0119_checked w150D6Charge0119_columns hb

theorem w150D6Charge0119_peak :
    packetPeaks w150D6Packet0119 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0119_checked w150D6Charge0119_columns (by decide)

def w150D6Charge0120 : Component → Lanes × Lanes
  | .rough => (⟨40561009507091660000000, 0⟩, ⟨40561027523314260000000, 0⟩)
  | .score .first => (⟨0, 300775833830006578129974⟩, ⟨0, 300775700232691473938234⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 486732330279771120000000⟩, ⟨0, 486732114085099920000000⟩)
  | .residual .second => (⟨486732114085099920000000, 0⟩, ⟨486732330279771120000000, 0⟩)
  | .score .third => (⟨0, 106706916902133310694370⟩, ⟨0, 106706869505514308290670⟩)
  | .residual .third => (⟨106706869505514308290670, 0⟩, ⟨106706916902133310694370, 0⟩)
  | .score .fourth => (⟨219029678479948203713296, 0⟩, ⟨219029775767651134559856, 0⟩)
  | .residual .fourth => (⟨267702435605151716286704, 0⟩, ⟨267702554512119985440144, 0⟩)
  | .score .fifth => (⟨135698974590671418714652, 0⟩, ⟨135699034864884573834372, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0120_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0120 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0120_first hr
  · exact w150D6Samples0120_second hr
  · exact w150D6Samples0120_third hr
  · exact w150D6Samples0120_fourth hr
  · exact w150D6Samples0120_fifth hr

theorem w150D6Charge0120_checked :
    blockCheck w150D6Packet0120 w150D6Samples0120 MeshSide.shared 20000000 w150D6Charge0120 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0120_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0120 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0120 b :=
  blockPrices_sound w150D6Charge0120_checked w150D6Charge0120_columns hb

theorem w150D6Charge0120_peak :
    packetPeaks w150D6Packet0120 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0120_checked w150D6Charge0120_columns (by decide)

def w150D6Charge0121 : Component → Lanes × Lanes
  | .rough => (⟨442156231296823060000000, 0⟩, ⟨442156476232730840000000, 0⟩)
  | .score .first => (⟨0, 3278762668075782320354516⟩, ⟨0, 3278760851780525621211094⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5305877714792770080000000⟩, ⟨0, 5305874775561876720000000⟩)
  | .residual .second => (⟨5305874775561876720000000, 0⟩, ⟨5305877714792770080000000, 0⟩)
  | .score .third => (⟨0, 1054375485863627978592388⟩, ⟨0, 1054374901784392113113342⟩)
  | .residual .third => (⟨1054374901784392113113342, 0⟩, ⟨1054375485863627978592388, 0⟩)
  | .score .fourth => (⟨2446600274512108484315034, 0⟩, ⟨2446601629825495010201676, 0⟩)
  | .residual .fourth => (⟨2859274501049768235684966, 0⟩, ⟨2859276084967275069798324, 0⟩)
  | .score .fifth => (⟨1334970208612105715703844, 0⟩, ⟨1334970948129309728953016, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0121_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0121 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0121_first hr
  · exact w150D6Samples0121_second hr
  · exact w150D6Samples0121_third hr
  · exact w150D6Samples0121_fourth hr
  · exact w150D6Samples0121_fifth hr

theorem w150D6Charge0121_checked :
    blockCheck w150D6Packet0121 w150D6Samples0121 MeshSide.shared 20000000 w150D6Charge0121 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0121_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0121 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0121 b :=
  blockPrices_sound w150D6Charge0121_checked w150D6Charge0121_columns hb

theorem w150D6Charge0121_peak :
    packetPeaks w150D6Packet0121 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0121_checked w150D6Charge0121_columns (by decide)

def w150D6Charge0122 : Component → Lanes × Lanes
  | .rough => (⟨34167282152441780000000, 0⟩, ⟨34167286531572780000000, 0⟩)
  | .score .first => (⟨0, 267556316105633570518110⟩, ⟨0, 267556281813646203558610⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 410007438378873360000000⟩, ⟨0, 410007385829301360000000⟩)
  | .residual .second => (⟨410007385829301360000000, 0⟩, ⟨410007438378873360000000, 0⟩)
  | .score .third => (⟨0, 127470437909456519360832⟩, ⟨0, 127470421571906690314432⟩)
  | .residual .third => (⟨127470421571906690314432, 0⟩, ⟨127470437909456519360832, 0⟩)
  | .score .fourth => (⟨185642430059594083747598, 0⟩, ⟨185642453852897770069698, 0⟩)
  | .residual .fourth => (⟨224364955769707276252402, 0⟩, ⟨224364984525975589930302, 0⟩)
  | .score .fifth => (⟨149942417296706626473510, 0⟩, ⟨149942436514433247788010, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0122_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0122 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0122_first hr
  · exact w150D6Samples0122_second hr
  · exact w150D6Samples0122_third hr
  · exact w150D6Samples0122_fourth hr
  · exact w150D6Samples0122_fifth hr

theorem w150D6Charge0122_checked :
    blockCheck w150D6Packet0122 w150D6Samples0122 MeshSide.shared 20000000 w150D6Charge0122 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0122_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0122 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0122 b :=
  blockPrices_sound w150D6Charge0122_checked w150D6Charge0122_columns hb

theorem w150D6Charge0122_peak :
    packetPeaks w150D6Packet0122 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0122_checked w150D6Charge0122_columns (by decide)

def w150D6Charge0123 : Component → Lanes × Lanes
  | .rough => (⟨532867119995654520000000, 0⟩, ⟨532867295596305880000000, 0⟩)
  | .score .first => (⟨0, 4172763630239514379304060⟩, ⟨0, 4172762255150411526025740⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6394407547155670560000000⟩, ⟨0, 6394405439947854240000000⟩)
  | .residual .second => (⟨6394405439947854240000000, 0⟩, ⟨6394407547155670560000000, 0⟩)
  | .score .third => (⟨0, 1856840355301176753349128⟩, ⟨0, 1856839743399529650875112⟩)
  | .residual .third => (⟨1856839743399529650875112, 0⟩, ⟨1856840355301176753349128, 0⟩)
  | .score .fourth => (⟨2966296689747298136419248, 0⟩, ⟨2966297667258597484153712, 0⟩)
  | .residual .fourth => (⟨3428108750200556103580752, 0⟩, ⟨3428109879897073075846288, 0⟩)
  | .score .fifth => (⟨2164588675965811987994244, 0⟩, ⟨2164589389282823233079636, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0123_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0123 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0123_first hr
  · exact w150D6Samples0123_second hr
  · exact w150D6Samples0123_third hr
  · exact w150D6Samples0123_fourth hr
  · exact w150D6Samples0123_fifth hr

theorem w150D6Charge0123_checked :
    blockCheck w150D6Packet0123 w150D6Samples0123 MeshSide.shared 20000000 w150D6Charge0123 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0123_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0123 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0123 b :=
  blockPrices_sound w150D6Charge0123_checked w150D6Charge0123_columns hb

theorem w150D6Charge0123_peak :
    packetPeaks w150D6Packet0123 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0123_checked w150D6Charge0123_columns (by decide)

def w150D6Charge0124 : Component → Lanes × Lanes
  | .rough => (⟨1142134061746850200000000, 0⟩, ⟨1142134386349249220000000, 0⟩)
  | .score .first => (⟨0, 8943796828196848886120890⟩, ⟨0, 8943794286308660001479900⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 13705612636190990640000000⟩, ⟨0, 13705608740962202400000000⟩)
  | .residual .second => (⟨13705608740962202400000000, 0⟩, ⟨13705612636190990640000000, 0⟩)
  | .score .third => (⟨0, 3698764291330416803895896⟩, ⟨0, 3698763240116324377273360⟩)
  | .residual .third => (⟨3698763240116324377273360, 0⟩, ⟨3698764291330416803895896, 0⟩)
  | .score .fourth => (⟨6510170662121198097046140, 0⟩, ⟨6510172512356722744720554, 0⟩)
  | .residual .fourth => (⟨7195438078841004302953860, 0⟩, ⟨7195440123834267895279446, 0⟩)
  | .score .fifth => (⟨4266818577682329207980980, 0⟩, ⟨4266819790341677078627678, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0124_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0124 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0124_first hr
  · exact w150D6Samples0124_second hr
  · exact w150D6Samples0124_third hr
  · exact w150D6Samples0124_fourth hr
  · exact w150D6Samples0124_fifth hr

theorem w150D6Charge0124_checked :
    blockCheck w150D6Packet0124 w150D6Samples0124 MeshSide.shared 20000000 w150D6Charge0124 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0124_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0124 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0124 b :=
  blockPrices_sound w150D6Charge0124_checked w150D6Charge0124_columns hb

theorem w150D6Charge0124_peak :
    packetPeaks w150D6Packet0124 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0124_checked w150D6Charge0124_columns (by decide)

def w150D6Charge0125 : Component → Lanes × Lanes
  | .rough => (⟨56531137264859560000000, 0⟩, ⟨56531210713500460000000, 0⟩)
  | .score .first => (⟨0, 441378592559770757790850⟩, ⟨0, 441378019095000824463100⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 678374528562005520000000⟩, ⟨0, 678373647178314720000000⟩)
  | .residual .second => (⟨678373647178314720000000, 0⟩, ⟨678374528562005520000000, 0⟩)
  | .score .third => (⟨0, 168289361006282711437018⟩, ⟨0, 168289142354945019689548⟩)
  | .residual .third => (⟨168289142354945019689548, 0⟩, ⟨168289361006282711437018, 0⟩)
  | .score .fourth => (⟨265696667372322341699492, 0⟩, ⟨265697012581353228952622, 0⟩)
  | .residual .fourth => (⟨412676979805992378300508, 0⟩, ⟨412677515980652291047378, 0⟩)
  | .score .fifth => (⟨202717085463911243035808, 0⟩, ⟨202717348846095556330928, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0125_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0125 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0125_first hr
  · exact w150D6Samples0125_second hr
  · exact w150D6Samples0125_third hr
  · exact w150D6Samples0125_fourth hr
  · exact w150D6Samples0125_fifth hr

theorem w150D6Charge0125_checked :
    blockCheck w150D6Packet0125 w150D6Samples0125 MeshSide.shared 20000000 w150D6Charge0125 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0125_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0125 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0125 b :=
  blockPrices_sound w150D6Charge0125_checked w150D6Charge0125_columns hb

theorem w150D6Charge0125_peak :
    packetPeaks w150D6Packet0125 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0125_checked w150D6Charge0125_columns (by decide)

def w150D6Charge0126 : Component → Lanes × Lanes
  | .rough => (⟨638853109658493260000000, 0⟩, ⟨638853403141079140000000, 0⟩)
  | .score .first => (⟨0, 4987974118571095748680150⟩, ⟨0, 4987971827147843679868850⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7666240837692949680000000⟩, ⟨0, 7666237315901919120000000⟩)
  | .residual .second => (⟨7666237315901919120000000, 0⟩, ⟨7666240837692949680000000, 0⟩)
  | .score .third => (⟨0, 1744564582535878817993930⟩, ⟨0, 1744563781101117102829870⟩)
  | .residual .third => (⟨1744563781101117102829870, 0⟩, ⟨1744564582535878817993930, 0⟩)
  | .score .fourth => (⟨3087793650183672154795140, 0⟩, ⟨3087795068684500309448460, 0⟩)
  | .residual .fourth => (⟨4578443665718246965204860, 0⟩, ⟨4578445769008449370551540, 0⟩)
  | .score .fifth => (⟨2082413262480140532215120, 0⟩, ⟨2082414219119499257693680, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0126_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0126 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0126_first hr
  · exact w150D6Samples0126_second hr
  · exact w150D6Samples0126_third hr
  · exact w150D6Samples0126_fourth hr
  · exact w150D6Samples0126_fifth hr

theorem w150D6Charge0126_checked :
    blockCheck w150D6Packet0126 w150D6Samples0126 MeshSide.shared 20000000 w150D6Charge0126 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0126_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0126 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0126 b :=
  blockPrices_sound w150D6Charge0126_checked w150D6Charge0126_columns hb

theorem w150D6Charge0126_peak :
    packetPeaks w150D6Packet0126 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0126_checked w150D6Charge0126_columns (by decide)

def w150D6Charge0127 : Component → Lanes × Lanes
  | .rough => (⟨40755598183385680000000, 0⟩, ⟨40755651503686360000000, 0⟩)
  | .score .first => (⟨0, 334196550184050820800436⟩, ⟨0, 334196112957313311266968⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 489067818044236320000000⟩, ⟨0, 489067178200628160000000⟩)
  | .residual .second => (⟨489067178200628160000000, 0⟩, ⟨489067818044236320000000, 0⟩)
  | .score .third => (⟨0, 135434375985738226930156⟩, ⟨0, 135434198798001470604328⟩)
  | .residual .third => (⟨135434198798001470604328, 0⟩, ⟨135434375985738226930156, 0⟩)
  | .score .fourth => (⟨163022629116012183636944, 0⟩, ⟨163022842397524161380888, 0⟩)
  | .residual .fourth => (⟨326044549084615976363056, 0⟩, ⟨326044975646712158619112, 0⟩)
  | .score .fifth => (⟨155944017498889751837552, 0⟩, ⟨155944221519497298156104, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0127_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0127 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0127_first hr
  · exact w150D6Samples0127_second hr
  · exact w150D6Samples0127_third hr
  · exact w150D6Samples0127_fourth hr
  · exact w150D6Samples0127_fifth hr

theorem w150D6Charge0127_checked :
    blockCheck w150D6Packet0127 w150D6Samples0127 MeshSide.shared 20000000 w150D6Charge0127 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0127_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0127 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0127 b :=
  blockPrices_sound w150D6Charge0127_checked w150D6Charge0127_columns hb

theorem w150D6Charge0127_peak :
    packetPeaks w150D6Packet0127 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0127_checked w150D6Charge0127_columns (by decide)

def w150D6Charge0128 : Component → Lanes × Lanes
  | .rough => (⟨497474752437463340000000, 0⟩, ⟨497475154132996280000000, 0⟩)
  | .score .first => (⟨0, 4079298801013855574281028⟩, ⟨0, 4079295507108436819063034⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5969701849595955360000000⟩, ⟨0, 5969697029249560080000000⟩)
  | .residual .second => (⟨5969697029249560080000000, 0⟩, ⟨5969701849595955360000000, 0⟩)
  | .score .third => (⟨0, 1530695380298678217726724⟩, ⟨0, 1530694144310324931058522⟩)
  | .residual .third => (⟨1530694144310324931058522, 0⟩, ⟨1530695380298678217726724, 0⟩)
  | .score .fourth => (⟨2056231845512587528038594, 0⟩, ⟨2056233505856440124278548, 0⟩)
  | .residual .fourth => (⟨3913465183736972551961406, 0⟩, ⟨3913468343739515235721452, 0⟩)
  | .score .fifth => (⟨1741159942116963402624644, 0⟩, ⟨1741161348049962927812648, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0128_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0128 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0128_first hr
  · exact w150D6Samples0128_second hr
  · exact w150D6Samples0128_third hr
  · exact w150D6Samples0128_fourth hr
  · exact w150D6Samples0128_fifth hr

theorem w150D6Charge0128_checked :
    blockCheck w150D6Packet0128 w150D6Samples0128 MeshSide.shared 20000000 w150D6Charge0128 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0128_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0128 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0128 b :=
  blockPrices_sound w150D6Charge0128_checked w150D6Charge0128_columns hb

theorem w150D6Charge0128_peak :
    packetPeaks w150D6Packet0128 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0128_checked w150D6Charge0128_columns (by decide)

def w150D6ChargePage008 : Component → Lanes × Lanes
  | .rough => (⟨7335740288532316180000000, 0⟩, ⟨7335742675697999620000000, 0⟩)
  | .score .first => (⟨0, 55426552134032202675941978⟩, ⟨0, 55426533804503725244687806⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 88028912108375995440000000⟩, ⟨0, 88028883462387794160000000⟩)
  | .residual .second => (⟨88028883462387794160000000, 0⟩, ⟨88028912108375995440000000, 0⟩)
  | .score .third => (⟨0, 22731988026974624061335952⟩, ⟨0, 22731980850281055732184194⟩)
  | .residual .third => (⟨22731980850281055732184194, 0⟩, ⟨22731988026974624061335952, 0⟩)
  | .score .fourth => (⟨46025343705156613748959420, 0⟩, ⟨46025357285946102300800990, 0⟩)
  | .residual .fourth => (⟨42003539757231180411040580, 0⟩, ⟨42003554822429893139199010, 0⟩)
  | .score .fifth => (⟨27010609262447124010395840, 0⟩, ⟨27010617774451730537100926, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage008_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page008.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage008 b := by
  have h1 := w150D6Charge0113_price hb
  have h2 := w150D6Charge0114_price hb
  have h3 := w150D6Charge0115_price hb
  have h4 := w150D6Charge0116_price hb
  have h5 := w150D6Charge0117_price hb
  have h6 := w150D6Charge0118_price hb
  have h7 := w150D6Charge0119_price hb
  have h8 := w150D6Charge0120_price hb
  have h9 := w150D6Charge0121_price hb
  have h10 := w150D6Charge0122_price hb
  have h11 := w150D6Charge0123_price hb
  have h12 := w150D6Charge0124_price hb
  have h13 := w150D6Charge0125_price hb
  have h14 := w150D6Charge0126_price hb
  have h15 := w150D6Charge0127_price hb
  have h16 := w150D6Charge0128_price hb
  simp only [w150D6Page008, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage008_peak :
    packetPeaks (w150D6Page008.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page008, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0113_peak, w150D6Charge0114_peak, w150D6Charge0115_peak, w150D6Charge0116_peak, w150D6Charge0117_peak, w150D6Charge0118_peak, w150D6Charge0119_peak, w150D6Charge0120_peak, w150D6Charge0121_peak, w150D6Charge0122_peak, w150D6Charge0123_peak, w150D6Charge0124_peak, w150D6Charge0125_peak, w150D6Charge0126_peak, w150D6Charge0127_peak, w150D6Charge0128_peak]


end Goldbach.DS7.Finite
