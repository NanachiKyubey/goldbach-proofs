import Goldbach.DoubleSieve7Data150DegreeD5Page001
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0001
import Goldbach.DoubleSieve7Data150SamplesD5Part0002
import Goldbach.DoubleSieve7Data150SamplesD5Part0003
import Goldbach.DoubleSieve7Data150SamplesD5Part0004
import Goldbach.DoubleSieve7Data150SamplesD5Part0005

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0001 : Component → Lanes × Lanes
  | .rough => (⟨6047872165532165560000000, 0⟩, ⟨6047874763478008220000000, 0⟩)
  | .score .first => (⟨81177542433295300534104, 1501424516574267455768590⟩, ⟨81177613648226135487884, 1501423919152276878096250⟩)
  | .residual .first => (⟨81177542433295300534104, 0⟩, ⟨81177613648226135487884, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨147724453981101555675398, 107604601729424974893702⟩, ⟨147724559330052900700430, 107604583509871971394058⟩)
  | .residual .third => (⟨108466076152915332321158, 0⟩, ⟨108466094529703244550142, 0⟩)
  | .score .fourth => (⟨161934405248173484452776, 0⟩, ⟨161934548479242858851250, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2861832227592957841773564, 0⟩, ⟨2861833496785160735140614, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0001_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0001 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0001_first hr
  · exact w150D5Samples0001_second hr
  · exact w150D5Samples0001_third hr
  · exact w150D5Samples0001_fourth hr
  · exact w150D5Samples0001_fifth hr

theorem w150D5Charge0001_checked :
    blockCheck w150D5Packet0001 w150D5Samples0001 MeshSide.shared 20000000 w150D5Charge0001 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0001 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0001 b :=
  blockPrices_sound w150D5Charge0001_checked w150D5Charge0001_columns hb

theorem w150D5Charge0001_peak :
    packetPeaks w150D5Packet0001 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0001_checked w150D5Charge0001_columns (by decide)

def w150D5Charge0002 : Component → Lanes × Lanes
  | .rough => (⟨11509809785286327680000000, 0⟩, ⟨11509815421656096920000000, 0⟩)
  | .score .first => (⟨411412433105082047684180, 3542087106032919331302800⟩, ⟨411412568606224080710744, 3542085223202740589122756⟩)
  | .residual .first => (⟨411412433105082047684180, 0⟩, ⟨411412568606224080710744, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨520596047742248958403070, 1413161808779373860995750⟩, ⟨520596238401706454595302, 1413161026702147003137578⟩)
  | .residual .third => (⟨1413161026702147003137578, 0⟩, ⟨1413161808779373860995750, 0⟩)
  | .score .fourth => (⟨1902371017490610611107808, 0⟩, ⟨1902371770908278007215556, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨8011702865673837769682116, 0⟩, ⟨8011706506401939038810340, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0002_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0002 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0002_first hr
  · exact w150D5Samples0002_second hr
  · exact w150D5Samples0002_third hr
  · exact w150D5Samples0002_fourth hr
  · exact w150D5Samples0002_fifth hr

theorem w150D5Charge0002_checked :
    blockCheck w150D5Packet0002 w150D5Samples0002 MeshSide.shared 20000000 w150D5Charge0002 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0002_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0002 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0002 b :=
  blockPrices_sound w150D5Charge0002_checked w150D5Charge0002_columns hb

theorem w150D5Charge0002_peak :
    packetPeaks w150D5Packet0002 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0002_checked w150D5Charge0002_columns (by decide)

def w150D5Charge0003 : Component → Lanes × Lanes
  | .rough => (⟨20909199207619535740000000, 0⟩, ⟨20909205571867082540000000, 0⟩)
  | .score .first => (⟨11893557346514186350899144, 397738246329370257590412⟩, ⟨11893559818929016093564880, 397738101477562427770596⟩)
  | .residual .first => (⟨11893557346514186350899144, 0⟩, ⟨11893559818929016093564880, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨12016346799480421808869194, 0⟩, ⟨12016349437994111862676534, 0⟩)
  | .residual .third => (⟨387971613561303199594120, 0⟩, ⟨387971688742155305128220, 0⟩)
  | .score .fourth => (⟨20111151753163411857243524, 0⟩, ⟨20111156428434686433067460, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨22198845851623019293202044, 0⟩, ⟨22198853150984870343119296, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0003_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0003 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0003_first hr
  · exact w150D5Samples0003_second hr
  · exact w150D5Samples0003_third hr
  · exact w150D5Samples0003_fourth hr
  · exact w150D5Samples0003_fifth hr

theorem w150D5Charge0003_checked :
    blockCheck w150D5Packet0003 w150D5Samples0003 MeshSide.shared 20000000 w150D5Charge0003 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0003_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0003 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0003 b :=
  blockPrices_sound w150D5Charge0003_checked w150D5Charge0003_columns hb

theorem w150D5Charge0003_peak :
    packetPeaks w150D5Packet0003 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0003_checked w150D5Charge0003_columns (by decide)

def w150D5Charge0004 : Component → Lanes × Lanes
  | .rough => (⟨59656628124930024100000000, 0⟩, ⟨59656682904351903000000000, 0⟩)
  | .score .first => (⟨52045775908515606068309324, 0⟩, ⟨52045827311741901890969048, 0⟩)
  | .residual .first => (⟨52045775908515606068309324, 0⟩, ⟨52045827311741901890969048, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨48999821395570401016233372, 0⟩, ⟨48999869013539707963629244, 0⟩)
  | .residual .third => (⟨3045958204764566579781644, 0⟩, ⟨3045961990021981258904348, 0⟩)
  | .score .fourth => (⟨68918750826624844038214578, 0⟩, ⟨68918817243742712077494076, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨78577564216111296583915970, 0⟩, ⟨78577640874703563209345840, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0004_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0004 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0004_first hr
  · exact w150D5Samples0004_second hr
  · exact w150D5Samples0004_third hr
  · exact w150D5Samples0004_fourth hr
  · exact w150D5Samples0004_fifth hr

theorem w150D5Charge0004_checked :
    blockCheck w150D5Packet0004 w150D5Samples0004 MeshSide.shared 20000000 w150D5Charge0004 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0004_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0004 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0004 b :=
  blockPrices_sound w150D5Charge0004_checked w150D5Charge0004_columns hb

theorem w150D5Charge0004_peak :
    packetPeaks w150D5Packet0004 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0004_checked w150D5Charge0004_columns (by decide)

def w150D5Charge0005 : Component → Lanes × Lanes
  | .rough => (⟨26708699973538963080000000, 0⟩, ⟨26708705613127663560000000, 0⟩)
  | .score .first => (⟨9398545433772970905866456, 0⟩, ⟨9398547281604390574205592, 0⟩)
  | .residual .first => (⟨9398545433772970905866456, 0⟩, ⟨9398547281604390574205592, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨10615706039980845890356738, 0⟩, ⟨10615708186875692045458506, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨11607523522834100993001922, 0⟩, ⟨11607525882657756870344442, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨32425058071050146680468166, 0⟩, ⟨32425064691597215569925838, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0005_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0005 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0005_first hr
  · exact w150D5Samples0005_second hr
  · exact w150D5Samples0005_third hr
  · exact w150D5Samples0005_fourth hr
  · exact w150D5Samples0005_fifth hr

theorem w150D5Charge0005_checked :
    blockCheck w150D5Packet0005 w150D5Samples0005 MeshSide.shared 20000000 w150D5Charge0005 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0005_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0005 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0005 b :=
  blockPrices_sound w150D5Charge0005_checked w150D5Charge0005_columns hb

theorem w150D5Charge0005_peak :
    packetPeaks w150D5Packet0005 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0005_checked w150D5Charge0005_columns (by decide)

def w150D5Charge0006 : Component → Lanes × Lanes
  | .rough => (⟨20065551667919215540000000, 0⟩, ⟨20065561787581813780000000, 0⟩)
  | .score .first => (⟨9940869956819337411972096, 257315043772908917525092⟩, ⟨9940874965572533331305424, 257314932190079582164852⟩)
  | .residual .first => (⟨9940869956819337411972096, 0⟩, ⟨9940874965572533331305424, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨9633351700466383866676878, 16186912676443997376764⟩, ⟨9633356560601712196829840, 16186911695232509773976⟩)
  | .residual .third => (⟨525974477371879330985624, 0⟩, ⟨525974735211907995975876, 0⟩)
  | .score .fourth => (⟨9940932915851274363586560, 494367577066834162270474⟩, ⟨9940937924636192481660640, 494367339141139849984260⟩)
  | .residual .fourth => (⟨494367339141139849984260, 0⟩, ⟨494367577066834162270474, 0⟩)
  | .score .fifth => (⟨30770849389294662194622732, 0⟩, ⟨30770864934895599352674050, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0006_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0006 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0006_first hr
  · exact w150D5Samples0006_second hr
  · exact w150D5Samples0006_third hr
  · exact w150D5Samples0006_fourth hr
  · exact w150D5Samples0006_fifth hr

theorem w150D5Charge0006_checked :
    blockCheck w150D5Packet0006 w150D5Samples0006 MeshSide.shared 20000000 w150D5Charge0006 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0006_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0006 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0006 b :=
  blockPrices_sound w150D5Charge0006_checked w150D5Charge0006_columns hb

theorem w150D5Charge0006_peak :
    packetPeaks w150D5Packet0006 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0006_checked w150D5Charge0006_columns (by decide)

def w150D5Charge0007 : Component → Lanes × Lanes
  | .rough => (⟨24126308984638942200000000, 0⟩, ⟨24126316029109924920000000, 0⟩)
  | .score .first => (⟨3070122910217111416878416, 3140913451289260144942680⟩, ⟨3070124019955333653067736, 3140912967957789264701804⟩)
  | .residual .first => (⟨3070122910217111416878416, 0⟩, ⟨3070124019955333653067736, 0⟩)
  | .score .second => (⟨0, 24498966289249506240000000⟩, ⟨0, 24498962519288443872000000⟩)
  | .residual .second => (⟨24498962519288443872000000, 0⟩, ⟨24498966289249506240000000, 0⟩)
  | .score .third => (⟨3574954973195198764487188, 4083175339271919768878640⟩, ⟨3574956311510595233750968, 4083174710942876896925592⟩)
  | .residual .third => (⟨4083174710942876896925592, 0⟩, ⟨4083175339271919768878640, 0⟩)
  | .score .fourth => (⟨20497312076486629353034420, 0⟩, ⟨20497315347985543364572348, 0⟩)
  | .residual .fourth => (⟨4763668101779682417432544, 0⟩, ⟨4763668834824734574828480, 0⟩)
  | .score .fifth => (⟨35435037447021550675487076, 0⟩, ⟨35435048034883079328407876, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0007_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0007 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0007_first hr
  · exact w150D5Samples0007_second hr
  · exact w150D5Samples0007_third hr
  · exact w150D5Samples0007_fourth hr
  · exact w150D5Samples0007_fifth hr

theorem w150D5Charge0007_checked :
    blockCheck w150D5Packet0007 w150D5Samples0007 MeshSide.shared 20000000 w150D5Charge0007 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0007_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0007 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0007 b :=
  blockPrices_sound w150D5Charge0007_checked w150D5Charge0007_columns hb

theorem w150D5Charge0007_peak :
    packetPeaks w150D5Packet0007 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0007_checked w150D5Charge0007_columns (by decide)

def w150D5Charge0008 : Component → Lanes × Lanes
  | .rough => (⟨15985204450733134780000000, 0⟩, ⟨15985215619662962200000000, 0⟩)
  | .score .first => (⟨1425169590855053982812762, 5135738357950501829792258⟩, ⟨1425169779855066696345470, 5135733637381494412729092⟩)
  | .residual .first => (⟨1425169590855053982812762, 0⟩, ⟨1425169779855066696345470, 0⟩)
  | .score .second => (⟨0, 38364517487191109280000000⟩, ⟨0, 38364490681759523472000000⟩)
  | .residual .second => (⟨38364490681759523472000000, 0⟩, ⟨38364517487191109280000000, 0⟩)
  | .score .third => (⟨873490567216483027921116, 6201724655357266229620204⟩, ⟨873490683055137857777460, 6201719105795989798799096⟩)
  | .residual .third => (⟨6753398129434560753690742, 0⟩, ⟨6753403752157195068188214, 0⟩)
  | .score .fourth => (⟨33060195790182124577458132, 0⟩, ⟨33060215429727548733522168, 0⟩)
  | .residual .fourth => (⟨8093354167613952983592168, 0⟩, ⟨8093361703373456034458332, 0⟩)
  | .score .fifth => (⟨20102031048192212613138284, 0⟩, ⟨20102046281668223315706008, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0008_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0008 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0008_first hr
  · exact w150D5Samples0008_second hr
  · exact w150D5Samples0008_third hr
  · exact w150D5Samples0008_fourth hr
  · exact w150D5Samples0008_fifth hr

theorem w150D5Charge0008_checked :
    blockCheck w150D5Packet0008 w150D5Samples0008 MeshSide.shared 20000000 w150D5Charge0008 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0008_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0008 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0008 b :=
  blockPrices_sound w150D5Charge0008_checked w150D5Charge0008_columns hb

theorem w150D5Charge0008_peak :
    packetPeaks w150D5Packet0008 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0008_checked w150D5Charge0008_columns (by decide)

def w150D5Charge0009 : Component → Lanes × Lanes
  | .rough => (⟨102885923898959868140000000, 0⟩, ⟨102886061320765795700000000, 0⟩)
  | .score .first => (⟨3294461347482440883467942, 14063280695304913174393034⟩, ⟨3294461779937244111806152, 14063256184984493192130740⟩)
  | .residual .first => (⟨3294461347482440883467942, 0⟩, ⟨3294461779937244111806152, 0⟩)
  | .score .second => (⟨0, 246926547169837909680000000⟩, ⟨0, 246926217357503683536000000⟩)
  | .residual .second => (⟨246926217357503683536000000, 0⟩, ⟨246926547169837909680000000, 0⟩)
  | .score .third => (⟨7713714989719406352910630, 2909372336305101288316880⟩, ⟨7713717514264846197741862, 2909371937825873493160044⟩)
  | .residual .third => (⟨4256349860185907730889864, 0⟩, ⟨4256350439735470063085090, 0⟩)
  | .score .fourth => (⟨367204776156439604084171574, 0⟩, ⟨367205269612978323931140942, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨133015434087989478241943530, 0⟩, ⟨133015619499850533102770854, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0009_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0009 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0009_first hr
  · exact w150D5Samples0009_second hr
  · exact w150D5Samples0009_third hr
  · exact w150D5Samples0009_fourth hr
  · exact w150D5Samples0009_fifth hr

theorem w150D5Charge0009_checked :
    blockCheck w150D5Packet0009 w150D5Samples0009 MeshSide.shared 20000000 w150D5Charge0009 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0009_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0009 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0009 b :=
  blockPrices_sound w150D5Charge0009_checked w150D5Charge0009_columns hb

theorem w150D5Charge0009_peak :
    packetPeaks w150D5Packet0009 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0009_checked w150D5Charge0009_columns (by decide)

def w150D5Charge0010 : Component → Lanes × Lanes
  | .rough => (⟨111170637416343880880000000, 0⟩, ⟨111170817042784898700000000, 0⟩)
  | .score .first => (⟨10810356549096853597471448, 36663812355656106342124666⟩, ⟨10810360867962749751810656, 36663745445752086255492306⟩)
  | .residual .first => (⟨10810356549096853597471448, 0⟩, ⟨10810360867962749751810656, 0⟩)
  | .score .second => (⟨0, 228698722100922861072000000⟩, ⟨0, 228698306223351096048000000⟩)
  | .residual .second => (⟨228698306223351096048000000, 0⟩, ⟨228698722100922861072000000, 0⟩)
  | .score .third => (⟨17206488850075498254733062, 28814822116612267390320472⟩, ⟨17206495386502821363335684, 28814773777218605295583826⟩)
  | .residual .third => (⟨28814773777218605295583826, 0⟩, ⟨28814822116612267390320472, 0⟩)
  | .score .fourth => (⟨331176206291757578110216142, 0⟩, ⟨331176706285459055902711784, 0⟩)
  | .residual .fourth => (⟨13170957671947612186522096, 0⟩, ⟨13170959658024964593335104, 0⟩)
  | .score .fifth => (⟨145958962899163135205164334, 0⟩, ⟨145959215195733579661033372, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0010_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0010 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0010_first hr
  · exact w150D5Samples0010_second hr
  · exact w150D5Samples0010_third hr
  · exact w150D5Samples0010_fourth hr
  · exact w150D5Samples0010_fifth hr

theorem w150D5Charge0010_checked :
    blockCheck w150D5Packet0010 w150D5Samples0010 MeshSide.shared 20000000 w150D5Charge0010 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0010_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0010 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0010 b :=
  blockPrices_sound w150D5Charge0010_checked w150D5Charge0010_columns hb

theorem w150D5Charge0010_peak :
    packetPeaks w150D5Packet0010 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0010_checked w150D5Charge0010_columns (by decide)

def w150D5Charge0011 : Component → Lanes × Lanes
  | .rough => (⟨6668008700512505920000000, 0⟩, ⟨6668010629978755160000000, 0⟩)
  | .score .first => (⟨4339598897410256330286352, 67715980946816450231322⟩, ⟨4339600100224855794780760, 67715943420353799427396⟩)
  | .residual .first => (⟨4339598897410256330286352, 0⟩, ⟨4339600100224855794780760, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨6554709734337417997966748, 0⟩, ⟨6554711569761925153791460, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨31872885866445528484458860, 0⟩, ⟨31872894700711952994162166, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4191680609646790549698708, 0⟩, ⟨4191681816964845821414154, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0011_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0011 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0011_first hr
  · exact w150D5Samples0011_second hr
  · exact w150D5Samples0011_third hr
  · exact w150D5Samples0011_fourth hr
  · exact w150D5Samples0011_fifth hr

theorem w150D5Charge0011_checked :
    blockCheck w150D5Packet0011 w150D5Samples0011 MeshSide.shared 20000000 w150D5Charge0011 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0011_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0011 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0011 b :=
  blockPrices_sound w150D5Charge0011_checked w150D5Charge0011_columns hb

theorem w150D5Charge0011_peak :
    packetPeaks w150D5Packet0011 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0011_checked w150D5Charge0011_columns (by decide)

def w150D5Charge0012 : Component → Lanes × Lanes
  | .rough => (⟨7227065061348714520000000, 0⟩, ⟨7227068138715909020000000, 0⟩)
  | .score .first => (⟨0, 1676405989601448857685178⟩, ⟨0, 1676405271905512871416046⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨102564255792706332797130, 0⟩, ⟨102564295602399268042098, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨7949771567483585972, 0⟩, ⟨7949774952587499922, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4045760888091933694426188, 0⟩, ⟨4045762610823323009168238, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0012_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0012 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0012_first hr
  · exact w150D5Samples0012_second hr
  · exact w150D5Samples0012_third hr
  · exact w150D5Samples0012_fourth hr
  · exact w150D5Samples0012_fifth hr

theorem w150D5Charge0012_checked :
    blockCheck w150D5Packet0012 w150D5Samples0012 MeshSide.shared 20000000 w150D5Charge0012 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0012_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0012 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0012 b :=
  blockPrices_sound w150D5Charge0012_checked w150D5Charge0012_columns hb

theorem w150D5Charge0012_peak :
    packetPeaks w150D5Packet0012 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0012_checked w150D5Charge0012_columns (by decide)

def w150D5Charge0013 : Component → Lanes × Lanes
  | .rough => (⟨3507746583974927100000000, 0⟩, ⟨3507748289772467580000000, 0⟩)
  | .score .first => (⟨362179237905047376472446, 0⟩, ⟨362179360381421144313894, 0⟩)
  | .residual .first => (⟨362179237905047376472446, 0⟩, ⟨362179360381421144313894, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨652666603680285962195510, 0⟩, ⟨652666882390958673820952, 0⟩)
  | .residual .third => (⟨36079658359687648, 0⟩, ⟨36079659685447150, 0⟩)
  | .score .fourth => (⟨2788829186669428667922240, 0⟩, ⟨2788830445544001549298752, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3899276934554577222172044, 0⟩, ⟨3899278798242677571841722, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0013_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0013 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0013_first hr
  · exact w150D5Samples0013_second hr
  · exact w150D5Samples0013_third hr
  · exact w150D5Samples0013_fourth hr
  · exact w150D5Samples0013_fifth hr

theorem w150D5Charge0013_checked :
    blockCheck w150D5Packet0013 w150D5Samples0013 MeshSide.shared 20000000 w150D5Charge0013 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0013_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0013 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0013 b :=
  blockPrices_sound w150D5Charge0013_checked w150D5Charge0013_columns hb

theorem w150D5Charge0013_peak :
    packetPeaks w150D5Packet0013 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0013_checked w150D5Charge0013_columns (by decide)

def w150D5Charge0014 : Component → Lanes × Lanes
  | .rough => (⟨1704004700429063500000000, 0⟩, ⟨1704004890841296900000000, 0⟩)
  | .score .first => (⟨236630303503786913745834, 215793286231436379432458⟩, ⟨236630330374538686952964, 215793262534341921514388⟩)
  | .residual .first => (⟨236630303503786913745834, 0⟩, ⟨236630330374538686952964, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨236630215612051688869896, 12694877841910558494462⟩, ⟨236630242482793481457616, 12694876447836977220732⟩)
  | .residual .third => (⟨12694964339572202096670, 0⟩, ⟨12694965733655763989810, 0⟩)
  | .score .fourth => (⟨644541236757015609011204, 0⟩, ⟨644541309948430742261474, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1693208767355200919009490, 0⟩, ⟨1693208957900564544596250, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0014_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0014 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0014_first hr
  · exact w150D5Samples0014_second hr
  · exact w150D5Samples0014_third hr
  · exact w150D5Samples0014_fourth hr
  · exact w150D5Samples0014_fifth hr

theorem w150D5Charge0014_checked :
    blockCheck w150D5Packet0014 w150D5Samples0014 MeshSide.shared 20000000 w150D5Charge0014 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0014_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0014 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0014 b :=
  blockPrices_sound w150D5Charge0014_checked w150D5Charge0014_columns hb

theorem w150D5Charge0014_peak :
    packetPeaks w150D5Packet0014 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0014_checked w150D5Charge0014_columns (by decide)

def w150D5Charge0015 : Component → Lanes × Lanes
  | .rough => (⟨5557464083037501640000000, 0⟩, ⟨5557465456777187380000000, 0⟩)
  | .score .first => (⟨0, 1453498959818959909646462⟩, ⟨0, 1453498600531219875175436⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 427505807276402428331548⟩, ⟨0, 427505701602026598656344⟩)
  | .residual .third => (⟨427505701602026598656344, 0⟩, ⟨427505807276402428331548, 0⟩)
  | .score .fourth => (⟨741001139033355458668416, 0⟩, ⟨741001322200112212999872, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4949344688961614364294804, 0⟩, ⟨4949345912381346105849618, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0015_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0015 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0015_first hr
  · exact w150D5Samples0015_second hr
  · exact w150D5Samples0015_third hr
  · exact w150D5Samples0015_fourth hr
  · exact w150D5Samples0015_fifth hr

theorem w150D5Charge0015_checked :
    blockCheck w150D5Packet0015 w150D5Samples0015 MeshSide.shared 20000000 w150D5Charge0015 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0015_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0015 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0015 b :=
  blockPrices_sound w150D5Charge0015_checked w150D5Charge0015_columns hb

theorem w150D5Charge0015_peak :
    packetPeaks w150D5Packet0015 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0015_checked w150D5Charge0015_columns (by decide)

def w150D5Charge0016 : Component → Lanes × Lanes
  | .rough => (⟨3154967662793000420000000, 0⟩, ⟨3154968473613674480000000, 0⟩)
  | .score .first => (⟨0, 194156444369338166131752⟩, ⟨0, 194156394471514966546758⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨97071098558516199022434, 0⟩, ⟨97071123505603452298296, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨420665720337907035200448, 0⟩, ⟨420665828448195118586112, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3787609981452176126019492, 0⟩, ⟨3787610954860719882283248, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0016_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0016 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0016_first hr
  · exact w150D5Samples0016_second hr
  · exact w150D5Samples0016_third hr
  · exact w150D5Samples0016_fourth hr
  · exact w150D5Samples0016_fifth hr

theorem w150D5Charge0016_checked :
    blockCheck w150D5Packet0016 w150D5Samples0016 MeshSide.shared 20000000 w150D5Charge0016 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0016_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0016 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0016 b :=
  blockPrices_sound w150D5Charge0016_checked w150D5Charge0016_columns hb

theorem w150D5Charge0016_peak :
    packetPeaks w150D5Packet0016 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0016_checked w150D5Charge0016_columns (by decide)

def w150D5ChargePage001 : Component → Lanes × Lanes
  | .rough => (⟨426885092467597770800000000, 0⟩, ⟨426885521954085440060000000, 0⟩)
  | .score .first => (⟨107309857457631028586400504, 68309880433878247216566704⟩, ⟨107309925798793501945321204, 68309779884961466036288420⟩)
  | .residual .first => (⟨107309857457631028586400504, 0⟩, ⟨107309925798793501945321204, 0⟩)
  | .score .second => (⟨0, 538488753047201386272000000⟩, ⟨0, 538487976781902746928000000⟩)
  | .residual .second => (⟨538487976781902746928000000, 0⟩, ⟨538488753047201386272000000, 0⟩)
  | .score .third => (⟨118945837725408967677118364, 43986248455850110497228422⟩, ⟨118945908005820064105906252, 43986192631740460544651246⟩)
  | .residual .third => (⟨49829428578356019283350810, 0⟩, ⟨49829488774151691833795260, 0⟩)
  | .score .fourth => (⟨901049085855093154211334576, 494367577066834162270474⟩, ⟨901050192031636985865388964, 494367339141139849984260⟩)
  | .residual .fourth => (⟨26522347280482387437531068, 0⟩, ⟨26522357773289989364892390, 0⟩)
  | .score .fifth => (⟨531924199973774589975018542, 0⟩, ⟨531924781718677240592087318, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D5ChargePage001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page001.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage001 b := by
  have h1 := w150D5Charge0001_price hb
  have h2 := w150D5Charge0002_price hb
  have h3 := w150D5Charge0003_price hb
  have h4 := w150D5Charge0004_price hb
  have h5 := w150D5Charge0005_price hb
  have h6 := w150D5Charge0006_price hb
  have h7 := w150D5Charge0007_price hb
  have h8 := w150D5Charge0008_price hb
  have h9 := w150D5Charge0009_price hb
  have h10 := w150D5Charge0010_price hb
  have h11 := w150D5Charge0011_price hb
  have h12 := w150D5Charge0012_price hb
  have h13 := w150D5Charge0013_price hb
  have h14 := w150D5Charge0014_price hb
  have h15 := w150D5Charge0015_price hb
  have h16 := w150D5Charge0016_price hb
  simp only [w150D5Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage001_peak :
    packetPeaks (w150D5Page001.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0001_peak, w150D5Charge0002_peak, w150D5Charge0003_peak, w150D5Charge0004_peak, w150D5Charge0005_peak, w150D5Charge0006_peak, w150D5Charge0007_peak, w150D5Charge0008_peak, w150D5Charge0009_peak, w150D5Charge0010_peak, w150D5Charge0011_peak, w150D5Charge0012_peak, w150D5Charge0013_peak, w150D5Charge0014_peak, w150D5Charge0015_peak, w150D5Charge0016_peak]


end Goldbach.DS7.Finite
