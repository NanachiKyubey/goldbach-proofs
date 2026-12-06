import Goldbach.DoubleSieve7Data150DegreeD6Page031
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0113
import Goldbach.DoubleSieve7Data150SamplesD6Part0114
import Goldbach.DoubleSieve7Data150SamplesD6Part0115
import Goldbach.DoubleSieve7Data150SamplesD6Part0116

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0481 : Component → Lanes × Lanes
  | .rough => (⟨8366129851330960000000, 0⟩, ⟨8366134294784940000000, 0⟩)
  | .score .first => (⟨0, 78448632227621722036368⟩, ⟨0, 78448590561677235026112⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 100393611537419280000000⟩, ⟨0, 100393558215971520000000⟩)
  | .residual .second => (⟨100393558215971520000000, 0⟩, ⟨100393611537419280000000, 0⟩)
  | .score .third => (⟨0, 38612965033286598920154⟩, ⟨0, 38612944525017533276536⟩)
  | .residual .third => (⟨38612944525017533276536, 0⟩, ⟨38612965033286598920154, 0⟩)
  | .score .fourth => (⟨30768787554466933468088, 0⟩, ⟨30768803896514445068682, 0⟩)
  | .residual .fourth => (⟨69624770661504586531912, 0⟩, ⟨69624807640904834931318, 0⟩)
  | .score .fifth => (⟨42625957822098889917384, 0⟩, ⟨42625980461776411272726, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0481_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0481 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0481_first hr
  · exact w150D6Samples0481_second hr
  · exact w150D6Samples0481_third hr
  · exact w150D6Samples0481_fourth hr
  · exact w150D6Samples0481_fifth hr

theorem w150D6Charge0481_checked :
    blockCheck w150D6Packet0481 w150D6Samples0481 MeshSide.shared 20000000 w150D6Charge0481 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0481_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0481 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0481 b :=
  blockPrices_sound w150D6Charge0481_checked w150D6Charge0481_columns hb

theorem w150D6Charge0481_peak :
    packetPeaks w150D6Packet0481 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0481_checked w150D6Charge0481_columns (by decide)

def w150D6Charge0482 : Component → Lanes × Lanes
  | .rough => (⟨56844959816384940000000, 0⟩, ⟨56844987776557880000000, 0⟩)
  | .score .first => (⟨0, 533031312065673107346336⟩, ⟨0, 533031049885166949556368⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 682139853318694560000000⟩, ⟨0, 682139517796619280000000⟩)
  | .residual .second => (⟨682139517796619280000000, 0⟩, ⟨682139853318694560000000, 0⟩)
  | .score .third => (⟨0, 251648639625207934313700⟩, ⟨0, 251648515847549441471850⟩)
  | .residual .third => (⟨251648515847549441471850, 0⟩, ⟨251648639625207934313700, 0⟩)
  | .score .fourth => (⟨227379981377939300962350, 0⟩, ⟨227380093218700961394700, 0⟩)
  | .residual .fourth => (⟨454759536418679979037650, 0⟩, ⟨454759760099993598605300, 0⟩)
  | .score .fifth => (⟨284906142770283889890840, 0⟩, ⟨284906282906279222749680, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0482_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0482 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0482_first hr
  · exact w150D6Samples0482_second hr
  · exact w150D6Samples0482_third hr
  · exact w150D6Samples0482_fourth hr
  · exact w150D6Samples0482_fifth hr

theorem w150D6Charge0482_checked :
    blockCheck w150D6Packet0482 w150D6Samples0482 MeshSide.shared 20000000 w150D6Charge0482 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0482_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0482 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0482 b :=
  blockPrices_sound w150D6Charge0482_checked w150D6Charge0482_columns hb

theorem w150D6Charge0482_peak :
    packetPeaks w150D6Packet0482 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0482_checked w150D6Charge0482_columns (by decide)

def w150D6Charge0483 : Component → Lanes × Lanes
  | .rough => (⟨769518141617180000000, 0⟩, ⟨769518968664840000000, 0⟩)
  | .score .first => (⟨0, 7248122076893071033472⟩, ⟨0, 7248114278896742822456⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9234227623978080000000⟩, ⟨0, 9234217699406160000000⟩)
  | .residual .second => (⟨9234217699406160000000, 0⟩, ⟨9234227623978080000000, 0⟩)
  | .score .third => (⟨0, 7210011312122770853212⟩, ⟨0, 7210002694504359968186⟩)
  | .residual .third => (⟨7210002694504359968186, 0⟩, ⟨7210011312122770853212, 0⟩)
  | .score .fourth => (⟨5858030700886421395988, 0⟩, ⟨5858037806746409297116, 0⟩)
  | .residual .fourth => (⟨4510353627176577092472, 0⟩, ⟨4510357945241625204628, 0⟩)
  | .score .fifth => (⟨7925179470634456675674, 0⟩, ⟨7925188962500359622256, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0483_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0483 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0483_first hr
  · exact w150D6Samples0483_second hr
  · exact w150D6Samples0483_third hr
  · exact w150D6Samples0483_fourth hr
  · exact w150D6Samples0483_fifth hr

theorem w150D6Charge0483_checked :
    blockCheck w150D6Packet0483 w150D6Samples0483 MeshSide.shared 20000000 w150D6Charge0483 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0483_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0483 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0483 b :=
  blockPrices_sound w150D6Charge0483_checked w150D6Charge0483_columns hb

theorem w150D6Charge0483_peak :
    packetPeaks w150D6Packet0483 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0483_checked w150D6Charge0483_columns (by decide)

def w150D6Charge0484 : Component → Lanes × Lanes
  | .rough => (⟨1019673938754620000000, 0⟩, ⟨1019674183173220000000, 0⟩)
  | .score .first => (⟨0, 9694752560528964370408⟩, ⟨0, 9694750236671121057368⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 12236090198078640000000⟩, ⟨0, 12236087265055440000000⟩)
  | .residual .second => (⟨12236087265055440000000, 0⟩, ⟨12236090198078640000000, 0⟩)
  | .score .third => (⟨0, 12047847229416266999902⟩, ⟨0, 12047844341515404722642⟩)
  | .residual .third => (⟨12047844341515404722642, 0⟩, ⟨12047847229416266999902, 0⟩)
  | .score .fourth => (⟨9834191157632784719678, 0⟩, ⟨9834193514914993792018, 0⟩)
  | .residual .fourth => (⟨2401896107422655280322, 0⟩, ⟨2401896683163646207982, 0⟩)
  | .score .fifth => (⟨13394766723999875439570, 0⟩, ⟨13394769934761674456670, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0484_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0484 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0484_first hr
  · exact w150D6Samples0484_second hr
  · exact w150D6Samples0484_third hr
  · exact w150D6Samples0484_fourth hr
  · exact w150D6Samples0484_fifth hr

theorem w150D6Charge0484_checked :
    blockCheck w150D6Packet0484 w150D6Samples0484 MeshSide.shared 20000000 w150D6Charge0484 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0484_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0484 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0484 b :=
  blockPrices_sound w150D6Charge0484_checked w150D6Charge0484_columns hb

theorem w150D6Charge0484_peak :
    packetPeaks w150D6Packet0484 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0484_checked w150D6Charge0484_columns (by decide)

def w150D6Charge0485 : Component → Lanes × Lanes
  | .rough => (⟨17782270614886200000000, 0⟩, ⟨17782276940825240000000, 0⟩)
  | .score .first => (⟨0, 169068490454087147377136⟩, ⟨0, 169068430308979310149680⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 213387323289902880000000⟩, ⟨0, 213387247378634400000000⟩)
  | .residual .second => (⟨213387247378634400000000, 0⟩, ⟨213387323289902880000000, 0⟩)
  | .score .third => (⟨0, 82619273601513797675492⟩, ⟨0, 82619244210199621685460⟩)
  | .residual .third => (⟨82619244210199621685460, 0⟩, ⟨82619273601513797675492, 0⟩)
  | .score .fourth => (⟨48209755702898339272320, 0⟩, ⟨48209772853237703387264, 0⟩)
  | .residual .fourth => (⟨165177491675736060727680, 0⟩, ⟨165177550436665176612736, 0⟩)
  | .score .fifth => (⟨92283502853620251980100, 0⟩, ⟨92283535682938064800020, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0485_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0485 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0485_first hr
  · exact w150D6Samples0485_second hr
  · exact w150D6Samples0485_third hr
  · exact w150D6Samples0485_fourth hr
  · exact w150D6Samples0485_fifth hr

theorem w150D6Charge0485_checked :
    blockCheck w150D6Packet0485 w150D6Samples0485 MeshSide.shared 20000000 w150D6Charge0485 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0485_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0485 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0485 b :=
  blockPrices_sound w150D6Charge0485_checked w150D6Charge0485_columns hb

theorem w150D6Charge0485_peak :
    packetPeaks w150D6Packet0485 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0485_checked w150D6Charge0485_columns (by decide)

def w150D6Charge0486 : Component → Lanes × Lanes
  | .rough => (⟨3245484895770980000000, 0⟩, ⟨3245485765267360000000, 0⟩)
  | .score .first => (⟨0, 30857093326683723709504⟩, ⟨0, 30857085059776121770472⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 38945829183208320000000⟩, ⟨0, 38945818749251760000000⟩)
  | .residual .second => (⟨38945818749251760000000, 0⟩, ⟨38945829183208320000000, 0⟩)
  | .score .third => (⟨0, 14467391185729285289712⟩, ⟨0, 14467387309778141501766⟩)
  | .residual .third => (⟨14467387309778141501766, 0⟩, ⟨14467391185729285289712, 0⟩)
  | .score .fourth => (⟨9844645522701382235084, 0⟩, ⟨9844648160175879659488, 0⟩)
  | .residual .fourth => (⟨29101173226550377764916, 0⟩, ⟨29101181023032440340512, 0⟩)
  | .score .fifth => (⟨16573258805669401549428, 0⟩, ⟨16573263245803618507296, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0486_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0486 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0486_first hr
  · exact w150D6Samples0486_second hr
  · exact w150D6Samples0486_third hr
  · exact w150D6Samples0486_fourth hr
  · exact w150D6Samples0486_fifth hr

theorem w150D6Charge0486_checked :
    blockCheck w150D6Packet0486 w150D6Samples0486 MeshSide.shared 20000000 w150D6Charge0486 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0486_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0486 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0486 b :=
  blockPrices_sound w150D6Charge0486_checked w150D6Charge0486_columns hb

theorem w150D6Charge0486_peak :
    packetPeaks w150D6Packet0486 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0486_checked w150D6Charge0486_columns (by decide)

def w150D6Charge0487 : Component → Lanes × Lanes
  | .rough => (⟨527405854520500000000, 0⟩, ⟨527406048623700000000, 0⟩)
  | .score .first => (⟨0, 5015012237645913909336⟩, ⟨0, 5015010392167012349632⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6328872583484400000000⟩, ⟨0, 6328870254246000000000⟩)
  | .residual .second => (⟨6328870254246000000000, 0⟩, ⟨6328872583484400000000, 0⟩)
  | .score .third => (⟨0, 2614400542191098096286⟩, ⟨0, 2614399603276458031382⟩)
  | .residual .third => (⟨2614399603276458031382, 0⟩, ⟨2614400542191098096286, 0⟩)
  | .score .fourth => (⟨1320141935033816868166, 0⟩, ⟨1320142399190968723008, 0⟩)
  | .residual .fourth => (⟨5025176778211514194544, 0⟩, ⟨5025178643419945757172, 0⟩)
  | .score .fifth => (⟨2853305361665458722282, 0⟩, ⟨2853306385675977823236, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0487_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0487 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0487_first hr
  · exact w150D6Samples0487_second hr
  · exact w150D6Samples0487_third hr
  · exact w150D6Samples0487_fourth hr
  · exact w150D6Samples0487_fifth hr

theorem w150D6Charge0487_checked :
    blockCheck w150D6Packet0487 w150D6Samples0487 MeshSide.shared 20000000 w150D6Charge0487 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0487_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0487 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0487 b :=
  blockPrices_sound w150D6Charge0487_checked w150D6Charge0487_columns hb

theorem w150D6Charge0487_peak :
    packetPeaks w150D6Packet0487 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0487_checked w150D6Charge0487_columns (by decide)

def w150D6Charge0488 : Component → Lanes × Lanes
  | .rough => (⟨25123765453180000000, 0⟩, ⟨25123765903220000000, 0⟩)
  | .score .first => (⟨0, 242154553400638899232⟩, ⟨0, 242154549062943840608⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 301485190838640000000⟩, ⟨0, 301485185438160000000⟩)
  | .residual .second => (⟨301485185438160000000, 0⟩, ⟨301485190838640000000, 0⟩)
  | .score .third => (⟨0, 297620107981686599726⟩, ⟨0, 297620102650441518394⟩)
  | .residual .third => (⟨297620102650441518394, 0⟩, ⟨297620107981686599726, 0⟩)
  | .score .fourth => (⟨218018514399049431036, 0⟩, ⟨218018518304397632244, 0⟩)
  | .residual .fourth => (⟨83466671039110568964, 0⟩, ⟨83466672534242367756, 0⟩)
  | .score .fifth => (⟨332409930351793994598, 0⟩, ⟨332409936306226475442, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0488_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0488 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0488_first hr
  · exact w150D6Samples0488_second hr
  · exact w150D6Samples0488_third hr
  · exact w150D6Samples0488_fourth hr
  · exact w150D6Samples0488_fifth hr

theorem w150D6Charge0488_checked :
    blockCheck w150D6Packet0488 w150D6Samples0488 MeshSide.shared 20000000 w150D6Charge0488 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0488_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0488 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0488 b :=
  blockPrices_sound w150D6Charge0488_checked w150D6Charge0488_columns hb

theorem w150D6Charge0488_peak :
    packetPeaks w150D6Packet0488 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0488_checked w150D6Charge0488_columns (by decide)

def w150D6Charge0489 : Component → Lanes × Lanes
  | .rough => (⟨331724582104320000000, 0⟩, ⟨331724646920900000000, 0⟩)
  | .score .first => (⟨0, 3197316598019240571040⟩, ⟨0, 3197315973286863931392⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3980695763050800000000⟩, ⟨0, 3980694985251840000000⟩)
  | .residual .second => (⟨3980694985251840000000, 0⟩, ⟨3980695763050800000000, 0⟩)
  | .score .third => (⟨0, 1551452123612147534750⟩, ⟨0, 1551451820469702076800⟩)
  | .residual .third => (⟨1551451820469702076800, 0⟩, ⟨1551452123612147534750, 0⟩)
  | .score .fourth => (⟨578675918905676500608, 0⟩, ⟨578676031974758550210, 0⟩)
  | .residual .fourth => (⟨3402019066346163499392, 0⟩, ⟨3402019731076041449790, 0⟩)
  | .score .fifth => (⟨1752901723724762788992, 0⟩, ⟨1752902066229059839290, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0489_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0489 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0489_first hr
  · exact w150D6Samples0489_second hr
  · exact w150D6Samples0489_third hr
  · exact w150D6Samples0489_fourth hr
  · exact w150D6Samples0489_fifth hr

theorem w150D6Charge0489_checked :
    blockCheck w150D6Packet0489 w150D6Samples0489 MeshSide.shared 20000000 w150D6Charge0489 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0489_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0489 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0489 b :=
  blockPrices_sound w150D6Charge0489_checked w150D6Charge0489_columns hb

theorem w150D6Charge0489_peak :
    packetPeaks w150D6Packet0489 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0489_checked w150D6Charge0489_columns (by decide)

def w150D6Charge0490 : Component → Lanes × Lanes
  | .rough => (⟨101195198880160000000, 0⟩, ⟨101195265032840000000, 0⟩)
  | .score .first => (⟨0, 975367080901911210304⟩, ⟨0, 975366443291580682496⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1214343180394080000000⟩, ⟨0, 1214342386561920000000⟩)
  | .residual .second => (⟨1214342386561920000000, 0⟩, ⟨1214343180394080000000, 0⟩)
  | .score .third => (⟨0, 454211496341364720156⟩, ⟨0, 454211199417316346544⟩)
  | .residual .third => (⟨454211199417316346544, 0⟩, ⟨454211496341364720156, 0⟩)
  | .score .fourth => (⟨209136990593981275056, 0⟩, ⟨209137127309680913244, 0⟩)
  | .residual .fourth => (⟨1005205395967938724944, 0⟩, ⟨1005206053084399086756, 0⟩)
  | .score .fifth => (⟨526329506185805236992, 0⟩, ⟨526329850254573148608, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0490_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0490 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0490_first hr
  · exact w150D6Samples0490_second hr
  · exact w150D6Samples0490_third hr
  · exact w150D6Samples0490_fourth hr
  · exact w150D6Samples0490_fifth hr

theorem w150D6Charge0490_checked :
    blockCheck w150D6Packet0490 w150D6Samples0490 MeshSide.shared 20000000 w150D6Charge0490 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0490_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0490 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0490 b :=
  blockPrices_sound w150D6Charge0490_checked w150D6Charge0490_columns hb

theorem w150D6Charge0490_peak :
    packetPeaks w150D6Packet0490 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0490_checked w150D6Charge0490_columns (by decide)

def w150D6Charge0491 : Component → Lanes × Lanes
  | .rough => (⟨484909991600600000000, 0⟩, ⟨484910158435580000000, 0⟩)
  | .score .first => (⟨0, 4673789881171887646048⟩, ⟨0, 4673788273138672039360⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5818921901226960000000⟩, ⟨0, 5818919899207200000000⟩)
  | .residual .second => (⟨5818919899207200000000, 0⟩, ⟨5818921901226960000000, 0⟩)
  | .score .third => (⟨0, 2359276599331743984178⟩, ⟨0, 2359275787614650793460⟩)
  | .residual .third => (⟨2359275787614650793460, 0⟩, ⟨2359276599331743984178, 0⟩)
  | .score .fourth => (⟨689650967331165854820, 0⟩, ⟨689651204607995234826, 0⟩)
  | .residual .fourth => (⟨5129268931876034145180, 0⟩, ⟨5129270696618964765174, 0⟩)
  | .score .fifth => (⟨2602650124268026371000, 0⟩, ⟨2602651019718912000300, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0491_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0491 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0491_first hr
  · exact w150D6Samples0491_second hr
  · exact w150D6Samples0491_third hr
  · exact w150D6Samples0491_fourth hr
  · exact w150D6Samples0491_fifth hr

theorem w150D6Charge0491_checked :
    blockCheck w150D6Packet0491 w150D6Samples0491 MeshSide.shared 20000000 w150D6Charge0491 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0491_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0491 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0491 b :=
  blockPrices_sound w150D6Charge0491_checked w150D6Charge0491_columns hb

theorem w150D6Charge0491_peak :
    packetPeaks w150D6Packet0491 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0491_checked w150D6Charge0491_columns (by decide)

def w150D6Charge0492 : Component → Lanes × Lanes
  | .rough => (⟨25127658609647800000000, 0⟩, ⟨25127662983756700000000, 0⟩)
  | .score .first => (⟨0, 236200137583497511778140⟩, ⟨0, 236200096466855480520760⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 301531955805080400000000⟩, ⟨0, 301531903315773600000000⟩)
  | .residual .second => (⟨301531903315773600000000, 0⟩, ⟨301531955805080400000000, 0⟩)
  | .score .third => (⟨0, 128731075421383943773730⟩, ⟨0, 128731053012465809554820⟩)
  | .residual .third => (⟨128731053012465809554820, 0⟩, ⟨128731075421383943773730, 0⟩)
  | .score .fourth => (⟨97997903756348473506920, 0⟩, ⟨97997920815379307259380, 0⟩)
  | .residual .fourth => (⟨203533999559425126493080, 0⟩, ⟨203534034989701092740620, 0⟩)
  | .score .fifth => (⟨134027018647415843037540, 0⟩, ⟨134027041978231666881810, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0492_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0492 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0492_first hr
  · exact w150D6Samples0492_second hr
  · exact w150D6Samples0492_third hr
  · exact w150D6Samples0492_fourth hr
  · exact w150D6Samples0492_fifth hr

theorem w150D6Charge0492_checked :
    blockCheck w150D6Packet0492 w150D6Samples0492 MeshSide.shared 20000000 w150D6Charge0492 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0492_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0492 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0492 b :=
  blockPrices_sound w150D6Charge0492_checked w150D6Charge0492_columns hb

theorem w150D6Charge0492_peak :
    packetPeaks w150D6Packet0492 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0492_checked w150D6Charge0492_columns (by decide)

def w150D6Charge0493 : Component → Lanes × Lanes
  | .rough => (⟨17353064231121620000000, 0⟩, ⟨17353070161326280000000, 0⟩)
  | .score .first => (⟨0, 163118932399361709570376⟩, ⟨0, 163118876655412998710804⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 208236841935915360000000⟩, ⟨0, 208236770773459440000000⟩)
  | .residual .second => (⟨208236770773459440000000, 0⟩, ⟨208236841935915360000000, 0⟩)
  | .score .third => (⟨0, 88634227874409788642416⟩, ⟨0, 88634197584720051333464⟩)
  | .residual .third => (⟨88634197584720051333464, 0⟩, ⟨88634227874409788642416, 0⟩)
  | .score .fourth => (⟨67676974795664241570268, 0⟩, ⟨67676997923470717856792, 0⟩)
  | .residual .fourth => (⟨140559795977795198429732, 0⟩, ⟨140559844012444642143208, 0⟩)
  | .score .fifth => (⟨94120318517502881243766, 0⟩, ⟨94120350682009624218204, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0493_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0493 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0493_first hr
  · exact w150D6Samples0493_second hr
  · exact w150D6Samples0493_third hr
  · exact w150D6Samples0493_fourth hr
  · exact w150D6Samples0493_fifth hr

theorem w150D6Charge0493_checked :
    blockCheck w150D6Packet0493 w150D6Samples0493 MeshSide.shared 20000000 w150D6Charge0493 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0493_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0493 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0493 b :=
  blockPrices_sound w150D6Charge0493_checked w150D6Charge0493_columns hb

theorem w150D6Charge0493_peak :
    packetPeaks w150D6Packet0493 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0493_checked w150D6Charge0493_columns (by decide)

def w150D6Charge0494 : Component → Lanes × Lanes
  | .rough => (⟨9331142259457540000000, 0⟩, ⟨9331144160973500000000, 0⟩)
  | .score .first => (⟨0, 87712794303956376088700⟩, ⟨0, 87712776429698365721668⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 111973729931682000000000⟩, ⟨0, 111973707113490480000000⟩)
  | .residual .second => (⟨111973707113490480000000, 0⟩, ⟨111973729931682000000000, 0⟩)
  | .score .third => (⟨0, 47947772610947353235100⟩, ⟨0, 47947762840071103408164⟩)
  | .residual .third => (⟨47947762840071103408164, 0⟩, ⟨47947772610947353235100, 0⟩)
  | .score .fourth => (⟨36391467875483569240556, 0⟩, ⟨36391475291398475362900, 0⟩)
  | .residual .fourth => (⟨75582239238006910759444, 0⟩, ⟨75582254640283524637100, 0⟩)
  | .score .fifth => (⟨48931057149745542221022, 0⟩, ⟨48931067120999170426050, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0494_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0494 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0494_first hr
  · exact w150D6Samples0494_second hr
  · exact w150D6Samples0494_third hr
  · exact w150D6Samples0494_fourth hr
  · exact w150D6Samples0494_fifth hr

theorem w150D6Charge0494_checked :
    blockCheck w150D6Packet0494 w150D6Samples0494 MeshSide.shared 20000000 w150D6Charge0494 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0494_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0494 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0494 b :=
  blockPrices_sound w150D6Charge0494_checked w150D6Charge0494_columns hb

theorem w150D6Charge0494_peak :
    packetPeaks w150D6Packet0494 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0494_checked w150D6Charge0494_columns (by decide)

def w150D6Charge0495 : Component → Lanes × Lanes
  | .rough => (⟨577617971280820000000, 0⟩, ⟨577618838745540000000, 0⟩)
  | .score .first => (⟨0, 5422663881198701747404⟩, ⟨0, 5422655727047454095486⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6923563182857712000000⟩, ⟨0, 6923552773304544000000⟩)
  | .residual .second => (⟨6923552773304544000000, 0⟩, ⟨6923563182857712000000, 0⟩)
  | .score .third => (⟨0, 2970005974292314801370⟩, ⟨0, 2970001503528903624162⟩)
  | .residual .third => (⟨2970001503528903624162, 0⟩, ⟨2970005974292314801370, 0⟩)
  | .score .fourth => (⟨2251400416316141793148, 0⟩, ⟨2251403799425852243756, 0⟩)
  | .residual .fourth => (⟨4672152356988402206852, 0⟩, ⟨4672159383431859756244, 0⟩)
  | .score .fifth => (⟨2978161083092114444046, 0⟩, ⟨2978165553873823129182, 0⟩)
  | .residual .fifth => (⟨4020392392941960, 0⟩, ⟨4020398465126540, 0⟩)

private theorem w150D6Charge0495_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0495 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0495_first hr
  · exact w150D6Samples0495_second hr
  · exact w150D6Samples0495_third hr
  · exact w150D6Samples0495_fourth hr
  · exact w150D6Samples0495_fifth hr

theorem w150D6Charge0495_checked :
    blockCheck w150D6Packet0495 w150D6Samples0495 MeshSide.shared 20000000 w150D6Charge0495 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0495_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0495 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0495 b :=
  blockPrices_sound w150D6Charge0495_checked w150D6Charge0495_columns hb

theorem w150D6Charge0495_peak :
    packetPeaks w150D6Packet0495 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0495_checked w150D6Charge0495_columns (by decide)

def w150D6Charge0496 : Component → Lanes × Lanes
  | .rough => (⟨4036164696445140000000, 0⟩, ⟨4036165939041060000000, 0⟩)
  | .score .first => (⟨0, 37846834177507657430832⟩, ⟨0, 37846822525776176573808⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 23409762446438148000000⟩, ⟨0, 23409755239381812000000⟩)
  | .residual .second => (⟨23409755239381812000000, 0⟩, ⟨23409762446438148000000, 0⟩)
  | .score .third => (⟨7265076676394239418814, 0⟩, ⟨7265078913060806698806, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 7803241502159440338012⟩, ⟨0, 7803239099811221805228⟩)
  | .residual .fourth => (⟨31212994339193033805228, 0⟩, ⟨31213003948597588338012, 0⟩)
  | .score .fifth => (⟨19933721407179935638920, 0⟩, ⟨19933727544085328224680, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0496_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0496 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0496_first hr
  · exact w150D6Samples0496_second hr
  · exact w150D6Samples0496_third hr
  · exact w150D6Samples0496_fourth hr
  · exact w150D6Samples0496_fifth hr

theorem w150D6Charge0496_checked :
    blockCheck w150D6Packet0496 w150D6Samples0496 MeshSide.shared 20000000 w150D6Charge0496 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0496_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0496 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0496 b :=
  blockPrices_sound w150D6Charge0496_checked w150D6Charge0496_columns hb

theorem w150D6Charge0496_peak :
    packetPeaks w150D6Packet0496 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0496_checked w150D6Charge0496_columns (by decide)

def w150D6ChargePage031 : Component → Lanes × Lanes
  | .rough => (⟨145924044419256560000000, 0⟩, ⟨145924099898032800000000, 0⟩)
  | .score .first => (⟨0, 1372753405408149284724636⟩, ⟨0, 1372752883766905028848470⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1726057107072250260000000⟩, ⟨0, 1726056449031053556000000⟩)
  | .residual .second => (⟨1726056449031053556000000, 0⟩, ⟨1726057107072250260000000, 0⟩)
  | .score .third => (⟨7265076676394239418814, 682166170737768095439884⟩, ⟨7265078913060806698806, 682165912382778939313630⟩)
  | .residual .third => (⟨682165912382778939313630, 0⟩, ⟨682166170737768095439884, 0⟩)
  | .score .fourth => (⟨539228763186601278094086, 7803241502159440338012⟩, ⟨539228972561352546375628, 7803239099811221805228⟩)
  | .residual .fourth => (⟨1195781540031919669262312, 0⟩, ⟨1195781992600193622944308, 0⟩)
  | .score .fifth => (⟨765766681897438929152154, 0⟩, ⟨765766973331443713575450, 0⟩)
  | .residual .fifth => (⟨4020392392941960, 0⟩, ⟨4020398465126540, 0⟩)

theorem w150D6ChargePage031_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page031.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage031 b := by
  have h1 := w150D6Charge0481_price hb
  have h2 := w150D6Charge0482_price hb
  have h3 := w150D6Charge0483_price hb
  have h4 := w150D6Charge0484_price hb
  have h5 := w150D6Charge0485_price hb
  have h6 := w150D6Charge0486_price hb
  have h7 := w150D6Charge0487_price hb
  have h8 := w150D6Charge0488_price hb
  have h9 := w150D6Charge0489_price hb
  have h10 := w150D6Charge0490_price hb
  have h11 := w150D6Charge0491_price hb
  have h12 := w150D6Charge0492_price hb
  have h13 := w150D6Charge0493_price hb
  have h14 := w150D6Charge0494_price hb
  have h15 := w150D6Charge0495_price hb
  have h16 := w150D6Charge0496_price hb
  simp only [w150D6Page031, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage031_peak :
    packetPeaks (w150D6Page031.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page031, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0481_peak, w150D6Charge0482_peak, w150D6Charge0483_peak, w150D6Charge0484_peak, w150D6Charge0485_peak, w150D6Charge0486_peak, w150D6Charge0487_peak, w150D6Charge0488_peak, w150D6Charge0489_peak, w150D6Charge0490_peak, w150D6Charge0491_peak, w150D6Charge0492_peak, w150D6Charge0493_peak, w150D6Charge0494_peak, w150D6Charge0495_peak, w150D6Charge0496_peak]


end Goldbach.DS7.Finite
