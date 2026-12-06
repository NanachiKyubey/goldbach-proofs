import Goldbach.DoubleSieve7Data150DegreeD6Page035
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0126
import Goldbach.DoubleSieve7Data150SamplesD6Part0127
import Goldbach.DoubleSieve7Data150SamplesD6Part0128
import Goldbach.DoubleSieve7Data150SamplesD6Part0129

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0545 : Component → Lanes × Lanes
  | .rough => (⟨91480631306436640000000, 0⟩, ⟨91480648857851960000000, 0⟩)
  | .score .first => (⟨0, 859969596728540888626904⟩, ⟨0, 859969431681912837779104⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1097767786294223520000000⟩, ⟨0, 1097767575677239680000000⟩)
  | .residual .second => (⟨1097767575677239680000000, 0⟩, ⟨1097767786294223520000000, 0⟩)
  | .score .third => (⟨2604644501169414782680, 498166759382302514701378⟩, ⟨2604647724303003424310, 498166664593775963797160⟩)
  | .residual .third => (⟨498166664593775963797160, 0⟩, ⟨498166759382302514701378, 0⟩)
  | .score .fourth => (⟨356235117481327065092440, 3562313174163201738026⟩, ⟨356235185263867109754302, 3562308765961993653928⟩)
  | .residual .fourth => (⟨745094766961874608561488, 0⟩, ⟨745094914204519611983724, 0⟩)
  | .score .fifth => (⟨500695943962879663344696, 0⟩, ⟨500696040195615539743422, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0545_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0545 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0545_first hr
  · exact w150D6Samples0545_second hr
  · exact w150D6Samples0545_third hr
  · exact w150D6Samples0545_fourth hr
  · exact w150D6Samples0545_fifth hr

theorem w150D6Charge0545_checked :
    blockCheck w150D6Packet0545 w150D6Samples0545 MeshSide.shared 20000000 w150D6Charge0545 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0545_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0545 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0545 b :=
  blockPrices_sound w150D6Charge0545_checked w150D6Charge0545_columns hb

theorem w150D6Charge0545_peak :
    packetPeaks w150D6Packet0545 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0545_checked w150D6Charge0545_columns (by decide)

def w150D6Charge0546 : Component → Lanes × Lanes
  | .rough => (⟨34651719748440000000, 0⟩, ⟨34651727104660000000, 0⟩)
  | .score .first => (⟨0, 338520851380602293236⟩, ⟨0, 338520779515963344024⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 415820725255920000000⟩, ⟨0, 415820636981280000000⟩)
  | .residual .second => (⟨415820636981280000000, 0⟩, ⟨415820725255920000000, 0⟩)
  | .score .third => (⟨651985257394543132980, 0⟩, ⟨651985395804614118470, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 891704526169004814362⟩, ⟨0, 891704336868926071308⟩)
  | .residual .fourth => (⟨1307524973850206071308, 0⟩, ⟨1307525251424924814362, 0⟩)
  | .score .fifth => (⟨230182188117981608556, 0⟩, ⟨230182236983400934634, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0546_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0546 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0546_first hr
  · exact w150D6Samples0546_second hr
  · exact w150D6Samples0546_third hr
  · exact w150D6Samples0546_fourth hr
  · exact w150D6Samples0546_fifth hr

theorem w150D6Charge0546_checked :
    blockCheck w150D6Packet0546 w150D6Samples0546 MeshSide.shared 20000000 w150D6Charge0546 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0546_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0546 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0546 b :=
  blockPrices_sound w150D6Charge0546_checked w150D6Charge0546_columns hb

theorem w150D6Charge0546_peak :
    packetPeaks w150D6Packet0546 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0546_checked w150D6Charge0546_columns (by decide)

def w150D6Charge0547 : Component → Lanes × Lanes
  | .rough => (⟨30140460936720000000, 0⟩, ⟨30140465389840000000, 0⟩)
  | .score .first => (⟨0, 294449277346527416464⟩, ⟨0, 294449233842953434512⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 361685584678080000000⟩, ⟨0, 361685531240640000000⟩)
  | .residual .second => (⟨361685531240640000000, 0⟩, ⟨361685584678080000000, 0⟩)
  | .score .third => (⟨567104210829312285240, 0⟩, ⟨567104294616455044280, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 160749174867550004528⟩, ⟨0, 160749151117572811824⟩)
  | .residual .fourth => (⟨522434682358212811824, 0⟩, ⟨522434759545630004528, 0⟩)
  | .score .fifth => (⟨891981448620368122224, 0⟩, ⟨891981580406688073328, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0547_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0547 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0547_first hr
  · exact w150D6Samples0547_second hr
  · exact w150D6Samples0547_third hr
  · exact w150D6Samples0547_fourth hr
  · exact w150D6Samples0547_fifth hr

theorem w150D6Charge0547_checked :
    blockCheck w150D6Packet0547 w150D6Samples0547 MeshSide.shared 20000000 w150D6Charge0547 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0547_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0547 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0547 b :=
  blockPrices_sound w150D6Charge0547_checked w150D6Charge0547_columns hb

theorem w150D6Charge0547_peak :
    packetPeaks w150D6Packet0547 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0547_checked w150D6Charge0547_columns (by decide)

def w150D6Charge0548 : Component → Lanes × Lanes
  | .rough => (⟨48959905664340000000, 0⟩, ⟨48959907834360000000, 0⟩)
  | .score .first => (⟨0, 478300825628240780856⟩, ⟨0, 478300804428806314164⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 587518894012320000000⟩, ⟨0, 587518867972080000000⟩)
  | .residual .second => (⟨587518867972080000000, 0⟩, ⟨587518894012320000000, 0⟩)
  | .score .third => (⟨921199205358756717030, 0⟩, ⟨921199246188506539620, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 594046924155488123112⟩, ⟨0, 594046897825910242428⟩)
  | .residual .fourth => (⟨1181565765797990242428, 0⟩, ⟨1181565818167808123112, 0⟩)
  | .score .fifth => (⟨1069905665392018906770, 0⟩, ⟨1069905712812794345580, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0548_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0548 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0548_first hr
  · exact w150D6Samples0548_second hr
  · exact w150D6Samples0548_third hr
  · exact w150D6Samples0548_fourth hr
  · exact w150D6Samples0548_fifth hr

theorem w150D6Charge0548_checked :
    blockCheck w150D6Packet0548 w150D6Samples0548 MeshSide.shared 20000000 w150D6Charge0548 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0548_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0548 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0548 b :=
  blockPrices_sound w150D6Charge0548_checked w150D6Charge0548_columns hb

theorem w150D6Charge0548_peak :
    packetPeaks w150D6Packet0548 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0548_checked w150D6Charge0548_columns (by decide)

def w150D6Charge0549 : Component → Lanes × Lanes
  | .rough => (⟨41213359439160000000, 0⟩, ⟨41213361524360000000, 0⟩)
  | .score .first => (⟨0, 402622997386086454856⟩, ⟨0, 402622977015278466936⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 494560338292320000000⟩, ⟨0, 494560313269920000000⟩)
  | .residual .second => (⟨494560313269920000000, 0⟩, ⟨494560338292320000000, 0⟩)
  | .score .third => (⟨775444998317702561220, 0⟩, ⟨775445037551531894620, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 780306347246129321112⟩, ⟨0, 780306307766340847272⟩)
  | .residual .fourth => (⟨1274866621036260847272, 0⟩, ⟨1274866685538449321112, 0⟩)
  | .score .fifth => (⟨581571062235907561488, 0⟩, ⟨581571091660637684848, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0549_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0549 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0549_first hr
  · exact w150D6Samples0549_second hr
  · exact w150D6Samples0549_third hr
  · exact w150D6Samples0549_fourth hr
  · exact w150D6Samples0549_fifth hr

theorem w150D6Charge0549_checked :
    blockCheck w150D6Packet0549 w150D6Samples0549 MeshSide.shared 20000000 w150D6Charge0549 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0549_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0549 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0549 b :=
  blockPrices_sound w150D6Charge0549_checked w150D6Charge0549_columns hb

theorem w150D6Charge0549_peak :
    packetPeaks w150D6Packet0549 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0549_checked w150D6Charge0549_columns (by decide)

def w150D6Charge0550 : Component → Lanes × Lanes
  | .rough => (⟨7578073809880000000, 0⟩, ⟨7578073856320000000, 0⟩)
  | .score .first => (⟨0, 74031981318516772672⟩, ⟨0, 74031980864833517848⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 90936886275840000000⟩, ⟨0, 90936885718560000000⟩)
  | .residual .second => (⟨90936885718560000000, 0⟩, ⟨90936886275840000000, 0⟩)
  | .score .third => (⟨142584334611903049460, 0⟩, ⟨142584335485689273440, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 91947302691013342144⟩, ⟨0, 91947302127541301896⟩)
  | .residual .fourth => (⟨182884187846101301896, 0⟩, ⟨182884188966853342144, 0⟩)
  | .score .fifth => (⟨165601301553463482140, 0⟩, ⟨165601302568302428960, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0550_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0550 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0550_first hr
  · exact w150D6Samples0550_second hr
  · exact w150D6Samples0550_third hr
  · exact w150D6Samples0550_fourth hr
  · exact w150D6Samples0550_fifth hr

theorem w150D6Charge0550_checked :
    blockCheck w150D6Packet0550 w150D6Samples0550 MeshSide.shared 20000000 w150D6Charge0550 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0550_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0550 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0550 b :=
  blockPrices_sound w150D6Charge0550_checked w150D6Charge0550_columns hb

theorem w150D6Charge0550_peak :
    packetPeaks w150D6Packet0550 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0550_checked w150D6Charge0550_columns (by decide)

def w150D6Charge0551 : Component → Lanes × Lanes
  | .rough => (⟨26714891313440000000, 0⟩, ⟨26714893615760000000, 0⟩)
  | .score .first => (⟨0, 260984063046401697296⟩, ⟨0, 260984040554497493024⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 320578723389120000000⟩, ⟨0, 320578695761280000000⟩)
  | .residual .second => (⟨320578695761280000000, 0⟩, ⟨320578723389120000000, 0⟩)
  | .score .third => (⟨502650818363627050480, 0⟩, ⟨502650861682651580920, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 687463285531798466992⟩, ⟨0, 687463226285428471648⟩)
  | .residual .fourth => (⟨1008041922046708471648, 0⟩, ⟨1008042008920918466992, 0⟩)
  | .score .fifth => (⟨170167528908860646064, 0⟩, ⟨170167543574093626456, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0551_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0551 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0551_first hr
  · exact w150D6Samples0551_second hr
  · exact w150D6Samples0551_third hr
  · exact w150D6Samples0551_fourth hr
  · exact w150D6Samples0551_fifth hr

theorem w150D6Charge0551_checked :
    blockCheck w150D6Packet0551 w150D6Samples0551 MeshSide.shared 20000000 w150D6Charge0551 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0551_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0551 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0551 b :=
  blockPrices_sound w150D6Charge0551_checked w150D6Charge0551_columns hb

theorem w150D6Charge0551_peak :
    packetPeaks w150D6Packet0551 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0551_checked w150D6Charge0551_columns (by decide)

def w150D6Charge0552 : Component → Lanes × Lanes
  | .rough => (⟨25195984087420000000, 0⟩, ⟨25195984498660000000, 0⟩)
  | .score .first => (⟨0, 246145483545372925636⟩, ⟨0, 246145479527872888732⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 302351813983920000000⟩, ⟨0, 302351809049040000000⟩)
  | .residual .second => (⟨302351809049040000000, 0⟩, ⟨302351813983920000000, 0⟩)
  | .score .third => (⟨0, 366327844027656872434⟩, ⟨0, 366327837629795418988⟩)
  | .residual .third => (⟨366327837629795418988, 0⟩, ⟨366327844027656872434, 0⟩)
  | .score .fourth => (⟨245568145837717823668, 0⟩, ⟨245568150264272490406, 0⟩)
  | .residual .fourth => (⟨72421690024029880352, 0⟩, ⟨72421690994149877282, 0⟩)
  | .score .fifth => (⟨585082102547310573406, 0⟩, ⟨585082112560935431182, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0552_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0552 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0552_first hr
  · exact w150D6Samples0552_second hr
  · exact w150D6Samples0552_third hr
  · exact w150D6Samples0552_fourth hr
  · exact w150D6Samples0552_fifth hr

theorem w150D6Charge0552_checked :
    blockCheck w150D6Packet0552 w150D6Samples0552 MeshSide.shared 20000000 w150D6Charge0552 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0552_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0552 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0552 b :=
  blockPrices_sound w150D6Charge0552_checked w150D6Charge0552_columns hb

theorem w150D6Charge0552_peak :
    packetPeaks w150D6Packet0552 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0552_checked w150D6Charge0552_columns (by decide)

def w150D6Charge0553 : Component → Lanes × Lanes
  | .rough => (⟨47121065808420000000, 0⟩, ⟨47121067605280000000, 0⟩)
  | .score .first => (⟨0, 460336764038440518688⟩, ⟨0, 460336746484493635332⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 565452811263360000000⟩, ⟨0, 565452789701040000000⟩)
  | .residual .second => (⟨565452789701040000000, 0⟩, ⟨565452811263360000000, 0⟩)
  | .score .third => (⟨0, 306855982179389872462⟩, ⟨0, 306855970773151028838⟩)
  | .residual .third => (⟨306855970773151028838, 0⟩, ⟨306855982179389872462, 0⟩)
  | .score .fourth => (⟨81292976216844451458, 0⟩, ⟨81292979021944086826, 0⟩)
  | .residual .fourth => (⟨484159813484195548542, 0⟩, ⟨484159832241415913174, 0⟩)
  | .score .fifth => (⟨675021811007127601686, 0⟩, ⟨675021836420636225452, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0553_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0553 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0553_first hr
  · exact w150D6Samples0553_second hr
  · exact w150D6Samples0553_third hr
  · exact w150D6Samples0553_fourth hr
  · exact w150D6Samples0553_fifth hr

theorem w150D6Charge0553_checked :
    blockCheck w150D6Packet0553 w150D6Samples0553 MeshSide.shared 20000000 w150D6Charge0553 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0553_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0553 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0553 b :=
  blockPrices_sound w150D6Charge0553_checked w150D6Charge0553_columns hb

theorem w150D6Charge0553_peak :
    packetPeaks w150D6Packet0553 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0553_checked w150D6Charge0553_columns (by decide)

def w150D6Charge0554 : Component → Lanes × Lanes
  | .rough => (⟨209045309061040000000, 0⟩, ⟨209045337920540000000, 0⟩)
  | .score .first => (⟨0, 2042212948182031418684⟩, ⟨0, 2042212666246805479984⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2508544055046480000000⟩, ⟨0, 2508543708732480000000⟩)
  | .residual .second => (⟨2508543708732480000000, 0⟩, ⟨2508544055046480000000, 0⟩)
  | .score .third => (⟨124622172855960841064, 0⟩, ⟨124622190060525792514, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 1124199356558044383958⟩, ⟨0, 1124199201358068850808⟩)
  | .residual .fourth => (⟨3632742910090548850808, 0⟩, ⟨3632743411604524383958, 0⟩)
  | .score .fifth => (⟨1347837419926856494504, 0⟩, ⟨1347837606000938687954, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0554_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0554 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0554_first hr
  · exact w150D6Samples0554_second hr
  · exact w150D6Samples0554_third hr
  · exact w150D6Samples0554_fourth hr
  · exact w150D6Samples0554_fifth hr

theorem w150D6Charge0554_checked :
    blockCheck w150D6Packet0554 w150D6Samples0554 MeshSide.shared 20000000 w150D6Charge0554 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0554_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0554 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0554 b :=
  blockPrices_sound w150D6Charge0554_checked w150D6Charge0554_columns hb

theorem w150D6Charge0554_peak :
    packetPeaks w150D6Packet0554 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0554_checked w150D6Charge0554_columns (by decide)

def w150D6Charge0555 : Component → Lanes × Lanes
  | .rough => (⟨18814285755300000000, 0⟩, ⟨18814286250980000000, 0⟩)
  | .score .first => (⟨0, 183801176217378099908⟩, ⟨0, 183801171374963893380⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨7525714302120000000, 0⟩, ⟨7525714500392000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨353997926507413636350, 0⟩, ⟨353997935833820946910, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨41391439950231453180, 0⟩, ⟨41391441040727750588, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨703154926001417129520, 0⟩, ⟨703154944526692989232, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0555_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0555 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0555_first hr
  · exact w150D6Samples0555_second hr
  · exact w150D6Samples0555_third hr
  · exact w150D6Samples0555_fourth hr
  · exact w150D6Samples0555_fifth hr

theorem w150D6Charge0555_checked :
    blockCheck w150D6Packet0555 w150D6Samples0555 MeshSide.shared 20000000 w150D6Charge0555 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0555_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0555 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0555 b :=
  blockPrices_sound w150D6Charge0555_checked w150D6Charge0555_columns hb

theorem w150D6Charge0555_peak :
    packetPeaks w150D6Packet0555 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0555_checked w150D6Charge0555_columns (by decide)

def w150D6Charge0556 : Component → Lanes × Lanes
  | .rough => (⟨7339365700900000000, 0⟩, ⟨7339365736040000000, 0⟩)
  | .score .first => (⟨0, 71699985690576434984⟩, ⟨0, 71699985347285531140⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨2935746280360000000, 0⟩, ⟨2935746294416000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨138092950951716991550, 0⟩, ⟨138092951612889427180, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨16146608945599420540, 0⟩, ⟨16146609022907441624, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨274297478704972992560, 0⟩, ⟨274297480018276320736, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0556_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0556 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0556_first hr
  · exact w150D6Samples0556_second hr
  · exact w150D6Samples0556_third hr
  · exact w150D6Samples0556_fourth hr
  · exact w150D6Samples0556_fifth hr

theorem w150D6Charge0556_checked :
    blockCheck w150D6Packet0556 w150D6Samples0556 MeshSide.shared 20000000 w150D6Charge0556 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0556_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0556 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0556 b :=
  blockPrices_sound w150D6Charge0556_checked w150D6Charge0556_columns hb

theorem w150D6Charge0556_peak :
    packetPeaks w150D6Packet0556 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0556_checked w150D6Charge0556_columns (by decide)

def w150D6Charge0557 : Component → Lanes × Lanes
  | .rough => (⟨12387906328920000000, 0⟩, ⟨12387906936560000000, 0⟩)
  | .score .first => (⟨0, 121020369066221956976⟩, ⟨0, 121020363130044244632⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨4955162531568000000, 0⟩, ⟨4955162774624000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨233083158789081625140, 0⟩, ⟨233083170222058824520, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨27253401356367797352, 0⟩, ⟨27253402693176161936, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨462978901846988336928, 0⟩, ⟨462978924556596599104, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0557_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0557 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0557_first hr
  · exact w150D6Samples0557_second hr
  · exact w150D6Samples0557_third hr
  · exact w150D6Samples0557_fourth hr
  · exact w150D6Samples0557_fifth hr

theorem w150D6Charge0557_checked :
    blockCheck w150D6Packet0557 w150D6Samples0557 MeshSide.shared 20000000 w150D6Charge0557 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0557_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0557 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0557 b :=
  blockPrices_sound w150D6Charge0557_checked w150D6Charge0557_columns hb

theorem w150D6Charge0557_peak :
    packetPeaks w150D6Packet0557 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0557_checked w150D6Charge0557_columns (by decide)

def w150D6Charge0558 : Component → Lanes × Lanes
  | .rough => (⟨12330414268680000000, 0⟩, ⟨12330414330020000000, 0⟩)
  | .score .first => (⟨0, 120458710305167202692⟩, ⟨0, 120458709705922352328⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨331003540856000000, 138034865678880000000⟩, ⟨331003542712000000, 138034864998480000000⟩)
  | .residual .second => (⟨138034864998480000000, 0⟩, ⟨138034865678880000000, 0⟩)
  | .score .third => (⟨15569893092623487130, 152767486783172940436⟩, ⟨15569893179926848010, 152767486030153060306⟩)
  | .residual .third => (⟨152767486030153060306, 0⟩, ⟨152767486783172940436, 0⟩)
  | .score .fourth => (⟨255906936998731718500, 0⟩, ⟨255906938261379806964, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨460531608150374482858, 0⟩, ⟨460531610441390483444, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0558_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0558 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0558_first hr
  · exact w150D6Samples0558_second hr
  · exact w150D6Samples0558_third hr
  · exact w150D6Samples0558_fourth hr
  · exact w150D6Samples0558_fifth hr

theorem w150D6Charge0558_checked :
    blockCheck w150D6Packet0558 w150D6Samples0558 MeshSide.shared 20000000 w150D6Charge0558 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0558_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0558 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0558 b :=
  blockPrices_sound w150D6Charge0558_checked w150D6Charge0558_columns hb

theorem w150D6Charge0558_peak :
    packetPeaks w150D6Packet0558 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0558_checked w150D6Charge0558_columns (by decide)

def w150D6Charge0559 : Component → Lanes × Lanes
  | .rough => (⟨23062171504880000000, 0⟩, ⟨23062171581640000000, 0⟩)
  | .score .first => (⟨0, 225299764566494212744⟩, ⟨0, 225299763816607764848⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 276746058979680000000⟩, ⟨0, 276746058058560000000⟩)
  | .residual .second => (⟨276746058058560000000, 0⟩, ⟨276746058979680000000, 0⟩)
  | .score .third => (⟨0, 146267496793162984336⟩, ⟨0, 146267496306327084512⟩)
  | .residual .third => (⟨146267496306327084512, 0⟩, ⟨146267496793162984336, 0⟩)
  | .score .fourth => (⟨506342823325385768648, 0⟩, ⟨506342825010694331644, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨862511870510079276432, 0⟩, ⟨862511873380858863096, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0559_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0559 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0559_first hr
  · exact w150D6Samples0559_second hr
  · exact w150D6Samples0559_third hr
  · exact w150D6Samples0559_fourth hr
  · exact w150D6Samples0559_fifth hr

theorem w150D6Charge0559_checked :
    blockCheck w150D6Packet0559 w150D6Samples0559 MeshSide.shared 20000000 w150D6Charge0559 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0559_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0559 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0559 b :=
  blockPrices_sound w150D6Charge0559_checked w150D6Charge0559_columns hb

theorem w150D6Charge0559_peak :
    packetPeaks w150D6Packet0559 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0559_checked w150D6Charge0559_columns (by decide)

def w150D6Charge0560 : Component → Lanes × Lanes
  | .rough => (⟨9312779246320000000, 0⟩, ⟨9312779797820000000, 0⟩)
  | .score .first => (⟨0, 90978730623044148572⟩, ⟨0, 90978725235311266672⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 111753357573840000000⟩, ⟨0, 111753350955840000000⟩)
  | .residual .second => (⟨111753350955840000000, 0⟩, ⟨111753357573840000000, 0⟩)
  | .score .third => (⟨0, 123680922875335132898⟩, ⟨0, 123680915550988327048⟩)
  | .residual .third => (⟨123680915550988327048, 0⟩, ⟨123680922875335132898, 0⟩)
  | .score .fourth => (⟨205708960091357083328, 0⟩, ⟨205708972273380138928, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨347809007070211481256, 0⟩, ⟨347809027667356793706, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0560_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0560 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0560_first hr
  · exact w150D6Samples0560_second hr
  · exact w150D6Samples0560_third hr
  · exact w150D6Samples0560_fourth hr
  · exact w150D6Samples0560_fifth hr

theorem w150D6Charge0560_checked :
    blockCheck w150D6Packet0560 w150D6Samples0560 MeshSide.shared 20000000 w150D6Charge0560 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0560_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0560 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0560 b :=
  blockPrices_sound w150D6Charge0560_checked w150D6Charge0560_columns hb

theorem w150D6Charge0560_peak :
    packetPeaks w150D6Packet0560 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0560_checked w150D6Charge0560_columns (by decide)

def w150D6ChargePage035 : Component → Lanes × Lanes
  | .rough => (⟨92034498999110500000000, 0⟩, ⟨92034516601834800000000, 0⟩)
  | .score .first => (⟨0, 865380460656881990961168⟩, ⟨0, 865380295109004477406660⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨15747626654904000000, 1103941770408653280000000⟩, ⟨15747627112144000000, 1103941559189678880000000⟩)
  | .residual .second => (⟨1103941559189678880000000, 0⟩, ⟨1103941770408653280000000, 0⟩)
  | .score .third => (⟨7030979428242056160324, 499262659114961232503944⟩, ⟨7030983036541673714794, 499262564300066378716852⟩)
  | .residual .third => (⟨499262564300066378716852, 0⟩, ⟨499262659114961232503944, 0⟩)
  | .score .fourth => (⟨357614728774049300609114, 7892730091382230194234⟩, ⟨357614796581455591963218, 7892725189311782251112⟩)
  | .residual .fourth => (⟨754761409528408862587566, 0⟩, ⟨754761557851924286230388, 0⟩)
  | .score .fifth => (⟨509524578283473602041088, 0⟩, ⟨509524675079195139231134, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage035_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page035.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage035 b := by
  have h1 := w150D6Charge0545_price hb
  have h2 := w150D6Charge0546_price hb
  have h3 := w150D6Charge0547_price hb
  have h4 := w150D6Charge0548_price hb
  have h5 := w150D6Charge0549_price hb
  have h6 := w150D6Charge0550_price hb
  have h7 := w150D6Charge0551_price hb
  have h8 := w150D6Charge0552_price hb
  have h9 := w150D6Charge0553_price hb
  have h10 := w150D6Charge0554_price hb
  have h11 := w150D6Charge0555_price hb
  have h12 := w150D6Charge0556_price hb
  have h13 := w150D6Charge0557_price hb
  have h14 := w150D6Charge0558_price hb
  have h15 := w150D6Charge0559_price hb
  have h16 := w150D6Charge0560_price hb
  simp only [w150D6Page035, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage035_peak :
    packetPeaks (w150D6Page035.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page035, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0545_peak, w150D6Charge0546_peak, w150D6Charge0547_peak, w150D6Charge0548_peak, w150D6Charge0549_peak, w150D6Charge0550_peak, w150D6Charge0551_peak, w150D6Charge0552_peak, w150D6Charge0553_peak, w150D6Charge0554_peak, w150D6Charge0555_peak, w150D6Charge0556_peak, w150D6Charge0557_peak, w150D6Charge0558_peak, w150D6Charge0559_peak, w150D6Charge0560_peak]


end Goldbach.DS7.Finite
