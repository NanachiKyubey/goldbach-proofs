import Goldbach.DoubleSieve7Data150DegreeD6Page006
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0018
import Goldbach.DoubleSieve7Data150SamplesD6Part0019
import Goldbach.DoubleSieve7Data150SamplesD6Part0020

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0081 : Component → Lanes × Lanes
  | .rough => (⟨34313717041436360000000, 0⟩, ⟨34313721653952880000000, 0⟩)
  | .score .first => (⟨0, 295626084106132606637336⟩, ⟨0, 295626044367505289149492⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 411764659847434560000000⟩, ⟨0, 411764604497236320000000⟩)
  | .residual .second => (⟨411764604497236320000000, 0⟩, ⟨411764659847434560000000, 0⟩)
  | .score .third => (⟨0, 146757306631880886966776⟩, ⟨0, 146757286904481215871172⟩)
  | .residual .third => (⟨146757286904481215871172, 0⟩, ⟨146757306631880886966776, 0⟩)
  | .score .fourth => (⟨138398894354650336529672, 0⟩, ⟨138398912958498639809776, 0⟩)
  | .residual .fourth => (⟨273365710142585983470328, 0⟩, ⟨273365746888935920190224, 0⟩)
  | .score .fifth => (⟨153518571514220368841924, 0⟩, ⟨153518592150485055091192, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0081_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0081 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0081_first hr
  · exact w150D6Samples0081_second hr
  · exact w150D6Samples0081_third hr
  · exact w150D6Samples0081_fourth hr
  · exact w150D6Samples0081_fifth hr

theorem w150D6Charge0081_checked :
    blockCheck w150D6Packet0081 w150D6Samples0081 MeshSide.shared 20000000 w150D6Charge0081 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0081_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0081 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0081 b :=
  blockPrices_sound w150D6Charge0081_checked w150D6Charge0081_columns hb

theorem w150D6Charge0081_peak :
    packetPeaks w150D6Packet0081 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0081_checked w150D6Charge0081_columns (by decide)

def w150D6Charge0082 : Component → Lanes × Lanes
  | .rough => (⟨527668347353184040000000, 0⟩, ⟨527668760169912220000000, 0⟩)
  | .score .first => (⟨0, 4533894989401190925791194⟩, ⟨0, 4533891442350774612329308⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6332025122038946640000000⟩, ⟨0, 6332020168238208480000000⟩)
  | .residual .second => (⟨6332020168238208480000000, 0⟩, ⟨6332025122038946640000000, 0⟩)
  | .score .third => (⟨0, 2066028564746664471136024⟩, ⟨0, 2066026948408505375828368⟩)
  | .residual .third => (⟨2066026948408505375828368, 0⟩, ⟨2066028564746664471136024, 0⟩)
  | .score .fourth => (⟨2011006336627972052156720, 0⟩, ⟨2011007909921235520061960, 0⟩)
  | .residual .fourth => (⟨4321013831610236427843280, 0⟩, ⟨4321017212117711119938040, 0⟩)
  | .score .fifth => (⟨2205595542884430966318792, 0⟩, ⟨2205597268412862355273356, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0082_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0082 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0082_first hr
  · exact w150D6Samples0082_second hr
  · exact w150D6Samples0082_third hr
  · exact w150D6Samples0082_fourth hr
  · exact w150D6Samples0082_fifth hr

theorem w150D6Charge0082_checked :
    blockCheck w150D6Packet0082 w150D6Samples0082 MeshSide.shared 20000000 w150D6Charge0082 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0082_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0082 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0082 b :=
  blockPrices_sound w150D6Charge0082_checked w150D6Charge0082_columns hb

theorem w150D6Charge0082_peak :
    packetPeaks w150D6Packet0082 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0082_checked w150D6Charge0082_columns (by decide)

def w150D6Charge0083 : Component → Lanes × Lanes
  | .rough => (⟨261288910512427460000000, 0⟩, ⟨261289005054749480000000, 0⟩)
  | .score .first => (⟨0, 2245076836502288152322396⟩, ⟨0, 2245076024165093972386742⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3135468060656993760000000⟩, ⟨0, 3135466926149129520000000⟩)
  | .residual .second => (⟨3135466926149129520000000, 0⟩, ⟨3135468060656993760000000, 0⟩)
  | .score .third => (⟨0, 1042142338963596944972628⟩, ⟨0, 1042141961884750552919106⟩)
  | .residual .third => (⟨1042141961884750552919106, 0⟩, ⟨1042142338963596944972628, 0⟩)
  | .score .fourth => (⟨1045157444943192375749474, 0⟩, ⟨1045157823113132797771412, 0⟩)
  | .residual .fourth => (⟨2090309481205937144250526, 0⟩, ⟨2090310237543860962228588, 0⟩)
  | .score .fifth => (⟨1132200828733325745441242, 0⟩, ⟨1132201238398225535843396, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0083_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0083 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0083_first hr
  · exact w150D6Samples0083_second hr
  · exact w150D6Samples0083_third hr
  · exact w150D6Samples0083_fourth hr
  · exact w150D6Samples0083_fifth hr

theorem w150D6Charge0083_checked :
    blockCheck w150D6Packet0083 w150D6Samples0083 MeshSide.shared 20000000 w150D6Charge0083 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0083_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0083 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0083 b :=
  blockPrices_sound w150D6Charge0083_checked w150D6Charge0083_columns hb

theorem w150D6Charge0083_peak :
    packetPeaks w150D6Packet0083 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0083_checked w150D6Charge0083_columns (by decide)

def w150D6Charge0084 : Component → Lanes × Lanes
  | .rough => (⟨721820720841268840000000, 0⟩, ⟨721820912063196260000000, 0⟩)
  | .score .first => (⟨0, 6202110989846184427390502⟩, ⟨0, 6202109346807588938046268⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 8661850944758355120000000⟩, ⟨0, 8661848650095226080000000⟩)
  | .residual .second => (⟨8661848650095226080000000, 0⟩, ⟨8661850944758355120000000, 0⟩)
  | .score .third => (⟨0, 2773461368817637367111998⟩, ⟨0, 2773460634083273611538732⟩)
  | .residual .third => (⟨2773460634083273611538732, 0⟩, ⟨2773461368817637367111998, 0⟩)
  | .score .fourth => (⟨2614600020014220473171244, 0⟩, ⟨2614600712663850531983166, 0⟩)
  | .residual .fourth => (⟨6047248630081005606828756, 0⟩, ⟨6047250232094504588016834, 0⟩)
  | .score .fifth => (⟨2906513558827656360308396, 0⟩, ⟨2906514328809881508439294, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0084_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0084 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0084_first hr
  · exact w150D6Samples0084_second hr
  · exact w150D6Samples0084_third hr
  · exact w150D6Samples0084_fourth hr
  · exact w150D6Samples0084_fifth hr

theorem w150D6Charge0084_checked :
    blockCheck w150D6Packet0084 w150D6Samples0084 MeshSide.shared 20000000 w150D6Charge0084 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0084_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0084 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0084 b :=
  blockPrices_sound w150D6Charge0084_checked w150D6Charge0084_columns hb

theorem w150D6Charge0084_peak :
    packetPeaks w150D6Packet0084 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0084_checked w150D6Charge0084_columns (by decide)

def w150D6Charge0085 : Component → Lanes × Lanes
  | .rough => (⟨457693083087024460000000, 0⟩, ⟨457693161613523240000000, 0⟩)
  | .score .first => (⟨0, 3932642765235028226797148⟩, ⟨0, 3932642090510795472868642⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5492317939362278880000000⟩, ⟨0, 5492316997044293520000000⟩)
  | .residual .second => (⟨5492316997044293520000000, 0⟩, ⟨5492317939362278880000000, 0⟩)
  | .score .third => (⟨0, 1725153267091612914930696⟩, ⟨0, 1725152971106753875297884⟩)
  | .residual .third => (⟨1725152971106753875297884, 0⟩, ⟨1725153267091612914930696, 0⟩)
  | .score .fourth => (⟨1571416061424621176901292, 0⟩, ⟨1571416331032806203526248, 0⟩)
  | .residual .fourth => (⟨3920900935619672343098708, 0⟩, ⟨3920901608329472676473752, 0⟩)
  | .score .fifth => (⟨1772825641870782021217240, 0⟩, ⟨1772825946034851236676560, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0085_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0085 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0085_first hr
  · exact w150D6Samples0085_second hr
  · exact w150D6Samples0085_third hr
  · exact w150D6Samples0085_fourth hr
  · exact w150D6Samples0085_fifth hr

theorem w150D6Charge0085_checked :
    blockCheck w150D6Packet0085 w150D6Samples0085 MeshSide.shared 20000000 w150D6Charge0085 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0085_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0085 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0085 b :=
  blockPrices_sound w150D6Charge0085_checked w150D6Charge0085_columns hb

theorem w150D6Charge0085_peak :
    packetPeaks w150D6Packet0085 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0085_checked w150D6Charge0085_columns (by decide)

def w150D6Charge0086 : Component → Lanes × Lanes
  | .rough => (⟨3230038045481200000000, 0⟩, ⟨3230039773222380000000, 0⟩)
  | .score .first => (⟨0, 29020680916301191762314⟩, ⟨0, 29020665393202712788360⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 38760477278668560000000⟩, ⟨0, 38760456545774400000000⟩)
  | .residual .second => (⟨38760456545774400000000, 0⟩, ⟨38760477278668560000000, 0⟩)
  | .score .third => (⟨0, 13864339125087654987036⟩, ⟨0, 13864331709083109630640⟩)
  | .residual .third => (⟨13864331709083109630640, 0⟩, ⟨13864339125087654987036, 0⟩)
  | .score .fourth => (⟨11269266493723372207080, 0⟩, ⟨11269272521632491370242, 0⟩)
  | .residual .fourth => (⟨27491190052051027792920, 0⟩, ⟨27491204757036068629758, 0⟩)
  | .score .fifth => (⟨15124435443401453567120, 0⟩, ⟨15124443533433079161588, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0086_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0086 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0086_first hr
  · exact w150D6Samples0086_second hr
  · exact w150D6Samples0086_third hr
  · exact w150D6Samples0086_fourth hr
  · exact w150D6Samples0086_fifth hr

theorem w150D6Charge0086_checked :
    blockCheck w150D6Packet0086 w150D6Samples0086 MeshSide.shared 20000000 w150D6Charge0086 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0086_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0086 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0086 b :=
  blockPrices_sound w150D6Charge0086_checked w150D6Charge0086_columns hb

theorem w150D6Charge0086_peak :
    packetPeaks w150D6Packet0086 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0086_checked w150D6Charge0086_columns (by decide)

def w150D6Charge0087 : Component → Lanes × Lanes
  | .rough => (⟨32909819757745540000000, 0⟩, ⟨32909865245894920000000, 0⟩)
  | .score .first => (⟨0, 295682643358531989898876⟩, ⟨0, 295682234664781660918462⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 394918382950739040000000⟩, ⟨0, 394917837092946480000000⟩)
  | .residual .second => (⟨394917837092946480000000, 0⟩, ⟨394918382950739040000000, 0⟩)
  | .score .third => (⟨0, 138854465163723026554676⟩, ⟨0, 138854273238517430785562⟩)
  | .residual .third => (⟨138854273238517430785562, 0⟩, ⟨138854465163723026554676, 0⟩)
  | .score .fourth => (⟨108602635569298586218780, 0⟩, ⟨108602785680509957264440, 0⟩)
  | .residual .fourth => (⟨286315201523647893781220, 0⟩, ⟨286315597270229082735560, 0⟩)
  | .score .fifth => (⟨149054652126538806261238, 0⟩, ⟨149054858150769009471724, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0087_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0087 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0087_first hr
  · exact w150D6Samples0087_second hr
  · exact w150D6Samples0087_third hr
  · exact w150D6Samples0087_fourth hr
  · exact w150D6Samples0087_fifth hr

theorem w150D6Charge0087_checked :
    blockCheck w150D6Packet0087 w150D6Samples0087 MeshSide.shared 20000000 w150D6Charge0087 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0087_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0087 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0087 b :=
  blockPrices_sound w150D6Charge0087_checked w150D6Charge0087_columns hb

theorem w150D6Charge0087_peak :
    packetPeaks w150D6Packet0087 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0087_checked w150D6Charge0087_columns (by decide)

def w150D6Charge0088 : Component → Lanes × Lanes
  | .rough => (⟨756201293958428920000000, 0⟩, ⟨756201728816616520000000, 0⟩)
  | .score .first => (⟨0, 6794185403620867762907356⟩, ⟨0, 6794181496585167830739076⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9074420745799398240000000⟩, ⟨0, 9074415527501147040000000⟩)
  | .residual .second => (⟨9074415527501147040000000, 0⟩, ⟨9074420745799398240000000, 0⟩)
  | .score .third => (⟨0, 3135332150027536643976768⟩, ⟨0, 3135330347036609317460928⟩)
  | .residual .third => (⟨3135330347036609317460928, 0⟩, ⟨3135332150027536643976768, 0⟩)
  | .score .fourth => (⟨2352631532877488860575452, 0⟩, ⟨2352632885772667236131012, 0⟩)
  | .residual .fourth => (⟨6721783994623658179424548, 0⟩, ⟨6721787860026731003868988, 0⟩)
  | .score .fifth => (⟨3309089070440306781212256, 0⟩, ⟨3309090973352252681355936, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0088_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0088 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0088_first hr
  · exact w150D6Samples0088_second hr
  · exact w150D6Samples0088_third hr
  · exact w150D6Samples0088_fourth hr
  · exact w150D6Samples0088_fifth hr

theorem w150D6Charge0088_checked :
    blockCheck w150D6Packet0088 w150D6Samples0088 MeshSide.shared 20000000 w150D6Charge0088 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0088_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0088 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0088 b :=
  blockPrices_sound w150D6Charge0088_checked w150D6Charge0088_columns hb

theorem w150D6Charge0088_peak :
    packetPeaks w150D6Packet0088 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0088_checked w150D6Charge0088_columns (by decide)

def w150D6Charge0089 : Component → Lanes × Lanes
  | .rough => (⟨17208773964294480000000, 0⟩, ⟨17208776465783760000000, 0⟩)
  | .score .first => (⟨0, 154614322372643025506328⟩, ⟨0, 154614299897711660185944⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 206505317589405120000000⟩, ⟨0, 206505287571533760000000⟩)
  | .residual .second => (⟨206505287571533760000000, 0⟩, ⟨206505317589405120000000, 0⟩)
  | .score .third => (⟨0, 72607877134244082358728⟩, ⟨0, 72607866579872209611144⟩)
  | .residual .third => (⟨72607866579872209611144, 0⟩, ⟨72607877134244082358728, 0⟩)
  | .score .fourth => (⟨56789074543589534061360, 0⟩, ⟨56789082798521668486320, 0⟩)
  | .residual .fourth => (⟨149716213027944225938640, 0⟩, ⟨149716234790883451513680, 0⟩)
  | .score .fifth => (⟨77941715744840905110456, 0⟩, ⟨77941727074547879300472, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0089_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0089 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0089_first hr
  · exact w150D6Samples0089_second hr
  · exact w150D6Samples0089_third hr
  · exact w150D6Samples0089_fourth hr
  · exact w150D6Samples0089_fifth hr

theorem w150D6Charge0089_checked :
    blockCheck w150D6Packet0089 w150D6Samples0089 MeshSide.shared 20000000 w150D6Charge0089 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0089_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0089 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0089 b :=
  blockPrices_sound w150D6Charge0089_checked w150D6Charge0089_columns hb

theorem w150D6Charge0089_peak :
    packetPeaks w150D6Packet0089 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0089_checked w150D6Charge0089_columns (by decide)

def w150D6Charge0090 : Component → Lanes × Lanes
  | .rough => (⟨450022555279441960000000, 0⟩, ⟨450022781383313460000000, 0⟩)
  | .score .first => (⟨0, 4043283817078980193979238⟩, ⟨0, 4043281785621546406487788⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5400273376599761520000000⟩, ⟨0, 5400270663353303520000000⟩)
  | .residual .second => (⟨5400270663353303520000000, 0⟩, ⟨5400273376599761520000000, 0⟩)
  | .score .third => (⟨0, 1832979465430918462626990⟩, ⟨0, 1832978544491422377599740⟩)
  | .residual .third => (⟨1832978544491422377599740, 0⟩, ⟨1832979465430918462626990, 0⟩)
  | .score .fourth => (⟨1315069051696199455217232, 0⟩, ⟨1315069712423534985565032, 0⟩)
  | .residual .fourth => (⟨4085201611657104064782768, 0⟩, ⟨4085203664176226534434968, 0⟩)
  | .score .fifth => (⟨1900305248928135962686244, 0⟩, ⟨1900306203694444392762594, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0090_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0090 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0090_first hr
  · exact w150D6Samples0090_second hr
  · exact w150D6Samples0090_third hr
  · exact w150D6Samples0090_fourth hr
  · exact w150D6Samples0090_fifth hr

theorem w150D6Charge0090_checked :
    blockCheck w150D6Packet0090 w150D6Samples0090 MeshSide.shared 20000000 w150D6Charge0090 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0090_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0090 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0090 b :=
  blockPrices_sound w150D6Charge0090_checked w150D6Charge0090_columns hb

theorem w150D6Charge0090_peak :
    packetPeaks w150D6Packet0090 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0090_checked w150D6Charge0090_columns (by decide)

def w150D6Charge0091 : Component → Lanes × Lanes
  | .rough => (⟨233435327444525620000000, 0⟩, ⟨233435395279903540000000, 0⟩)
  | .score .first => (⟨0, 2097328391170345527525862⟩, ⟨0, 2097327781695232009322086⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2801224743358842480000000⟩, ⟨0, 2801223929334307440000000⟩)
  | .residual .second => (⟨2801223929334307440000000, 0⟩, ⟨2801224743358842480000000, 0⟩)
  | .score .third => (⟨0, 933742654922432447556284⟩, ⟨0, 933742383580608724817852⟩)
  | .residual .third => (⟨933742383580608724817852, 0⟩, ⟨933742654922432447556284, 0⟩)
  | .score .fourth => (⟨638058187947817891528486, 0⟩, ⟨638058373364990125994662, 0⟩)
  | .residual .fourth => (⟨2163165741386489548471514, 0⟩, ⟨2163166369993852354005338, 0⟩)
  | .score .fifth => (⟨949951292351177783578420, 0⟩, ⟨949951568403245941721140, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0091_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0091 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0091_first hr
  · exact w150D6Samples0091_second hr
  · exact w150D6Samples0091_third hr
  · exact w150D6Samples0091_fourth hr
  · exact w150D6Samples0091_fifth hr

theorem w150D6Charge0091_checked :
    blockCheck w150D6Packet0091 w150D6Samples0091 MeshSide.shared 20000000 w150D6Charge0091 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0091_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0091 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0091 b :=
  blockPrices_sound w150D6Charge0091_checked w150D6Charge0091_columns hb

theorem w150D6Charge0091_peak :
    packetPeaks w150D6Packet0091 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0091_checked w150D6Charge0091_columns (by decide)

def w150D6Charge0092 : Component → Lanes × Lanes
  | .rough => (⟨154144988006460000000, 0⟩, ⟨154145057239280000000, 0⟩)
  | .score .first => (⟨0, 1445407087874101607912⟩, ⟨0, 1445406438682940154234⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1849740686871360000000⟩, ⟨0, 1849739856077520000000⟩)
  | .residual .second => (⟨1849739856077520000000, 0⟩, ⟨1849740686871360000000, 0⟩)
  | .score .third => (⟨0, 697210641300922717392⟩, ⟨0, 697210328155242305844⟩)
  | .residual .third => (⟨697210328155242305844, 0⟩, ⟨697210641300922717392, 0⟩)
  | .score .fourth => (⟨429894340471264268160, 0⟩, ⟨429894533554399034880, 0⟩)
  | .residual .fourth => (⟨1419845515606255731840, 0⟩, ⟨1419846153316960965120, 0⟩)
  | .score .fifth => (⟨751993179431759778216, 0⟩, ⟨751993517182659798688, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0092_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0092 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0092_first hr
  · exact w150D6Samples0092_second hr
  · exact w150D6Samples0092_third hr
  · exact w150D6Samples0092_fourth hr
  · exact w150D6Samples0092_fifth hr

theorem w150D6Charge0092_checked :
    blockCheck w150D6Packet0092 w150D6Samples0092 MeshSide.shared 20000000 w150D6Charge0092 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0092_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0092 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0092 b :=
  blockPrices_sound w150D6Charge0092_checked w150D6Charge0092_columns hb

theorem w150D6Charge0092_peak :
    packetPeaks w150D6Packet0092 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0092_checked w150D6Charge0092_columns (by decide)

def w150D6Charge0093 : Component → Lanes × Lanes
  | .rough => (⟨3191538579421480000000, 0⟩, ⟨3191543416020200000000, 0⟩)
  | .score .first => (⟨0, 29926872501741120343580⟩, ⟨0, 29926827149303641671292⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 38298520992242400000000⟩, ⟨0, 38298462953057760000000⟩)
  | .residual .second => (⟨38298462953057760000000, 0⟩, ⟨38298520992242400000000, 0⟩)
  | .score .third => (⟨0, 14202382563235262090900⟩, ⟨0, 14202361040349193396660⟩)
  | .residual .third => (⟨14202361040349193396660, 0⟩, ⟨14202382563235262090900, 0⟩)
  | .score .fourth => (⟨8298022966419761892508, 0⟩, ⟨8298035541610773743420, 0⟩)
  | .residual .fourth => (⟨30000439986637998107492, 0⟩, ⟨30000485450631626256580, 0⟩)
  | .score .fifth => (⟨15080759267255344956916, 0⟩, ⟨15080782121304936880340, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0093_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0093 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0093_first hr
  · exact w150D6Samples0093_second hr
  · exact w150D6Samples0093_third hr
  · exact w150D6Samples0093_fourth hr
  · exact w150D6Samples0093_fifth hr

theorem w150D6Charge0093_checked :
    blockCheck w150D6Packet0093 w150D6Samples0093 MeshSide.shared 20000000 w150D6Charge0093 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0093_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0093 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0093 b :=
  blockPrices_sound w150D6Charge0093_checked w150D6Charge0093_columns hb

theorem w150D6Charge0093_peak :
    packetPeaks w150D6Packet0093 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0093_checked w150D6Charge0093_columns (by decide)

def w150D6Charge0094 : Component → Lanes × Lanes
  | .rough => (⟨33650322172167780000000, 0⟩, ⟨33650344703771380000000, 0⟩)
  | .score .first => (⟨0, 315536856097411088343502⟩, ⟨0, 315536644820188659763062⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 403804136445256560000000⟩, ⟨0, 403803866066013360000000⟩)
  | .residual .second => (⟨403803866066013360000000, 0⟩, ⟨403804136445256560000000, 0⟩)
  | .score .third => (⟨0, 147285122483450777212088⟩, ⟨0, 147285023864253108112728⟩)
  | .residual .third => (⟨147285023864253108112728, 0⟩, ⟨147285122483450777212088, 0⟩)
  | .score .fourth => (⟨81134904225177267811596, 0⟩, ⟨81134958551536782957116, 0⟩)
  | .residual .fourth => (⟨322668961840836092188404, 0⟩, ⟨322669177893719777042884, 0⟩)
  | .score .fifth => (⟨153848727835931901041964, 0⟩, ⟨153848830850058548263644, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0094_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0094 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0094_first hr
  · exact w150D6Samples0094_second hr
  · exact w150D6Samples0094_third hr
  · exact w150D6Samples0094_fourth hr
  · exact w150D6Samples0094_fifth hr

theorem w150D6Charge0094_checked :
    blockCheck w150D6Packet0094 w150D6Samples0094 MeshSide.shared 20000000 w150D6Charge0094 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0094_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0094 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0094 b :=
  blockPrices_sound w150D6Charge0094_checked w150D6Charge0094_columns hb

theorem w150D6Charge0094_peak :
    packetPeaks w150D6Packet0094 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0094_checked w150D6Charge0094_columns (by decide)

def w150D6Charge0095 : Component → Lanes × Lanes
  | .rough => (⟨1903730627742060000000, 0⟩, ⟨1903731013936060000000, 0⟩)
  | .score .first => (⟨0, 17851148458672329830074⟩, ⟨0, 17851144837359036417474⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 22844772167232720000000⟩, ⟨0, 22844767532904720000000⟩)
  | .residual .second => (⟨22844767532904720000000, 0⟩, ⟨22844772167232720000000, 0⟩)
  | .score .third => (⟨0, 8471611578805029712270⟩, ⟨0, 8471609860239991839270⟩)
  | .residual .third => (⟨8471609860239991839270, 0⟩, ⟨8471611578805029712270, 0⟩)
  | .score .fourth => (⟨4949713148616812968626, 0⟩, ⟨4949714152723954946026, 0⟩)
  | .residual .fourth => (⟨17895054384287907031374, 0⟩, ⟨17895058014508765053974, 0⟩)
  | .score .fifth => (⟨8995568310467681335302, 0⟩, ⟨8995570135323812485102, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0095_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0095 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0095_first hr
  · exact w150D6Samples0095_second hr
  · exact w150D6Samples0095_third hr
  · exact w150D6Samples0095_fourth hr
  · exact w150D6Samples0095_fifth hr

theorem w150D6Charge0095_checked :
    blockCheck w150D6Packet0095 w150D6Samples0095 MeshSide.shared 20000000 w150D6Charge0095 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0095_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0095 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0095 b :=
  blockPrices_sound w150D6Charge0095_checked w150D6Charge0095_columns hb

theorem w150D6Charge0095_peak :
    packetPeaks w150D6Packet0095 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0095_checked w150D6Charge0095_columns (by decide)

def w150D6Charge0096 : Component → Lanes × Lanes
  | .rough => (⟨407793615868999120000000, 0⟩, ⟨407793728472310140000000, 0⟩)
  | .score .first => (⟨0, 3823852389957029329218906⟩, ⟨0, 3823851334083900593403448⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4893524741667721680000000⟩, ⟨0, 4893523390427989440000000⟩)
  | .residual .second => (⟨4893523390427989440000000, 0⟩, ⟨4893524741667721680000000, 0⟩)
  | .score .third => (⟨0, 1755083323741161926656098⟩, ⟨0, 1755082839113322970911384⟩)
  | .residual .third => (⟨1755082839113322970911384, 0⟩, ⟨1755083323741161926656098, 0⟩)
  | .score .fourth => (⟨906210921537034806138216, 0⟩, ⟨906211171767411831795102, 0⟩)
  | .residual .fourth => (⟨3987312468890954633861784, 0⟩, ⟨3987313569900309848204898, 0⟩)
  | .score .fifth => (⟨1801932290231156108612408, 0⟩, ⟨1801932787795448971552026, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0096_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0096 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0096_first hr
  · exact w150D6Samples0096_second hr
  · exact w150D6Samples0096_third hr
  · exact w150D6Samples0096_fourth hr
  · exact w150D6Samples0096_fifth hr

theorem w150D6Charge0096_checked :
    blockCheck w150D6Packet0096 w150D6Samples0096 MeshSide.shared 20000000 w150D6Charge0096 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0096_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0096 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0096 b :=
  blockPrices_sound w150D6Charge0096_checked w150D6Charge0096_columns hb

theorem w150D6Charge0096_peak :
    packetPeaks w150D6Packet0096 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0096_checked w150D6Charge0096_columns (by decide)

def w150D6ChargePage006 : Component → Lanes × Lanes
  | .rough => (⟨3942485939521595780000000, 0⟩, ⟨3942487640183345720000000, 0⟩)
  | .score .first => (⟨0, 34812079597711221999862524⟩, ⟨0, 34812064569388835436631678⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 47309851682200148640000000⟩, ⟨0, 47309831274259149360000000⟩)
  | .residual .second => (⟨47309831274259149360000000, 0⟩, ⟨47309851682200148640000000, 0⟩)
  | .score .third => (⟨0, 15806663449063288821567352⟩, ⟨0, 15806656593230198307927014⟩)
  | .residual .third => (⟨15806656593230198307927014, 0⟩, ⟨15806663449063288821567352, 0⟩)
  | .score .fourth => (⟨12864021962710494027395898, 0⟩, ⟨12864027576798217900440814, 0⟩)
  | .residual .fourth => (⟨34445809311548655332604102, 0⟩, ⟨34445824105401930739559186, 0⟩)
  | .score .fifth => (⟨16552729897689059950268134, 0⟩, ⟨16552737112434317604077052, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage006_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page006.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage006 b := by
  have h1 := w150D6Charge0081_price hb
  have h2 := w150D6Charge0082_price hb
  have h3 := w150D6Charge0083_price hb
  have h4 := w150D6Charge0084_price hb
  have h5 := w150D6Charge0085_price hb
  have h6 := w150D6Charge0086_price hb
  have h7 := w150D6Charge0087_price hb
  have h8 := w150D6Charge0088_price hb
  have h9 := w150D6Charge0089_price hb
  have h10 := w150D6Charge0090_price hb
  have h11 := w150D6Charge0091_price hb
  have h12 := w150D6Charge0092_price hb
  have h13 := w150D6Charge0093_price hb
  have h14 := w150D6Charge0094_price hb
  have h15 := w150D6Charge0095_price hb
  have h16 := w150D6Charge0096_price hb
  simp only [w150D6Page006, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage006_peak :
    packetPeaks (w150D6Page006.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page006, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0081_peak, w150D6Charge0082_peak, w150D6Charge0083_peak, w150D6Charge0084_peak, w150D6Charge0085_peak, w150D6Charge0086_peak, w150D6Charge0087_peak, w150D6Charge0088_peak, w150D6Charge0089_peak, w150D6Charge0090_peak, w150D6Charge0091_peak, w150D6Charge0092_peak, w150D6Charge0093_peak, w150D6Charge0094_peak, w150D6Charge0095_peak, w150D6Charge0096_peak]


end Goldbach.DS7.Finite
