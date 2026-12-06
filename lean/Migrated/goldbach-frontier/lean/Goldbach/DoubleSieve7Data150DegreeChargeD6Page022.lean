import Goldbach.DoubleSieve7Data150DegreeD6Page022
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0078
import Goldbach.DoubleSieve7Data150SamplesD6Part0079
import Goldbach.DoubleSieve7Data150SamplesD6Part0080

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0337 : Component → Lanes × Lanes
  | .rough => (⟨64824135528424380000000, 0⟩, ⟨64824171160442140000000, 0⟩)
  | .score .first => (⟨0, 582420538209114543842586⟩, ⟨0, 582420218068978700193162⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 777890053925305680000000⟩, ⟨0, 777889626341092560000000⟩)
  | .residual .second => (⟨777889626341092560000000, 0⟩, ⟨777890053925305680000000, 0⟩)
  | .score .third => (⟨0, 281237462557758769357240⟩, ⟨0, 281237307969461206201080⟩)
  | .residual .third => (⟨281237307969461206201080, 0⟩, ⟨281237462557758769357240, 0⟩)
  | .score .fourth => (⟨238409168460270729973920, 0⟩, ⟨238409299507135535417760, 0⟩)
  | .residual .fourth => (⟨539480457880821830026080, 0⟩, ⟨539480754418170144582240, 0⟩)
  | .score .fifth => (⟨314527029704592733881900, 0⟩, ⟨314527202591321065490700, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0337_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0337 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0337_first hr
  · exact w150D6Samples0337_second hr
  · exact w150D6Samples0337_third hr
  · exact w150D6Samples0337_fourth hr
  · exact w150D6Samples0337_fifth hr

theorem w150D6Charge0337_checked :
    blockCheck w150D6Packet0337 w150D6Samples0337 MeshSide.shared 20000000 w150D6Charge0337 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0337_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0337 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0337 b :=
  blockPrices_sound w150D6Charge0337_checked w150D6Charge0337_columns hb

theorem w150D6Charge0337_peak :
    packetPeaks w150D6Packet0337 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0337_checked w150D6Charge0337_columns (by decide)

def w150D6Charge0338 : Component → Lanes × Lanes
  | .rough => (⟨159229141817362800000000, 0⟩, ⟨159229341753729500000000, 0⟩)
  | .score .first => (⟨0, 1430615112584458964917050⟩, ⟨0, 1430613316232199978399720⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1910752101044754000000000⟩, ⟨0, 1910749701808353600000000⟩)
  | .residual .second => (⟨1910749701808353600000000, 0⟩, ⟨1910752101044754000000000, 0⟩)
  | .score .third => (⟨0, 697547712623050070514150⟩, ⟨0, 697546836747073157598360⟩)
  | .residual .third => (⟨697546836747073157598360, 0⟩, ⟨697547712623050070514150, 0⟩)
  | .score .fourth => (⟨636917554490130467649360, 0⟩, ⟨636918354236836873122900, 0⟩)
  | .residual .fourth => (⟨1273832147318223132350640, 0⟩, ⟨1273833746807917126877100, 0⟩)
  | .score .fifth => (⟨790854524704223034156000, 0⟩, ⟨790855517742171068715000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0338_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0338 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0338_first hr
  · exact w150D6Samples0338_second hr
  · exact w150D6Samples0338_third hr
  · exact w150D6Samples0338_fourth hr
  · exact w150D6Samples0338_fifth hr

theorem w150D6Charge0338_checked :
    blockCheck w150D6Packet0338 w150D6Samples0338 MeshSide.shared 20000000 w150D6Charge0338 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0338_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0338 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0338 b :=
  blockPrices_sound w150D6Charge0338_checked w150D6Charge0338_columns hb

theorem w150D6Charge0338_peak :
    packetPeaks w150D6Packet0338 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0338_checked w150D6Charge0338_columns (by decide)

def w150D6Charge0339 : Component → Lanes × Lanes
  | .rough => (⟨10268243774505480000000, 0⟩, ⟨10268246210540460000000, 0⟩)
  | .score .first => (⟨0, 92256289241321406671154⟩, ⟨0, 92256267354473048267052⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 123218954526485520000000⟩, ⟨0, 123218925294065760000000⟩)
  | .residual .second => (⟨123218925294065760000000, 0⟩, ⟨123218954526485520000000, 0⟩)
  | .score .third => (⟨0, 44114011183856944714818⟩, ⟨0, 44114000718265046297484⟩)
  | .residual .third => (⟨44114000718265046297484, 0⟩, ⟨44114011183856944714818, 0⟩)
  | .score .fourth => (⟨34455726562818402578664, 0⟩, ⟨34455734737084324930428, 0⟩)
  | .residual .fourth => (⟨88763198731247357421336, 0⟩, ⟨88763219789401195069572, 0⟩)
  | .score .fifth => (⟨48643135138338340075200, 0⟩, ⟨48643146678420688730400, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0339_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0339 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0339_first hr
  · exact w150D6Samples0339_second hr
  · exact w150D6Samples0339_third hr
  · exact w150D6Samples0339_fourth hr
  · exact w150D6Samples0339_fifth hr

theorem w150D6Charge0339_checked :
    blockCheck w150D6Packet0339 w150D6Samples0339 MeshSide.shared 20000000 w150D6Charge0339 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0339_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0339 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0339 b :=
  blockPrices_sound w150D6Charge0339_checked w150D6Charge0339_columns hb

theorem w150D6Charge0339_peak :
    packetPeaks w150D6Packet0339 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0339_checked w150D6Charge0339_columns (by decide)

def w150D6Charge0340 : Component → Lanes × Lanes
  | .rough => (⟨365388868779640000000, 0⟩, ⟨365388930595240000000, 0⟩)
  | .score .first => (⟨0, 3282880657065712149276⟩, ⟨0, 3282880101676042258836⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4384667167142880000000⟩, ⟨0, 4384666425355680000000⟩)
  | .residual .second => (⟨4384666425355680000000, 0⟩, ⟨4384667167142880000000, 0⟩)
  | .score .third => (⟨0, 1554309921645920031144⟩, ⟨0, 1554309658691592881784⟩)
  | .residual .third => (⟨1554309658691592881784, 0⟩, ⟨1554309921645920031144, 0⟩)
  | .score .fourth => (⟨1108348525068485685744, 0⟩, ⟨1108348712576193063504, 0⟩)
  | .residual .fourth => (⟨3276317900287194314256, 0⟩, ⟨3276318454566686936496, 0⟩)
  | .score .fifth => (⟨1689000911212166409000, 0⟩, ⟨1689001196953232019000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0340_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0340 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0340_first hr
  · exact w150D6Samples0340_second hr
  · exact w150D6Samples0340_third hr
  · exact w150D6Samples0340_fourth hr
  · exact w150D6Samples0340_fifth hr

theorem w150D6Charge0340_checked :
    blockCheck w150D6Packet0340 w150D6Samples0340 MeshSide.shared 20000000 w150D6Charge0340 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0340_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0340 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0340 b :=
  blockPrices_sound w150D6Charge0340_checked w150D6Charge0340_columns hb

theorem w150D6Charge0340_peak :
    packetPeaks w150D6Packet0340 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0340_checked w150D6Charge0340_columns (by decide)

def w150D6Charge0341 : Component → Lanes × Lanes
  | .rough => (⟨8941718897483040000000, 0⟩, ⟨8941728123671040000000, 0⟩)
  | .score .first => (⟨0, 82676633707024412965632⟩, ⟨0, 82676548400229659405232⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 107300737484052480000000⟩, ⟨0, 107300626769796480000000⟩)
  | .residual .second => (⟨107300626769796480000000, 0⟩, ⟨107300737484052480000000, 0⟩)
  | .score .third => (⟨0, 40340990030078402447616⟩, ⟨0, 40340948405735436982416⟩)
  | .residual .third => (⟨40340948405735436982416, 0⟩, ⟨40340990030078402447616, 0⟩)
  | .score .fourth => (⟨28315498912077420977616, 0⟩, ⟨28315528128396930882816, 0⟩)
  | .residual .fourth => (⟨78985127857719059022384, 0⟩, ⟨78985209355655549117184, 0⟩)
  | .score .fifth => (⟨45752910355858700717856, 0⟩, ⟨45752957564338113901056, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0341_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0341 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0341_first hr
  · exact w150D6Samples0341_second hr
  · exact w150D6Samples0341_third hr
  · exact w150D6Samples0341_fourth hr
  · exact w150D6Samples0341_fifth hr

theorem w150D6Charge0341_checked :
    blockCheck w150D6Packet0341 w150D6Samples0341 MeshSide.shared 20000000 w150D6Charge0341 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0341_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0341 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0341 b :=
  blockPrices_sound w150D6Charge0341_checked w150D6Charge0341_columns hb

theorem w150D6Charge0341_peak :
    packetPeaks w150D6Packet0341 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0341_checked w150D6Charge0341_columns (by decide)

def w150D6Charge0342 : Component → Lanes × Lanes
  | .rough => (⟨27453163025782060000000, 0⟩, ⟨27453191472233180000000, 0⟩)
  | .score .first => (⟨0, 253836554192478036792394⟩, ⟨0, 253836291172087908060098⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 329438297666798160000000⟩, ⟨0, 329437956309384720000000⟩)
  | .residual .second => (⟨329437956309384720000000, 0⟩, ⟨329438297666798160000000, 0⟩)
  | .score .third => (⟨0, 122694769680044350663936⟩, ⟨0, 122694642546163690080512⟩)
  | .residual .third => (⟨122694642546163690080512, 0⟩, ⟨122694769680044350663936, 0⟩)
  | .score .fourth => (⟨78089168785899898614442, 0⟩, ⟨78089249700427699414226, 0⟩)
  | .residual .fourth => (⟨251348787523484821385558, 0⟩, ⟨251349047966370460585774, 0⟩)
  | .score .fifth => (⟨137321446218465744766384, 0⟩, ⟨137321588508365233315952, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0342_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0342 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0342_first hr
  · exact w150D6Samples0342_second hr
  · exact w150D6Samples0342_third hr
  · exact w150D6Samples0342_fourth hr
  · exact w150D6Samples0342_fifth hr

theorem w150D6Charge0342_checked :
    blockCheck w150D6Packet0342 w150D6Samples0342 MeshSide.shared 20000000 w150D6Charge0342 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0342_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0342 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0342 b :=
  blockPrices_sound w150D6Charge0342_checked w150D6Charge0342_columns hb

theorem w150D6Charge0342_peak :
    packetPeaks w150D6Packet0342 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0342_checked w150D6Charge0342_columns (by decide)

def w150D6Charge0343 : Component → Lanes × Lanes
  | .rough => (⟨7988802584987000000000, 0⟩, ⟨7988807247152460000000, 0⟩)
  | .score .first => (⟨0, 73865776435358869394418⟩, ⟨0, 73865733328239005442100⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 95865686965829520000000⟩, ⟨0, 95865631019844000000000⟩)
  | .residual .second => (⟨95865631019844000000000, 0⟩, ⟨95865686965829520000000, 0⟩)
  | .score .third => (⟨0, 36041846615359226130534⟩, ⟨0, 36041825581799746442300⟩)
  | .residual .third => (⟨36041825581799746442300, 0⟩, ⟨36041846615359226130534, 0⟩)
  | .score .fourth => (⟨25297924649328279752300, 0⟩, ⟨25297939412881297250334, 0⟩)
  | .residual .fourth => (⟨70567706370515720247700, 0⟩, ⟨70567747552948222749666, 0⟩)
  | .score .fifth => (⟨40877036363159250711800, 0⟩, ⟨40877060218487381816844, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0343_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0343 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0343_first hr
  · exact w150D6Samples0343_second hr
  · exact w150D6Samples0343_third hr
  · exact w150D6Samples0343_fourth hr
  · exact w150D6Samples0343_fifth hr

theorem w150D6Charge0343_checked :
    blockCheck w150D6Packet0343 w150D6Samples0343 MeshSide.shared 20000000 w150D6Charge0343 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0343_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0343 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0343 b :=
  blockPrices_sound w150D6Charge0343_checked w150D6Charge0343_columns hb

theorem w150D6Charge0343_peak :
    packetPeaks w150D6Packet0343 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0343_checked w150D6Charge0343_columns (by decide)

def w150D6Charge0344 : Component → Lanes × Lanes
  | .rough => (⟨1058068361686340000000, 0⟩, ⟨1058069712462940000000, 0⟩)
  | .score .first => (⟨0, 9783080053867826123402⟩, ⟨0, 9783067564373554587622⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 12696836549555280000000⟩, ⟨0, 12696820340236080000000⟩)
  | .residual .second => (⟨12696820340236080000000, 0⟩, ⟨12696836549555280000000, 0⟩)
  | .score .third => (⟨0, 4683997907019281816850⟩, ⟨0, 4683991927229204920350⟩)
  | .residual .third => (⟨4683991927229204920350, 0⟩, ⟨4683997907019281816850, 0⟩)
  | .score .fourth => (⟨2668690176793594808690, 0⟩, ⟨2668693583760832461790, 0⟩)
  | .residual .fourth => (⟨10028130163442485191310, 0⟩, ⟨10028142965794447538210, 0⟩)
  | .score .fifth => (⟨5171056662630888389276, 0⟩, ⟨5171063264229225592516, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0344_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0344 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0344_first hr
  · exact w150D6Samples0344_second hr
  · exact w150D6Samples0344_third hr
  · exact w150D6Samples0344_fourth hr
  · exact w150D6Samples0344_fifth hr

theorem w150D6Charge0344_checked :
    blockCheck w150D6Packet0344 w150D6Samples0344 MeshSide.shared 20000000 w150D6Charge0344 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0344_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0344 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0344 b :=
  blockPrices_sound w150D6Charge0344_checked w150D6Charge0344_columns hb

theorem w150D6Charge0344_peak :
    packetPeaks w150D6Packet0344 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0344_checked w150D6Charge0344_columns (by decide)

def w150D6Charge0345 : Component → Lanes × Lanes
  | .rough => (⟨14274938519820000000, 0⟩, ⟨14274938590580000000, 0⟩)
  | .score .first => (⟨0, 131988341931281568814⟩, ⟨0, 131988341277023407506⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 171299263086960000000⟩, ⟨0, 171299262237840000000⟩)
  | .residual .second => (⟨171299262237840000000, 0⟩, ⟨171299263086960000000, 0⟩)
  | .score .third => (⟨0, 62590178388041161484⟩, ⟨0, 62590178077785464436⟩)
  | .residual .third => (⟨62590178077785464436, 0⟩, ⟨62590178388041161484, 0⟩)
  | .score .fourth => (⟨31404954675716674866, 0⟩, ⟨31404954831389120654, 0⟩)
  | .residual .fourth => (⟨139894307562123325134, 0⟩, ⟨139894308255570879346, 0⟩)
  | .score .fifth => (⟨68127092696062278648, 0⟩, ⟨68127093033764123912, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0345_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0345 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0345_first hr
  · exact w150D6Samples0345_second hr
  · exact w150D6Samples0345_third hr
  · exact w150D6Samples0345_fourth hr
  · exact w150D6Samples0345_fifth hr

theorem w150D6Charge0345_checked :
    blockCheck w150D6Packet0345 w150D6Samples0345 MeshSide.shared 20000000 w150D6Charge0345 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0345_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0345 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0345 b :=
  blockPrices_sound w150D6Charge0345_checked w150D6Charge0345_columns hb

theorem w150D6Charge0345_peak :
    packetPeaks w150D6Packet0345 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0345_checked w150D6Charge0345_columns (by decide)

def w150D6Charge0346 : Component → Lanes × Lanes
  | .rough => (⟨512108442783200000000, 0⟩, ⟨512109011402640000000, 0⟩)
  | .score .first => (⟨0, 4868977157753142699288⟩, ⟨0, 4868971751491969455440⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6145308136831680000000⟩, ⟨0, 6145301313398400000000⟩)
  | .residual .second => (⟨6145301313398400000000, 0⟩, ⟨6145308136831680000000, 0⟩)
  | .score .third => (⟨0, 2377369860153513643944⟩, ⟨0, 2377367220444607036720⟩)
  | .residual .third => (⟨2377367220444607036720, 0⟩, ⟨2377369860153513643944, 0⟩)
  | .score .fourth => (⟨1194922909040374774720, 0⟩, ⟨1194924235822631456544, 0⟩)
  | .residual .fourth => (⟨4950378404358025225280, 0⟩, ⟨4950383901009048543456, 0⟩)
  | .score .fifth => (⟨2697179301438625384960, 0⟩, ⟨2697182296250770305792, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0346_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0346 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0346_first hr
  · exact w150D6Samples0346_second hr
  · exact w150D6Samples0346_third hr
  · exact w150D6Samples0346_fourth hr
  · exact w150D6Samples0346_fifth hr

theorem w150D6Charge0346_checked :
    blockCheck w150D6Packet0346 w150D6Samples0346 MeshSide.shared 20000000 w150D6Charge0346 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0346_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0346 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0346 b :=
  blockPrices_sound w150D6Charge0346_checked w150D6Charge0346_columns hb

theorem w150D6Charge0346_peak :
    packetPeaks w150D6Packet0346 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0346_checked w150D6Charge0346_columns (by decide)

def w150D6Charge0347 : Component → Lanes × Lanes
  | .rough => (⟨886300610698920000000, 0⟩, ⟨886301534991420000000, 0⟩)
  | .score .first => (⟨0, 8426686179442858462314⟩, ⟨0, 8426677391550106377564⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10635618419897040000000⟩, ⟨0, 10635607328387040000000⟩)
  | .residual .second => (⟨10635607328387040000000, 0⟩, ⟨10635618419897040000000, 0⟩)
  | .score .third => (⟨0, 4076990960687285962248⟩, ⟨0, 4076986708937719075248⟩)
  | .residual .third => (⟨4076986708937719075248, 0⟩, ⟨4076990960687285962248, 0⟩)
  | .score .fourth => (⟨1782454579807224173208, 0⟩, ⟨1782456438667953612708, 0⟩)
  | .residual .fourth => (⟨8853152748579815826792, 0⟩, ⟨8853161981229086387292, 0⟩)
  | .score .fifth => (⟨4566263111490027248376, 0⟩, ⟨4566267873489168429876, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0347_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0347 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0347_first hr
  · exact w150D6Samples0347_second hr
  · exact w150D6Samples0347_third hr
  · exact w150D6Samples0347_fourth hr
  · exact w150D6Samples0347_fifth hr

theorem w150D6Charge0347_checked :
    blockCheck w150D6Packet0347 w150D6Samples0347 MeshSide.shared 20000000 w150D6Charge0347 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0347_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0347 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0347 b :=
  blockPrices_sound w150D6Charge0347_checked w150D6Charge0347_columns hb

theorem w150D6Charge0347_peak :
    packetPeaks w150D6Packet0347 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0347_checked w150D6Charge0347_columns (by decide)

def w150D6Charge0348 : Component → Lanes × Lanes
  | .rough => (⟨489244675724600000000, 0⟩, ⟨489245074090060000000, 0⟩)
  | .score .first => (⟨0, 4651593776417318964802⟩, ⟨0, 4651589988879349528820⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5870940889080720000000⟩, ⟨0, 5870936108695200000000⟩)
  | .residual .second => (⟨5870936108695200000000, 0⟩, ⟨5870940889080720000000, 0⟩)
  | .score .third => (⟨0, 2271228327313682027726⟩, ⟨0, 2271226477976886847660⟩)
  | .residual .third => (⟨2271226477976886847660, 0⟩, ⟨2271228327313682027726, 0⟩)
  | .score .fourth => (⟨1141573975957367874160, 0⟩, ⟨1141574905479270964376, 0⟩)
  | .residual .fourth => (⟨4729362132737832125840, 0⟩, ⟨4729365983601449035624, 0⟩)
  | .score .fifth => (⟨2576760120438172554880, 0⟩, ⟨2576762218554476360768, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0348_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0348 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0348_first hr
  · exact w150D6Samples0348_second hr
  · exact w150D6Samples0348_third hr
  · exact w150D6Samples0348_fourth hr
  · exact w150D6Samples0348_fifth hr

theorem w150D6Charge0348_checked :
    blockCheck w150D6Packet0348 w150D6Samples0348 MeshSide.shared 20000000 w150D6Charge0348 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0348_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0348 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0348 b :=
  blockPrices_sound w150D6Charge0348_checked w150D6Charge0348_columns hb

theorem w150D6Charge0348_peak :
    packetPeaks w150D6Packet0348 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0348_checked w150D6Charge0348_columns (by decide)

def w150D6Charge0349 : Component → Lanes × Lanes
  | .rough => (⟨1055387448444040000000, 0⟩, ⟨1055388420762980000000, 0⟩)
  | .score .first => (⟨0, 10034313005306396428166⟩, ⟨0, 10034303760792819242668⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 12664661049155760000000⟩, ⟨0, 12664649381328480000000⟩)
  | .residual .second => (⟨12664649381328480000000, 0⟩, ⟨12664661049155760000000, 0⟩)
  | .score .third => (⟨0, 4810140322529645428166⟩, ⟨0, 4810135890994821242668⟩)
  | .residual .third => (⟨4810135890994821242668, 0⟩, ⟨4810140322529645428166, 0⟩)
  | .score .fourth => (⟨1782438795817386624608, 0⟩, ⟨1782440437962177259696, 0⟩)
  | .residual .fourth => (⟨10882210585511093375392, 0⟩, ⟨10882220611193582740304, 0⟩)
  | .score .fifth => (⟨5316285041383049454512, 0⟩, ⟨5316289939228522030744, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0349_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0349 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0349_first hr
  · exact w150D6Samples0349_second hr
  · exact w150D6Samples0349_third hr
  · exact w150D6Samples0349_fourth hr
  · exact w150D6Samples0349_fifth hr

theorem w150D6Charge0349_checked :
    blockCheck w150D6Packet0349 w150D6Samples0349 MeshSide.shared 20000000 w150D6Charge0349 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0349_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0349 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0349 b :=
  blockPrices_sound w150D6Charge0349_checked w150D6Charge0349_columns hb

theorem w150D6Charge0349_peak :
    packetPeaks w150D6Packet0349 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0349_checked w150D6Charge0349_columns (by decide)

def w150D6Charge0350 : Component → Lanes × Lanes
  | .rough => (⟨12523295980200000000, 0⟩, ⟨12523296980480000000, 0⟩)
  | .score .first => (⟨0, 120477715238612112048⟩, ⟨0, 120477705726255103596⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 150279563765760000000⟩, ⟨0, 150279551762400000000⟩)
  | .residual .second => (⟨150279551762400000000, 0⟩, ⟨150279563765760000000, 0⟩)
  | .score .third => (⟨0, 57936828198635913174⟩, ⟨0, 57936823680013835082⟩)
  | .residual .third => (⟨57936823680013835082, 0⟩, ⟨57936828198635913174, 0⟩)
  | .score .fourth => (⟨17834076994553202822, 0⟩, ⟨17834078362627537674, 0⟩)
  | .residual .fourth => (⟨132445474767846797178, 0⟩, ⟨132445485403132462326, 0⟩)
  | .score .fifth => (⟨64311106028681424336, 0⟩, ⟨64311110956354106616, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0350_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0350 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0350_first hr
  · exact w150D6Samples0350_second hr
  · exact w150D6Samples0350_third hr
  · exact w150D6Samples0350_fourth hr
  · exact w150D6Samples0350_fifth hr

theorem w150D6Charge0350_checked :
    blockCheck w150D6Packet0350 w150D6Samples0350 MeshSide.shared 20000000 w150D6Charge0350 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0350_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0350 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0350 b :=
  blockPrices_sound w150D6Charge0350_checked w150D6Charge0350_columns hb

theorem w150D6Charge0350_peak :
    packetPeaks w150D6Packet0350 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0350_checked w150D6Charge0350_columns (by decide)

def w150D6Charge0351 : Component → Lanes × Lanes
  | .rough => (⟨10784207042120000000, 0⟩, ⟨10784209925560000000, 0⟩)
  | .score .first => (⟨0, 105353482130549139156⟩, ⟨0, 105353453961545882412⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 129410519106720000000⟩, ⟨0, 129410484505440000000⟩)
  | .residual .second => (⟨129410484505440000000, 0⟩, ⟨129410519106720000000, 0⟩)
  | .score .third => (⟨0, 51017655612697213216⟩, ⟨0, 51017641971795384032⟩)
  | .residual .third => (⟨51017641971795384032, 0⟩, ⟨51017655612697213216, 0⟩)
  | .score .fourth => (⟨12701467585316966292, 0⟩, ⟨12701470981386751596, 0⟩)
  | .residual .fourth => (⟨116709016920123033708, 0⟩, ⟨116709048125333248404, 0⟩)
  | .score .fifth => (⟨57178612004447554704, 0⟩, ⟨57178627292645968752, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0351_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0351 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0351_first hr
  · exact w150D6Samples0351_second hr
  · exact w150D6Samples0351_third hr
  · exact w150D6Samples0351_fourth hr
  · exact w150D6Samples0351_fifth hr

theorem w150D6Charge0351_checked :
    blockCheck w150D6Packet0351 w150D6Samples0351 MeshSide.shared 20000000 w150D6Charge0351 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0351_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0351 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0351 b :=
  blockPrices_sound w150D6Charge0351_checked w150D6Charge0351_columns hb

theorem w150D6Charge0351_peak :
    packetPeaks w150D6Packet0351 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0351_checked w150D6Charge0351_columns (by decide)

def w150D6Charge0352 : Component → Lanes × Lanes
  | .rough => (⟨5391192264680000000, 0⟩, ⟨5391192270880000000, 0⟩)
  | .score .first => (⟨0, 52667824763529603888⟩, ⟨0, 52667824702960346268⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 64694307250560000000⟩, ⟨0, 64694307176160000000⟩)
  | .residual .second => (⟨64694307176160000000, 0⟩, ⟨64694307250560000000, 0⟩)
  | .score .third => (⟨0, 25732599012841862544⟩, ⟨0, 25732598983248758484⟩)
  | .residual .third => (⟨25732598983248758484, 0⟩, ⟨25732599012841862544, 0⟩)
  | .score .fourth => (⟨8086822361531267484, 0⟩, ⟨8086822370831306544, 0⟩)
  | .residual .fourth => (⟨56607484814628732516, 0⟩, ⟨56607484879728693456, 0⟩)
  | .score .fifth => (⟨29203194638094076056, 0⟩, ⟨29203194671678448096, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0352_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0352 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0352_first hr
  · exact w150D6Samples0352_second hr
  · exact w150D6Samples0352_third hr
  · exact w150D6Samples0352_fourth hr
  · exact w150D6Samples0352_fifth hr

theorem w150D6Charge0352_checked :
    blockCheck w150D6Packet0352 w150D6Samples0352 MeshSide.shared 20000000 w150D6Charge0352 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0352_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0352 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0352 b :=
  blockPrices_sound w150D6Charge0352_checked w150D6Charge0352_columns hb

theorem w150D6Charge0352_peak :
    packetPeaks w150D6Packet0352 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0352_checked w150D6Charge0352_columns (by decide)

def w150D6ChargePage022 : Component → Lanes × Lanes
  | .rough => (⟨283114677670468320000000, 0⟩, ⟨283114962289841560000000, 0⟩)
  | .score .first => (⟨0, 2557128922563673461834388⟩, ⟨0, 2557126352440639925958096⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3397379547478098720000000⟩, ⟨0, 3397376132045619840000000⟩)
  | .residual .second => (⟨3397376132045619840000000, 0⟩, ⟨3397379547478098720000000, 0⟩)
  | .score .third => (⟨0, 1241948107250709308888790⟩, ⟨0, 1241946857095485959048616⟩)
  | .residual .third => (⟨1241946857095485959048616, 0⟩, ⟨1241948107250709308888790, 0⟩)
  | .score .fourth => (⟨1051233498144626751598896, 0⟩, ⟨1051234571363577954553550, 0⟩)
  | .residual .fourth => (⟨2346142633900993088401104, 0⟩, ⟨2346144976114520765446450, 0⟩)
  | .score .fifth => (⟨1400211447638598019083888, 0⟩, ⟨1400212860117763389356024, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage022_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page022.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage022 b := by
  have h1 := w150D6Charge0337_price hb
  have h2 := w150D6Charge0338_price hb
  have h3 := w150D6Charge0339_price hb
  have h4 := w150D6Charge0340_price hb
  have h5 := w150D6Charge0341_price hb
  have h6 := w150D6Charge0342_price hb
  have h7 := w150D6Charge0343_price hb
  have h8 := w150D6Charge0344_price hb
  have h9 := w150D6Charge0345_price hb
  have h10 := w150D6Charge0346_price hb
  have h11 := w150D6Charge0347_price hb
  have h12 := w150D6Charge0348_price hb
  have h13 := w150D6Charge0349_price hb
  have h14 := w150D6Charge0350_price hb
  have h15 := w150D6Charge0351_price hb
  have h16 := w150D6Charge0352_price hb
  simp only [w150D6Page022, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage022_peak :
    packetPeaks (w150D6Page022.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page022, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0337_peak, w150D6Charge0338_peak, w150D6Charge0339_peak, w150D6Charge0340_peak, w150D6Charge0341_peak, w150D6Charge0342_peak, w150D6Charge0343_peak, w150D6Charge0344_peak, w150D6Charge0345_peak, w150D6Charge0346_peak, w150D6Charge0347_peak, w150D6Charge0348_peak, w150D6Charge0349_peak, w150D6Charge0350_peak, w150D6Charge0351_peak, w150D6Charge0352_peak]


end Goldbach.DS7.Finite
