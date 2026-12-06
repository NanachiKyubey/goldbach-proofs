import Goldbach.DoubleSieve7Data150DegreeD5Page003
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0007
import Goldbach.DoubleSieve7Data150SamplesD5Part0008
import Goldbach.DoubleSieve7Data150SamplesD5Part0009
import Goldbach.DoubleSieve7Data150SamplesD5Part0010

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0033 : Component → Lanes × Lanes
  | .rough => (⟨1538334940102364080000000, 0⟩, ⟨1538335300018036380000000, 0⟩)
  | .score .first => (⟨414164839089301409603544, 0⟩, ⟨414164935989145921961934, 0⟩)
  | .residual .first => (⟨414164839089301409603544, 0⟩, ⟨414164935989145921961934, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨414164685255807399367136, 0⟩, ⟨414164782155615920158296, 0⟩)
  | .residual .third => (⟨153833494010236408, 0⟩, ⟨153833530001803638, 0⟩)
  | .score .fourth => (⟨512781031092515540843208, 0⟩, ⟨512781151065042158530938, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2179174047949724877737176, 0⟩, ⟨2179174557798959969769486, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0033_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0033 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0033_first hr
  · exact w150D5Samples0033_second hr
  · exact w150D5Samples0033_third hr
  · exact w150D5Samples0033_fourth hr
  · exact w150D5Samples0033_fifth hr

theorem w150D5Charge0033_checked :
    blockCheck w150D5Packet0033 w150D5Samples0033 MeshSide.shared 20000000 w150D5Charge0033 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0033_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0033 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0033 b :=
  blockPrices_sound w150D5Charge0033_checked w150D5Charge0033_columns hb

theorem w150D5Charge0033_peak :
    packetPeaks w150D5Packet0033 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0033_checked w150D5Charge0033_columns (by decide)

def w150D5Charge0034 : Component → Lanes × Lanes
  | .rough => (⟨208672768921804140000000, 0⟩, ⟨208672871935926700000000, 0⟩)
  | .score .first => (⟨48035222219716401569034, 27802305975300596407726⟩, ⟨48035248372786045885228, 27802293610243886508324⟩)
  | .residual .first => (⟨48035222219716401569034, 0⟩, ⟨48035248372786045885228, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨38585629695095416364670, 8177265748849824667004⟩, ⟨38585650703276789395140, 8177262112016433714696⟩)
  | .residual .third => (⟨17626854636637418919060, 0⟩, ⟨17626863418359081157092, 0⟩)
  | .score .fourth => (⟨34123669604884837090638, 28347105518786754950226⟩, ⟨34123688183724831087396, 28347092911430817903324⟩)
  | .residual .fourth => (⟨28347092911430817903324, 0⟩, ⟨28347105518786754950226, 0⟩)
  | .score .fifth => (⟨267040429146043629700086, 0⟩, ⟨267040566140146198874142, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0034_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0034 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0034_first hr
  · exact w150D5Samples0034_second hr
  · exact w150D5Samples0034_third hr
  · exact w150D5Samples0034_fourth hr
  · exact w150D5Samples0034_fifth hr

theorem w150D5Charge0034_checked :
    blockCheck w150D5Packet0034 w150D5Samples0034 MeshSide.shared 20000000 w150D5Charge0034 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0034_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0034 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0034 b :=
  blockPrices_sound w150D5Charge0034_checked w150D5Charge0034_columns hb

theorem w150D5Charge0034_peak :
    packetPeaks w150D5Packet0034 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0034_checked w150D5Charge0034_columns (by decide)

def w150D5Charge0035 : Component → Lanes × Lanes
  | .rough => (⟨188598186634062420000000, 0⟩, ⟨188598191759690780000000, 0⟩)
  | .score .first => (⟨5634739903624428303540, 9101900262633095859558⟩, ⟨5634740343764573227436, 9101900142826886224098⟩)
  | .residual .first => (⟨5634739903624428303540, 0⟩, ⟨5634740343764573227436, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨10185353125015988995254, 0⟩, ⟨10185353625054540542434, 0⟩)
  | .residual .third => (⟨4069576653219540, 0⟩, ⟨4069576971101836, 0⟩)
  | .score .fourth => (⟨0, 50292517945778765879622⟩, ⟨0, 50292516578953591823058⟩)
  | .residual .fourth => (⟨50292516578953591823058, 0⟩, ⟨50292517945778765879622, 0⟩)
  | .score .fifth => (⟨234094819952927809322370, 0⟩, ⟨234094827080431734347350, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0035_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0035 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0035_first hr
  · exact w150D5Samples0035_second hr
  · exact w150D5Samples0035_third hr
  · exact w150D5Samples0035_fourth hr
  · exact w150D5Samples0035_fifth hr

theorem w150D5Charge0035_checked :
    blockCheck w150D5Packet0035 w150D5Samples0035 MeshSide.shared 20000000 w150D5Charge0035 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0035_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0035 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0035 b :=
  blockPrices_sound w150D5Charge0035_checked w150D5Charge0035_columns hb

theorem w150D5Charge0035_peak :
    packetPeaks w150D5Packet0035 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0035_checked w150D5Charge0035_columns (by decide)

def w150D5Charge0036 : Component → Lanes × Lanes
  | .rough => (⟨296033596681747120000000, 0⟩, ⟨296033741357197840000000, 0⟩)
  | .score .first => (⟨571976597025423578450, 206041132161205296280064⟩, ⟨571977135156099590280, 206041032001117665460192⟩)
  | .residual .first => (⟨571976597025423578450, 0⟩, ⟨571977135156099590280, 0⟩)
  | .score .second => (⟨0, 706425124152420096000000⟩, ⟨0, 706424780747190288000000⟩)
  | .residual .second => (⟨706424780747190288000000, 0⟩, ⟨706425124152420096000000, 0⟩)
  | .score .third => (⟨415982134685834969350, 233211243205033255767360⟩, ⟨415982526052804372440, 233211129837093995789580⟩)
  | .residual .third => (⟨233367124299433584398680, 0⟩, ⟨233367237814136550985200, 0⟩)
  | .score .fourth => (⟨569064926720144670903962, 450647581646072259720⟩, ⟨569065203352388133975904, 450647157665334484050⟩)
  | .residual .fourth => (⟨137810501184710951580088, 0⟩, ⟨137810568381678034283816, 0⟩)
  | .score .fifth => (⟨461613000989391956756912, 0⟩, ⟨461613226847472883987304, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0036_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0036 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0036_first hr
  · exact w150D5Samples0036_second hr
  · exact w150D5Samples0036_third hr
  · exact w150D5Samples0036_fourth hr
  · exact w150D5Samples0036_fifth hr

theorem w150D5Charge0036_checked :
    blockCheck w150D5Packet0036 w150D5Samples0036 MeshSide.shared 20000000 w150D5Charge0036 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0036_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0036 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0036 b :=
  blockPrices_sound w150D5Charge0036_checked w150D5Charge0036_columns hb

theorem w150D5Charge0036_peak :
    packetPeaks w150D5Packet0036 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0036_checked w150D5Charge0036_columns (by decide)

def w150D5Charge0037 : Component → Lanes × Lanes
  | .rough => (⟨1032160043158603540000000, 0⟩, ⟨1032160477869316940000000, 0⟩)
  | .score .first => (⟨0, 982142872336222005019252⟩, ⟨0, 982142457836593144333952⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2477185146886360656000000⟩, ⟨0, 2477184103580648496000000⟩)
  | .residual .second => (⟨2477184103580648496000000, 0⟩, ⟨2477185146886360656000000, 0⟩)
  | .score .third => (⟨0, 851483555398212352123178⟩, ⟨0, 851483197476821709499744⟩)
  | .residual .third => (⟨851483197476821709499744, 0⟩, ⟨851483555398212352123178, 0⟩)
  | .score .fourth => (⟨2456549526044344922627226, 0⟩, ⟨2456550568066191137766084, 0⟩)
  | .residual .fourth => (⟨20636400600397568465262, 0⟩, ⟨20636401885043824766376, 0⟩)
  | .score .fifth => (⟨1786842594939283569647902, 0⟩, ⟨1786843347918149992421216, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0037_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0037 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0037_first hr
  · exact w150D5Samples0037_second hr
  · exact w150D5Samples0037_third hr
  · exact w150D5Samples0037_fourth hr
  · exact w150D5Samples0037_fifth hr

theorem w150D5Charge0037_checked :
    blockCheck w150D5Packet0037 w150D5Samples0037 MeshSide.shared 20000000 w150D5Charge0037 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0037_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0037 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0037 b :=
  blockPrices_sound w150D5Charge0037_checked w150D5Charge0037_columns hb

theorem w150D5Charge0037_peak :
    packetPeaks w150D5Packet0037 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0037_checked w150D5Charge0037_columns (by decide)

def w150D5Charge0038 : Component → Lanes × Lanes
  | .rough => (⟨6056860260492897520000000, 0⟩, ⟨6056864164096189960000000, 0⟩)
  | .score .first => (⟨696441754426046558735934, 4338006788568384326772892⟩, ⟨696441854143588050368724, 4338003271208597216135944⟩)
  | .residual .first => (⟨696441754426046558735934, 0⟩, ⟨696441854143588050368724, 0⟩)
  | .score .second => (⟨0, 10914963034702493760000000⟩, ⟨0, 10914954184587653808000000⟩)
  | .residual .second => (⟨10914954184587653808000000, 0⟩, ⟨10914963034702493760000000, 0⟩)
  | .score .third => (⟨0, 5356745750767661224308092⟩, ⟨0, 5356742484602127470193392⟩)
  | .residual .third => (⟨6053184239028174028929326, 0⟩, ⟨6053187604911249274676816, 0⟩)
  | .score .fourth => (⟨12132605839423679606227768, 0⟩, ⟨12132614828833252595127154, 0⟩)
  | .residual .fourth => (⟨254119967314115784206, 0⟩, ⟨254120050301227817774, 0⟩)
  | .score .fifth => (⟨10777306909290369518985598, 0⟩, ⟨10777313712329905154666974, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0038_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0038 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0038_first hr
  · exact w150D5Samples0038_second hr
  · exact w150D5Samples0038_third hr
  · exact w150D5Samples0038_fourth hr
  · exact w150D5Samples0038_fifth hr

theorem w150D5Charge0038_checked :
    blockCheck w150D5Packet0038 w150D5Samples0038 MeshSide.shared 20000000 w150D5Charge0038 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0038_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0038 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0038 b :=
  blockPrices_sound w150D5Charge0038_checked w150D5Charge0038_columns hb

theorem w150D5Charge0038_peak :
    packetPeaks w150D5Packet0038 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0038_checked w150D5Charge0038_columns (by decide)

def w150D5Charge0039 : Component → Lanes × Lanes
  | .rough => (⟨29169024372270448140000000, 0⟩, ⟨29169032101789810480000000, 0⟩)
  | .score .first => (⟨1164210590796007889742988, 3264732121619775796152326⟩, ⟨1164211321472268564964558, 3264731784171836420660742⟩)
  | .residual .first => (⟨1164210590796007889742988, 0⟩, ⟨1164211321472268564964558, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨5155189195824646655904690, 2261814757997178040806400⟩, ⟨5155189742650487701355484, 2261813366773040617408462⟩)
  | .residual .third => (⟨3385503240391858851676472, 0⟩, ⟨3385505344120505874150170, 0⟩)
  | .score .fourth => (⟨3260987615400211799357846, 0⟩, ⟨3260989135719533636504760, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨13785587983059287816941110, 0⟩, ⟨13785593809295103353911308, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0039_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0039 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0039_first hr
  · exact w150D5Samples0039_second hr
  · exact w150D5Samples0039_third hr
  · exact w150D5Samples0039_fourth hr
  · exact w150D5Samples0039_fifth hr

theorem w150D5Charge0039_checked :
    blockCheck w150D5Packet0039 w150D5Samples0039 MeshSide.shared 20000000 w150D5Charge0039 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0039_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0039 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0039 b :=
  blockPrices_sound w150D5Charge0039_checked w150D5Charge0039_columns hb

theorem w150D5Charge0039_peak :
    packetPeaks w150D5Packet0039 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0039_checked w150D5Charge0039_columns (by decide)

def w150D5Charge0040 : Component → Lanes × Lanes
  | .rough => (⟨36584694384466404000000000, 0⟩, ⟨36584734400795040260000000, 0⟩)
  | .score .first => (⟨4937856710380769422823236, 4904761327382769000⟩, ⟨4937861759758100478545146, 4904753505084034980⟩)
  | .residual .first => (⟨4937856710380769422823236, 0⟩, ⟨4937861759758100478545146, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨12245573661864201851270342, 377293533363503630371400⟩, ⟨12245587613306882609624694, 377292931641517301199188⟩)
  | .residual .third => (⟨2465049270343250672832156, 0⟩, ⟨2465051987094194010696352, 0⟩)
  | .score .fourth => (⟨12942211320109578506623088, 0⟩, ⟨12942225562443816697012002, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨21729382763208322999331066, 0⟩, ⟨21729405165655861300879340, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0040_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0040 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0040_first hr
  · exact w150D5Samples0040_second hr
  · exact w150D5Samples0040_third hr
  · exact w150D5Samples0040_fourth hr
  · exact w150D5Samples0040_fifth hr

theorem w150D5Charge0040_checked :
    blockCheck w150D5Packet0040 w150D5Samples0040 MeshSide.shared 20000000 w150D5Charge0040 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0040_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0040 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0040 b :=
  blockPrices_sound w150D5Charge0040_checked w150D5Charge0040_columns hb

theorem w150D5Charge0040_peak :
    packetPeaks w150D5Packet0040 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0040_checked w150D5Charge0040_columns (by decide)

def w150D5Charge0041 : Component → Lanes × Lanes
  | .rough => (⟨41673343269429847060000000, 0⟩, ⟨41673358683475692860000000, 0⟩)
  | .score .first => (⟨0, 9616990154736764074287202⟩, ⟨0, 9616986597626614406929142⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨15066463840268512502500632, 0⟩, ⟨15066469413019488264664392, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨91681355192745663532, 0⟩, ⟨91681389103646524292, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4808432872465566530186334, 0⟩, ⟨4808434650998290997388954, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0041_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0041 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0041_first hr
  · exact w150D5Samples0041_second hr
  · exact w150D5Samples0041_third hr
  · exact w150D5Samples0041_fourth hr
  · exact w150D5Samples0041_fifth hr

theorem w150D5Charge0041_checked :
    blockCheck w150D5Packet0041 w150D5Samples0041 MeshSide.shared 20000000 w150D5Charge0041 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0041_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0041 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0041 b :=
  blockPrices_sound w150D5Charge0041_checked w150D5Charge0041_columns hb

theorem w150D5Charge0041_peak :
    packetPeaks w150D5Packet0041 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0041_checked w150D5Charge0041_columns (by decide)

def w150D5Charge0042 : Component → Lanes × Lanes
  | .rough => (⟨52781517739782964100000000, 0⟩, ⟨52781561451059948260000000, 0⟩)
  | .score .first => (⟨285423809881671093921500, 1539550177569032377664022⟩, ⟨285423851966697942534600, 1539548845012873294310970⟩)
  | .residual .first => (⟨285423809881671093921500, 0⟩, ⟨285423851966697942534600, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨26041838589584147110823380, 0⟩, ⟨26041860393732102069911408, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨8320315572091628666409750, 0⟩, ⟨8320321589482422676563710, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨23351891869942192194719310, 0⟩, ⟨23351911342854233918979246, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0042_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0042 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0042_first hr
  · exact w150D5Samples0042_second hr
  · exact w150D5Samples0042_third hr
  · exact w150D5Samples0042_fourth hr
  · exact w150D5Samples0042_fifth hr

theorem w150D5Charge0042_checked :
    blockCheck w150D5Packet0042 w150D5Samples0042 MeshSide.shared 20000000 w150D5Charge0042 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0042_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0042 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0042 b :=
  blockPrices_sound w150D5Charge0042_checked w150D5Charge0042_columns hb

theorem w150D5Charge0042_peak :
    packetPeaks w150D5Packet0042 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0042_checked w150D5Charge0042_columns (by decide)

def w150D5Charge0043 : Component → Lanes × Lanes
  | .rough => (⟨11918133157875078960000000, 0⟩, ⟨11918148771012540480000000, 0⟩)
  | .score .first => (⟨0, 369195500512977084365232⟩, ⟨0, 369195072498373154473176⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4469096635614516243555000, 0⟩, ⟨4469102464089906663761088, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨4234569997353605640837576, 0⟩, ⟨4234575700794465552062376, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨4781797108719900945113088, 0⟩, ⟨4781803498542339044425992, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0043_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0043 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0043_first hr
  · exact w150D5Samples0043_second hr
  · exact w150D5Samples0043_third hr
  · exact w150D5Samples0043_fourth hr
  · exact w150D5Samples0043_fifth hr

theorem w150D5Charge0043_checked :
    blockCheck w150D5Packet0043 w150D5Samples0043 MeshSide.shared 20000000 w150D5Charge0043 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0043_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0043 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0043 b :=
  blockPrices_sound w150D5Charge0043_checked w150D5Charge0043_columns hb

theorem w150D5Charge0043_peak :
    packetPeaks w150D5Packet0043 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0043_checked w150D5Charge0043_columns (by decide)

def w150D5Charge0044 : Component → Lanes × Lanes
  | .rough => (⟨11846530695962889740000000, 0⟩, ⟨11846536829952518600000000, 0⟩)
  | .score .first => (⟨226179520378377216550732, 1595374662064702729117726⟩, ⟨226179597543380803830802, 1595373787825900561104262⟩)
  | .residual .first => (⟨226179520378377216550732, 0⟩, ⟨226179597543380803830802, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4240037401048073573910526, 0⟩, ⟨4240039628211712512030808, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨2790302761334644513225054, 0⟩, ⟨2790303992277720032864674, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5099653085640200229641106, 0⟩, ⟨5099655758979423708900192, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0044_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0044 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0044_first hr
  · exact w150D5Samples0044_second hr
  · exact w150D5Samples0044_third hr
  · exact w150D5Samples0044_fourth hr
  · exact w150D5Samples0044_fifth hr

theorem w150D5Charge0044_checked :
    blockCheck w150D5Packet0044 w150D5Samples0044 MeshSide.shared 20000000 w150D5Charge0044 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0044_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0044 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0044 b :=
  blockPrices_sound w150D5Charge0044_checked w150D5Charge0044_columns hb

theorem w150D5Charge0044_peak :
    packetPeaks w150D5Packet0044 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0044_checked w150D5Charge0044_columns (by decide)

def w150D5Charge0045 : Component → Lanes × Lanes
  | .rough => (⟨39064008798811052140000000, 0⟩, ⟨39064031508103301760000000, 0⟩)
  | .score .first => (⟨1785196874094212076222, 58587951564184309200⟩, ⟨1785196931762932112592, 58587917500507456920⟩)
  | .residual .first => (⟨1785196874094212076222, 0⟩, ⟨1785196931762932112592, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨10517536446203788036724886, 0⟩, ⟨10517542560226585436571936, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨23441485719964201942427224, 0⟩, ⟨23441499345684101274020976, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨14634699134347138663065570, 0⟩, ⟨14634707640688031679713088, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0045_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0045 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0045_first hr
  · exact w150D5Samples0045_second hr
  · exact w150D5Samples0045_third hr
  · exact w150D5Samples0045_fourth hr
  · exact w150D5Samples0045_fifth hr

theorem w150D5Charge0045_checked :
    blockCheck w150D5Packet0045 w150D5Samples0045 MeshSide.shared 20000000 w150D5Charge0045 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0045_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0045 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0045 b :=
  blockPrices_sound w150D5Charge0045_checked w150D5Charge0045_columns hb

theorem w150D5Charge0045_peak :
    packetPeaks w150D5Packet0045 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0045_checked w150D5Charge0045_columns (by decide)

def w150D5Charge0046 : Component → Lanes × Lanes
  | .rough => (⟨16980084760435277480000000, 0⟩, ⟨16980108597110875880000000, 0⟩)
  | .score .first => (⟨3766225683523108039083780, 0⟩, ⟨3766230614316974501686180, 0⟩)
  | .residual .first => (⟨3766225683523108039083780, 0⟩, ⟨3766230614316974501686180, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨5802813855914409791436376, 0⟩, ⟨5802821885452275152667524, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨16255935176847769222499520, 0⟩, ⟨16255957423017027567075996, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨15474910534058948818489632, 0⟩, ⟨15474931395634621884560052, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0046_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0046 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0046_first hr
  · exact w150D5Samples0046_second hr
  · exact w150D5Samples0046_third hr
  · exact w150D5Samples0046_fourth hr
  · exact w150D5Samples0046_fifth hr

theorem w150D5Charge0046_checked :
    blockCheck w150D5Packet0046 w150D5Samples0046 MeshSide.shared 20000000 w150D5Charge0046 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0046_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0046 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0046 b :=
  blockPrices_sound w150D5Charge0046_checked w150D5Charge0046_columns hb

theorem w150D5Charge0046_peak :
    packetPeaks w150D5Packet0046 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0046_checked w150D5Charge0046_columns (by decide)

def w150D5Charge0047 : Component → Lanes × Lanes
  | .rough => (⟨49200986603545230280000000, 0⟩, ⟨49201002897830709200000000, 0⟩)
  | .score .first => (⟨0, 6434049589651350323580440⟩, ⟨0, 6434047458836232245376796⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨13246357022779180575669260, 0⟩, ⟨13246361409681512922561400, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨18040466716738005332491264, 0⟩, ⟨18040472691344108745512960, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨20190239865097329560776500, 0⟩, ⟨20190246551661054404085000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0047_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0047 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0047_first hr
  · exact w150D5Samples0047_second hr
  · exact w150D5Samples0047_third hr
  · exact w150D5Samples0047_fourth hr
  · exact w150D5Samples0047_fifth hr

theorem w150D5Charge0047_checked :
    blockCheck w150D5Packet0047 w150D5Samples0047 MeshSide.shared 20000000 w150D5Charge0047 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0047_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0047 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0047 b :=
  blockPrices_sound w150D5Charge0047_checked w150D5Charge0047_columns hb

theorem w150D5Charge0047_peak :
    packetPeaks w150D5Packet0047 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0047_checked w150D5Charge0047_columns (by decide)

def w150D5Charge0048 : Component → Lanes × Lanes
  | .rough => (⟨44849569358439604720000000, 0⟩, ⟨44849582903881705200000000, 0⟩)
  | .score .first => (⟨3150175448481039107042296, 0⟩, ⟨3150176394841229229802360, 0⟩)
  | .residual .first => (⟨3150175448481039107042296, 0⟩, ⟨3150176394841229229802360, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨15022098468556600527752692, 0⟩, ⟨15022103003870174349230128, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨30969401543116337525741500, 0⟩, ⟨30969410888335198618985256, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨40222095464782291664646540, 0⟩, ⟨40222107600406048426420560, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0048_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0048 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0048_first hr
  · exact w150D5Samples0048_second hr
  · exact w150D5Samples0048_third hr
  · exact w150D5Samples0048_fourth hr
  · exact w150D5Samples0048_fifth hr

theorem w150D5Charge0048_checked :
    blockCheck w150D5Packet0048 w150D5Samples0048 MeshSide.shared 20000000 w150D5Charge0048 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0048_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0048 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0048 b :=
  blockPrices_sound w150D5Charge0048_checked w150D5Charge0048_columns hb

theorem w150D5Charge0048_peak :
    packetPeaks w150D5Packet0048 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0048_checked w150D5Charge0048_columns (by decide)

def w150D5ChargePage003 : Component → Lanes × Lanes
  | .rough => (⟨343388552937010275440000000, 0⟩, ⟨343388762892048501580000000, 0⟩)
  | .score .first => (⟨14696705492550781203031256, 28383050698171239272584640⟩, ⟨14696717492814855144509840, 28383037993442214473009498⟩)
  | .residual .first => (⟨14696705492550781203031256, 0⟩, ⟨14696717492814855144509840, 0⟩)
  | .score .second => (⟨0, 14098573305741274512000000⟩, ⟨0, 14098563068915492592000000⟩)
  | .residual .second => (⟨14098563068915492592000000, 0⟩, ⟨14098573305741274512000000, 0⟩)
  | .score .third => (⟨112270356767868681509244194, 9088726106480438328043434⟩, ⟨112270429883251127736847172, 9088720372442617527805062⟩)
  | .residual .third => (⟨13006214084079246929711386, 0⟩, ⟨13006222750659764116694282, 0⟩)
  | .score .fourth => (⟨135960893097196745472969156, 79090271046211593089568⟩, ⟨135960983449988097303614478, 79090256648049744210432⟩)
  | .residual .fourth => (⟨237340631242807045555938, 0⟩, ⟨237340713781588607697814, 0⟩)
  | .score .fifth => (⟨179784762483588920785060300, 0⟩, ⟨179784877652830074653330204, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D5ChargePage003_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page003.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage003 b := by
  have h1 := w150D5Charge0033_price hb
  have h2 := w150D5Charge0034_price hb
  have h3 := w150D5Charge0035_price hb
  have h4 := w150D5Charge0036_price hb
  have h5 := w150D5Charge0037_price hb
  have h6 := w150D5Charge0038_price hb
  have h7 := w150D5Charge0039_price hb
  have h8 := w150D5Charge0040_price hb
  have h9 := w150D5Charge0041_price hb
  have h10 := w150D5Charge0042_price hb
  have h11 := w150D5Charge0043_price hb
  have h12 := w150D5Charge0044_price hb
  have h13 := w150D5Charge0045_price hb
  have h14 := w150D5Charge0046_price hb
  have h15 := w150D5Charge0047_price hb
  have h16 := w150D5Charge0048_price hb
  simp only [w150D5Page003, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage003_peak :
    packetPeaks (w150D5Page003.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page003, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0033_peak, w150D5Charge0034_peak, w150D5Charge0035_peak, w150D5Charge0036_peak, w150D5Charge0037_peak, w150D5Charge0038_peak, w150D5Charge0039_peak, w150D5Charge0040_peak, w150D5Charge0041_peak, w150D5Charge0042_peak, w150D5Charge0043_peak, w150D5Charge0044_peak, w150D5Charge0045_peak, w150D5Charge0046_peak, w150D5Charge0047_peak, w150D5Charge0048_peak]


end Goldbach.DS7.Finite
