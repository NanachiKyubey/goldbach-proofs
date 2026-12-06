import Goldbach.DoubleSieve7Data150DegreeD6Page018
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0066
import Goldbach.DoubleSieve7Data150SamplesD6Part0067
import Goldbach.DoubleSieve7Data150SamplesD6Part0068
import Goldbach.DoubleSieve7Data150SamplesD6Part0069

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0273 : Component → Lanes × Lanes
  | .rough => (⟨411332682896603920000000, 0⟩, ⟨411332757418576820000000, 0⟩)
  | .score .first => (⟨0, 3401407522225135283136474⟩, ⟨0, 3401406905985376544023944⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4935993089022921840000000⟩, ⟨0, 4935992194759247040000000⟩)
  | .residual .second => (⟨4935992194759247040000000, 0⟩, ⟨4935993089022921840000000, 0⟩)
  | .score .third => (⟨0, 1930101962694482970269296⟩, ⟨0, 1930101613014075650346176⟩)
  | .residual .third => (⟨1930101613014075650346176, 0⟩, ⟨1930101962694482970269296, 0⟩)
  | .score .fourth => (⟨3345507329112215836881040, 0⟩, ⟨3345507935224535337448340, 0⟩)
  | .residual .fourth => (⟨1590484865647031203118960, 0⟩, ⟨1590485153798386502551660, 0⟩)
  | .score .fifth => (⟨1953341374865246006241080, 0⟩, ⟨1953341728756047916449430, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0273_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0273 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0273_first hr
  · exact w150D6Samples0273_second hr
  · exact w150D6Samples0273_third hr
  · exact w150D6Samples0273_fourth hr
  · exact w150D6Samples0273_fifth hr

theorem w150D6Charge0273_checked :
    blockCheck w150D6Packet0273 w150D6Samples0273 MeshSide.shared 20000000 w150D6Charge0273 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0273_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0273 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0273 b :=
  blockPrices_sound w150D6Charge0273_checked w150D6Charge0273_columns hb

theorem w150D6Charge0273_peak :
    packetPeaks w150D6Packet0273 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0273_checked w150D6Charge0273_columns (by decide)

def w150D6Charge0274 : Component → Lanes × Lanes
  | .rough => (⟨151612302134621260000000, 0⟩, ⟨151612370656973400000000, 0⟩)
  | .score .first => (⟨0, 1257217186675927868382180⟩, ⟨0, 1257216618467156983988002⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1819348447883680800000000⟩, ⟨0, 1819347625615455120000000⟩)
  | .residual .second => (⟨1819347625615455120000000, 0⟩, ⟨1819348447883680800000000, 0⟩)
  | .score .third => (⟨0, 788385100639352030564340⟩, ⟨0, 788384744322771438568426⟩)
  | .residual .third => (⟨788384744322771438568426, 0⟩, ⟨788385100639352030564340, 0⟩)
  | .score .fourth => (⟨1364511280177109238098662, 0⟩, ⟨1364511896878532030801580, 0⟩)
  | .residual .fourth => (⟨454836345438345881901338, 0⟩, ⟨454836551005148769198420, 0⟩)
  | .score .fifth => (⟨788383576908045001984724, 0⟩, ⟨788383933224097971869160, 0⟩)
  | .residual .fifth => (⟨1167414726436583702, 0⟩, ⟨1167415254058695180, 0⟩)

private theorem w150D6Charge0274_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0274 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0274_first hr
  · exact w150D6Samples0274_second hr
  · exact w150D6Samples0274_third hr
  · exact w150D6Samples0274_fourth hr
  · exact w150D6Samples0274_fifth hr

theorem w150D6Charge0274_checked :
    blockCheck w150D6Packet0274 w150D6Samples0274 MeshSide.shared 20000000 w150D6Charge0274 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0274_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0274 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0274 b :=
  blockPrices_sound w150D6Charge0274_checked w150D6Charge0274_columns hb

theorem w150D6Charge0274_peak :
    packetPeaks w150D6Packet0274 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0274_checked w150D6Charge0274_columns (by decide)

def w150D6Charge0275 : Component → Lanes × Lanes
  | .rough => (⟨314491992223274260000000, 0⟩, ⟨314492059198380580000000, 0⟩)
  | .score .first => (⟨0, 2593351430039641045678046⟩, ⟨0, 2593350877752285381585062⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3773904710380566960000000⟩, ⟨0, 3773903906679291120000000⟩)
  | .residual .second => (⟨3773903906679291120000000, 0⟩, ⟨3773904710380566960000000, 0⟩)
  | .score .third => (⟨0, 1316029918008756941869890⟩, ⟨0, 1316029637743354045518330⟩)
  | .residual .third => (⟨1316029637743354045518330, 0⟩, ⟨1316029918008756941869890, 0⟩)
  | .score .fourth => (⟨2285309619476698033896478, 0⟩, ⟨2285310106162713968782774, 0⟩)
  | .residual .fourth => (⟨1488594287202593086103522, 0⟩, ⟨1488594604217852991217226, 0⟩)
  | .score .fifth => (⟨1351568836773744375597056, 0⟩, ⟨1351569124607675859150848, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0275_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0275 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0275_first hr
  · exact w150D6Samples0275_second hr
  · exact w150D6Samples0275_third hr
  · exact w150D6Samples0275_fourth hr
  · exact w150D6Samples0275_fifth hr

theorem w150D6Charge0275_checked :
    blockCheck w150D6Packet0275 w150D6Samples0275 MeshSide.shared 20000000 w150D6Charge0275 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0275_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0275 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0275 b :=
  blockPrices_sound w150D6Charge0275_checked w150D6Charge0275_columns hb

theorem w150D6Charge0275_peak :
    packetPeaks w150D6Packet0275 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0275_checked w150D6Charge0275_columns (by decide)

def w150D6Charge0276 : Component → Lanes × Lanes
  | .rough => (⟨204114800756663520000000, 0⟩, ⟨204114867949720520000000, 0⟩)
  | .score .first => (⟨0, 1678453235335263328126484⟩, ⟨0, 1678452682801265944369584⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2449378415396646240000000⟩, ⟨0, 2449377609079962240000000⟩)
  | .residual .second => (⟨2449377609079962240000000, 0⟩, ⟨2449378415396646240000000, 0⟩)
  | .score .third => (⟨0, 750515714003603562106664⟩, ⟨0, 750515466939557434599264⟩)
  | .residual .third => (⟨750515466939557434599264, 0⟩, ⟨750515714003603562106664, 0⟩)
  | .score .fourth => (⟨1306335459655929251988672, 0⟩, ⟨1306335889691735946993872, 0⟩)
  | .residual .fourth => (⟨1143042149424032988011328, 0⟩, ⟨1143042525704910293006128, 0⟩)
  | .score .fifth => (⟨785115272988020602869744, 0⟩, ⟨785115531442062612032644, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0276_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0276 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0276_first hr
  · exact w150D6Samples0276_second hr
  · exact w150D6Samples0276_third hr
  · exact w150D6Samples0276_fourth hr
  · exact w150D6Samples0276_fifth hr

theorem w150D6Charge0276_checked :
    blockCheck w150D6Packet0276 w150D6Samples0276 MeshSide.shared 20000000 w150D6Charge0276 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0276_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0276 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0276 b :=
  blockPrices_sound w150D6Charge0276_checked w150D6Charge0276_columns hb

theorem w150D6Charge0276_peak :
    packetPeaks w150D6Packet0276 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0276_checked w150D6Charge0276_columns (by decide)

def w150D6Charge0277 : Component → Lanes × Lanes
  | .rough => (⟨49555876721300160000000, 0⟩, ⟨49555929630769000000000, 0⟩)
  | .score .first => (⟨0, 406358855885175064614300⟩, ⟨0, 406358422027281902110752⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 594671155569228000000000⟩, ⟨0, 594670520655601920000000⟩)
  | .residual .second => (⟨594670520655601920000000, 0⟩, ⟨594671155569228000000000, 0⟩)
  | .score .third => (⟨0, 157054431243706859407100⟩, ⟨0, 157054263561118761747744⟩)
  | .residual .third => (⟨157054263561118761747744, 0⟩, ⟨157054431243706859407100, 0⟩)
  | .score .fourth => (⟨274209361273821191303904, 0⟩, ⟨274209654039737483076100, 0⟩)
  | .residual .fourth => (⟨320461159381780728696096, 0⟩, ⟨320461501529490516923900, 0⟩)
  | .score .fifth => (⟨168254778750325909180608, 0⟩, ⟨168254958391401044172200, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0277_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0277 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0277_first hr
  · exact w150D6Samples0277_second hr
  · exact w150D6Samples0277_third hr
  · exact w150D6Samples0277_fourth hr
  · exact w150D6Samples0277_fifth hr

theorem w150D6Charge0277_checked :
    blockCheck w150D6Packet0277 w150D6Samples0277 MeshSide.shared 20000000 w150D6Charge0277 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0277_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0277 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0277 b :=
  blockPrices_sound w150D6Charge0277_checked w150D6Charge0277_columns hb

theorem w150D6Charge0277_peak :
    packetPeaks w150D6Packet0277 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0277_checked w150D6Charge0277_columns (by decide)

def w150D6Charge0278 : Component → Lanes × Lanes
  | .rough => (⟨540898125931548120000000, 0⟩, ⟨540898256530597500000000, 0⟩)
  | .score .first => (⟨0, 4601798528480420412017250⟩, ⟨0, 4601797417383266739034452⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6490779078367170000000000⟩, ⟨0, 6490777511178577440000000⟩)
  | .residual .second => (⟨6490777511178577440000000, 0⟩, ⟨6490779078367170000000000, 0⟩)
  | .score .third => (⟨0, 2513099248574118696942750⟩, ⟨0, 2513098641790183088516268⟩)
  | .residual .third => (⟨2513098641790183088516268, 0⟩, ⟨2513099248574118696942750, 0⟩)
  | .score .fourth => (⟨3479779926786087987676440, 0⟩, ⟨3479780766973784528857500, 0⟩)
  | .residual .fourth => (⟨3010997584392489452323560, 0⟩, ⟨3010998311393385471142500, 0⟩)
  | .score .fifth => (⟨2614928934325245234909648, 0⟩, ⟨2614929565695953778189000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0278_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0278 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0278_first hr
  · exact w150D6Samples0278_second hr
  · exact w150D6Samples0278_third hr
  · exact w150D6Samples0278_fourth hr
  · exact w150D6Samples0278_fifth hr

theorem w150D6Charge0278_checked :
    blockCheck w150D6Packet0278 w150D6Samples0278 MeshSide.shared 20000000 w150D6Charge0278 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0278_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0278 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0278 b :=
  blockPrices_sound w150D6Charge0278_checked w150D6Charge0278_columns hb

theorem w150D6Charge0278_peak :
    packetPeaks w150D6Packet0278 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0278_checked w150D6Charge0278_columns (by decide)

def w150D6Charge0279 : Component → Lanes × Lanes
  | .rough => (⟨291287812811141120000000, 0⟩, ⟨291288048749013700000000, 0⟩)
  | .score .first => (⟨0, 2478190487606642483350270⟩, ⟨0, 2478188480318688154314752⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3495456584988164400000000⟩, ⟨0, 3495453753733693440000000⟩)
  | .residual .second => (⟨3495453753733693440000000, 0⟩, ⟨3495456584988164400000000, 0⟩)
  | .score .third => (⟨0, 1290631600294277052307910⟩, ⟨0, 1290630554906814828169216⟩)
  | .residual .third => (⟨1290630554906814828169216, 0⟩, ⟨1290631600294277052307910, 0⟩)
  | .score .fourth => (⟨1873952663806988179517440, 0⟩, ⟨1873954181674833549716900, 0⟩)
  | .residual .fourth => (⟨1621501089926705260482560, 0⟩, ⟨1621502403313330850283100, 0⟩)
  | .score .fifth => (⟨1307087937656487646965760, 0⟩, ⟨1307088996374132952640100, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0279_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0279 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0279_first hr
  · exact w150D6Samples0279_second hr
  · exact w150D6Samples0279_third hr
  · exact w150D6Samples0279_fourth hr
  · exact w150D6Samples0279_fifth hr

theorem w150D6Charge0279_checked :
    blockCheck w150D6Packet0279 w150D6Samples0279 MeshSide.shared 20000000 w150D6Charge0279 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0279_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0279 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0279 b :=
  blockPrices_sound w150D6Charge0279_checked w150D6Charge0279_columns hb

theorem w150D6Charge0279_peak :
    packetPeaks w150D6Packet0279 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0279_checked w150D6Charge0279_columns (by decide)

def w150D6Charge0280 : Component → Lanes × Lanes
  | .rough => (⟨226629222577029140000000, 0⟩, ⟨226629321796993980000000, 0⟩)
  | .score .first => (⟨0, 1922863698968143242286998⟩, ⟨0, 1922862857124435239529714⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2719551861563927760000000⟩, ⟨0, 2719550670924349680000000⟩)
  | .residual .second => (⟨2719550670924349680000000, 0⟩, ⟨2719551861563927760000000, 0⟩)
  | .score .third => (⟨0, 937897878837511566631068⟩, ⟨0, 937897468219001023116724⟩)
  | .residual .third => (⟨937897468219001023116724, 0⟩, ⟨937897878837511566631068, 0⟩)
  | .score .fourth => (⟨1261570162431637575872542, 0⟩, ⟨1261570714756469017744794, 0⟩)
  | .residual .fourth => (⟨1457980508492712104127458, 0⟩, ⟨1457981146807458742255206, 0⟩)
  | .score .fifth => (⟨993369027107813033953330, 0⟩, ⟨993369462012186009428310, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0280_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0280 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0280_first hr
  · exact w150D6Samples0280_second hr
  · exact w150D6Samples0280_third hr
  · exact w150D6Samples0280_fourth hr
  · exact w150D6Samples0280_fifth hr

theorem w150D6Charge0280_checked :
    blockCheck w150D6Packet0280 w150D6Samples0280 MeshSide.shared 20000000 w150D6Charge0280 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0280_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0280 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0280 b :=
  blockPrices_sound w150D6Charge0280_checked w150D6Charge0280_columns hb

theorem w150D6Charge0280_peak :
    packetPeaks w150D6Packet0280 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0280_checked w150D6Charge0280_columns (by decide)

def w150D6Charge0281 : Component → Lanes × Lanes
  | .rough => (⟨180373306246566380000000, 0⟩, ⟨180373401682522540000000, 0⟩)
  | .score .first => (⟨0, 1530399789420904561587054⟩, ⟨0, 1530398979683072663732238⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2164480820190270480000000⟩, ⟨0, 2164479674958796560000000⟩)
  | .residual .second => (⟨2164479674958796560000000, 0⟩, ⟨2164480820190270480000000, 0⟩)
  | .score .third => (⟨0, 707619645419473891268280⟩, ⟨0, 707619271016392127183160⟩)
  | .residual .third => (⟨707619271016392127183160, 0⟩, ⟨707619645419473891268280, 0⟩)
  | .score .fourth => (⟨1004078726795565544524514, 0⟩, ⟨1004079258056068252498562, 0⟩)
  | .residual .fourth => (⟨1160400948163231015475486, 0⟩, ⟨1160401562134202227501438, 0⟩)
  | .score .fifth => (⟨728002374526115985611698, 0⟩, ⟨728002759713947519153234, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0281_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0281 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0281_first hr
  · exact w150D6Samples0281_second hr
  · exact w150D6Samples0281_third hr
  · exact w150D6Samples0281_fourth hr
  · exact w150D6Samples0281_fifth hr

theorem w150D6Charge0281_checked :
    blockCheck w150D6Packet0281 w150D6Samples0281 MeshSide.shared 20000000 w150D6Charge0281 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0281_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0281 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0281 b :=
  blockPrices_sound w150D6Charge0281_checked w150D6Charge0281_columns hb

theorem w150D6Charge0281_peak :
    packetPeaks w150D6Packet0281 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0281_checked w150D6Charge0281_columns (by decide)

def w150D6Charge0282 : Component → Lanes × Lanes
  | .rough => (⟨2158489165786240000000, 0⟩, ⟨2158489254400120000000, 0⟩)
  | .score .first => (⟨0, 18264149856993480025172⟩, ⟨0, 18264149107183315146944⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 25901871052801440000000⟩, ⟨0, 25901869989434880000000⟩)
  | .residual .second => (⟨25901869989434880000000, 0⟩, ⟨25901871052801440000000, 0⟩)
  | .score .third => (⟨0, 7836987311702117612916⟩, ⟨0, 7836986989965119485632⟩)
  | .residual .third => (⟨7836986989965119485632, 0⟩, ⟨7836987311702117612916, 0⟩)
  | .score .fourth => (⟨10144906849756324830464, 0⟩, ⟨10144907266241879840432, 0⟩)
  | .residual .fourth => (⟨15756963139678555169536, 0⟩, ⟨15756963786559560159568, 0⟩)
  | .score .fifth => (⟨8487284302444952891264, 0⟩, ⟨8487284650879035685832, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0282_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0282 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0282_first hr
  · exact w150D6Samples0282_second hr
  · exact w150D6Samples0282_third hr
  · exact w150D6Samples0282_fourth hr
  · exact w150D6Samples0282_fifth hr

theorem w150D6Charge0282_checked :
    blockCheck w150D6Packet0282 w150D6Samples0282 MeshSide.shared 20000000 w150D6Charge0282 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0282_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0282 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0282 b :=
  blockPrices_sound w150D6Charge0282_checked w150D6Charge0282_columns hb

theorem w150D6Charge0282_peak :
    packetPeaks w150D6Packet0282 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0282_checked w150D6Charge0282_columns (by decide)

def w150D6Charge0283 : Component → Lanes × Lanes
  | .rough => (⟨14553347863524780000000, 0⟩, ⟨14553349602726700000000, 0⟩)
  | .score .first => (⟨0, 123143794912839849570770⟩, ⟨0, 123143780196507843888018⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 174640195232720400000000⟩, ⟨0, 174640174362297360000000⟩)
  | .residual .second => (⟨174640174362297360000000, 0⟩, ⟨174640195232720400000000, 0⟩)
  | .score .third => (⟨0, 49705360333651863094990⟩, ⟨0, 49705354393599539306766⟩)
  | .residual .third => (⟨49705354393599539306766, 0⟩, ⟨49705360333651863094990, 0⟩)
  | .score .fourth => (⟨68400787350618774689208, 0⟩, ⟨68400795524874059816120, 0⟩)
  | .residual .fourth => (⟨106239387011678585310792, 0⟩, ⟨106239399707846340183880, 0⟩)
  | .score .fifth => (⟨52172314219967420051736, 0⟩, ⟨52172320454834470102040, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0283_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0283 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0283_first hr
  · exact w150D6Samples0283_second hr
  · exact w150D6Samples0283_third hr
  · exact w150D6Samples0283_fourth hr
  · exact w150D6Samples0283_fifth hr

theorem w150D6Charge0283_checked :
    blockCheck w150D6Packet0283 w150D6Samples0283 MeshSide.shared 20000000 w150D6Charge0283 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0283_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0283 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0283 b :=
  blockPrices_sound w150D6Charge0283_checked w150D6Charge0283_columns hb

theorem w150D6Charge0283_peak :
    packetPeaks w150D6Packet0283 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0283_checked w150D6Charge0283_columns (by decide)

def w150D6Charge0284 : Component → Lanes × Lanes
  | .rough => (⟨108050277551019920000000, 0⟩, ⟨108050320427260500000000, 0⟩)
  | .score .first => (⟨0, 945025228432608053789250⟩, ⟨0, 945024853430212056977320⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1296603845127126000000000⟩, ⟨0, 1296603330612239040000000⟩)
  | .residual .second => (⟨1296603330612239040000000, 0⟩, ⟨1296603845127126000000000, 0⟩)
  | .score .third => (⟨0, 497032014217000436302500⟩, ⟨0, 497031816986079387099600⟩)
  | .residual .third => (⟨497031816986079387099600, 0⟩, ⟨497032014217000436302500, 0⟩)
  | .score .fourth => (⟨511438376592511975073040, 0⟩, ⟨511438579540207933288500, 0⟩)
  | .residual .fourth => (⟨785164954019727064926960, 0⟩, ⟨785165265586918066711500, 0⟩)
  | .score .fifth => (⟨531610531424150251283656, 0⟩, ⟨531610742376510178732650, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0284_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0284 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0284_first hr
  · exact w150D6Samples0284_second hr
  · exact w150D6Samples0284_third hr
  · exact w150D6Samples0284_fourth hr
  · exact w150D6Samples0284_fifth hr

theorem w150D6Charge0284_checked :
    blockCheck w150D6Packet0284 w150D6Samples0284 MeshSide.shared 20000000 w150D6Charge0284 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0284_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0284 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0284 b :=
  blockPrices_sound w150D6Charge0284_checked w150D6Charge0284_columns hb

theorem w150D6Charge0284_peak :
    packetPeaks w150D6Packet0284 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0284_checked w150D6Charge0284_columns (by decide)

def w150D6Charge0285 : Component → Lanes × Lanes
  | .rough => (⟨248873617824762060000000, 0⟩, ⟨248873869713530660000000, 0⟩)
  | .score .first => (⟨0, 2176690311022888746969610⟩, ⟨0, 2176688107963794201546510⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2986486436562367920000000⟩, ⟨0, 2986483413897144720000000⟩)
  | .residual .second => (⟨2986483413897144720000000, 0⟩, ⟨2986486436562367920000000, 0⟩)
  | .score .third => (⟨0, 1091217446172888687861464⟩, ⟨0, 1091216341736255353422024⟩)
  | .residual .third => (⟨1091216341736255353422024, 0⟩, ⟨1091217446172888687861464, 0⟩)
  | .score .fourth => (⟨1178002703573805774794220, 0⟩, ⟨1178003895848234073612420, 0⟩)
  | .residual .fourth => (⟨1808480710323338945205780, 0⟩, ⟨1808482540714133846387580, 0⟩)
  | .score .fifth => (⟨1138069662338371795980714, 0⟩, ⟨1138070814195962540209054, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0285_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0285 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0285_first hr
  · exact w150D6Samples0285_second hr
  · exact w150D6Samples0285_third hr
  · exact w150D6Samples0285_fourth hr
  · exact w150D6Samples0285_fifth hr

theorem w150D6Charge0285_checked :
    blockCheck w150D6Packet0285 w150D6Samples0285 MeshSide.shared 20000000 w150D6Charge0285 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0285_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0285 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0285 b :=
  blockPrices_sound w150D6Charge0285_checked w150D6Charge0285_columns hb

theorem w150D6Charge0285_peak :
    packetPeaks w150D6Packet0285 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0285_checked w150D6Charge0285_columns (by decide)

def w150D6Charge0286 : Component → Lanes × Lanes
  | .rough => (⟨87173184415064840000000, 0⟩, ⟨87173292571113640000000, 0⟩)
  | .score .first => (⟨0, 762431433793832416951940⟩, ⟨0, 762430487843886878417140⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1046079510853363680000000⟩, ⟨0, 1046078212980778080000000⟩)
  | .residual .second => (⟨1046078212980778080000000, 0⟩, ⟨1046079510853363680000000, 0⟩)
  | .score .third => (⟨0, 363446012191361033756312⟩, ⟨0, 363445561263290390249272⟩)
  | .residual .third => (⟨363445561263290390249272, 0⟩, ⟨363446012191361033756312, 0⟩)
  | .score .fourth => (⟨412620059199649764571080, 0⟩, ⟨412620571138677323416680, 0⟩)
  | .residual .fourth => (⟨633458153781128315428920, 0⟩, ⟨633458939714686356583320, 0⟩)
  | .score .fifth => (⟨368370732857601814124980, 0⟩, ⟨368371189896348611968580, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0286_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0286 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0286_first hr
  · exact w150D6Samples0286_second hr
  · exact w150D6Samples0286_third hr
  · exact w150D6Samples0286_fourth hr
  · exact w150D6Samples0286_fifth hr

theorem w150D6Charge0286_checked :
    blockCheck w150D6Packet0286 w150D6Samples0286 MeshSide.shared 20000000 w150D6Charge0286 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0286_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0286 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0286 b :=
  blockPrices_sound w150D6Charge0286_checked w150D6Charge0286_columns hb

theorem w150D6Charge0286_peak :
    packetPeaks w150D6Packet0286 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0286_checked w150D6Charge0286_columns (by decide)

def w150D6Charge0287 : Component → Lanes × Lanes
  | .rough => (⟨269839331264600000000, 0⟩, ⟨269839388359720000000, 0⟩)
  | .score .first => (⟨0, 2353830976571988877180⟩, ⟨0, 2353830478526603864900⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3238072660316640000000⟩, ⟨0, 3238071975175200000000⟩)
  | .residual .second => (⟨3238071975175200000000, 0⟩, ⟨3238072660316640000000, 0⟩)
  | .score .third => (⟨0, 1046147907218611376132⟩, ⟨0, 1046147685864936275260⟩)
  | .residual .third => (⟨1046147685864936275260, 0⟩, ⟨1046147907218611376132, 0⟩)
  | .score .fourth => (⟨1043379727972690261380, 0⟩, ⟨1043379948740695040316, 0⟩)
  | .residual .fourth => (⟨2194692247202509738620, 0⟩, ⟨2194692711575944959684, 0⟩)
  | .score .fifth => (⟨1112195692315976761600, 0⟩, ⟨1112195927644704485120, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0287_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0287 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0287_first hr
  · exact w150D6Samples0287_second hr
  · exact w150D6Samples0287_third hr
  · exact w150D6Samples0287_fourth hr
  · exact w150D6Samples0287_fifth hr

theorem w150D6Charge0287_checked :
    blockCheck w150D6Packet0287 w150D6Samples0287 MeshSide.shared 20000000 w150D6Charge0287 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0287_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0287 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0287 b :=
  blockPrices_sound w150D6Charge0287_checked w150D6Charge0287_columns hb

theorem w150D6Charge0287_peak :
    packetPeaks w150D6Packet0287 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0287_checked w150D6Charge0287_columns (by decide)

def w150D6Charge0288 : Component → Lanes × Lanes
  | .rough => (⟨1885871839335500000000, 0⟩, ⟨1885872078227240000000, 0⟩)
  | .score .first => (⟨0, 16450615836950590040060⟩, ⟨0, 16450613753078472343250⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 22630464938726880000000⟩, ⟨0, 22630462072026000000000⟩)
  | .residual .second => (⟨22630462072026000000000, 0⟩, ⟨22630464938726880000000, 0⟩)
  | .score .third => (⟨0, 6905202649864442144940⟩, ⟨0, 6905201775151944344250⟩)
  | .residual .third => (⟨6905201775151944344250, 0⟩, ⟨6905202649864442144940, 0⟩)
  | .score .fourth => (⟨7292044630764949585650, 0⟩, ⟨7292045554480545558972, 0⟩)
  | .residual .fourth => (⟨15338417441261050414350, 0⟩, ⟨15338419384246334441028, 0⟩)
  | .score .fifth => (⟨7118314910943236455300, 0⟩, ⟨7118315812651719223864, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0288_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0288 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0288_first hr
  · exact w150D6Samples0288_second hr
  · exact w150D6Samples0288_third hr
  · exact w150D6Samples0288_fourth hr
  · exact w150D6Samples0288_fifth hr

theorem w150D6Charge0288_checked :
    blockCheck w150D6Packet0288 w150D6Samples0288 MeshSide.shared 20000000 w150D6Charge0288 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0288_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0288 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0288 b :=
  blockPrices_sound w150D6Charge0288_checked w150D6Charge0288_columns hb

theorem w150D6Charge0288_peak :
    packetPeaks w150D6Packet0288 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0288_checked w150D6Charge0288_columns (by decide)

def w150D6ChargePage018 : Component → Lanes × Lanes
  | .rough => (⟨2833260750289505820000000, 0⟩, ⟨2833262046649166620000000, 0⟩)
  | .score .first => (⟨0, 23914400099469938415403038⟩, ⟨0, 23914389064316018924872582⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 33999144559789999440000000⟩, ⟨0, 33999129003474069840000000⟩)
  | .residual .second => (⟨33999129003474069840000000, 0⟩, ⟨33999144559789999440000000, 0⟩)
  | .score .third => (⟨0, 12408524670498970763516552⟩, ⟨0, 12408519072343475067948112⟩)
  | .residual .third => (⟨12408519072343475067948112, 0⟩, ⟨12408524670498970763516552, 0⟩)
  | .score .fourth => (⟨18384196787441133093564734, 0⟩, ⟨18384204578279866626493862, 0⟩)
  | .residual .fourth => (⟨15614932216032936746435266, 0⟩, ⟨15614939981510132813506138, 0⟩)
  | .score .fifth => (⟨12796993149646839244862898, 0⟩, ⟨12796998923532336923492066, 0⟩)
  | .residual .fifth => (⟨1167414726436583702, 0⟩, ⟨1167415254058695180, 0⟩)

theorem w150D6ChargePage018_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page018.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage018 b := by
  have h1 := w150D6Charge0273_price hb
  have h2 := w150D6Charge0274_price hb
  have h3 := w150D6Charge0275_price hb
  have h4 := w150D6Charge0276_price hb
  have h5 := w150D6Charge0277_price hb
  have h6 := w150D6Charge0278_price hb
  have h7 := w150D6Charge0279_price hb
  have h8 := w150D6Charge0280_price hb
  have h9 := w150D6Charge0281_price hb
  have h10 := w150D6Charge0282_price hb
  have h11 := w150D6Charge0283_price hb
  have h12 := w150D6Charge0284_price hb
  have h13 := w150D6Charge0285_price hb
  have h14 := w150D6Charge0286_price hb
  have h15 := w150D6Charge0287_price hb
  have h16 := w150D6Charge0288_price hb
  simp only [w150D6Page018, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage018_peak :
    packetPeaks (w150D6Page018.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page018, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0273_peak, w150D6Charge0274_peak, w150D6Charge0275_peak, w150D6Charge0276_peak, w150D6Charge0277_peak, w150D6Charge0278_peak, w150D6Charge0279_peak, w150D6Charge0280_peak, w150D6Charge0281_peak, w150D6Charge0282_peak, w150D6Charge0283_peak, w150D6Charge0284_peak, w150D6Charge0285_peak, w150D6Charge0286_peak, w150D6Charge0287_peak, w150D6Charge0288_peak]


end Goldbach.DS7.Finite
