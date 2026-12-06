import Goldbach.DoubleSieve7Data150DegreeD6Page009
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0027
import Goldbach.DoubleSieve7Data150SamplesD6Part0028
import Goldbach.DoubleSieve7Data150SamplesD6Part0029
import Goldbach.DoubleSieve7Data150SamplesD6Part0030

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0129 : Component → Lanes × Lanes
  | .rough => (⟨499939133700620520000000, 0⟩, ⟨499939356962332100000000, 0⟩)
  | .score .first => (⟨0, 3743974687790937081923070⟩, ⟨0, 3743973014427654700630428⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5999272283547985200000000⟩, ⟨0, 5999269604407446240000000⟩)
  | .residual .second => (⟨5999269604407446240000000, 0⟩, ⟨5999272283547985200000000, 0⟩)
  | .score .third => (⟨0, 2000210483950669917620742⟩, ⟨0, 2000209560163373505947796⟩)
  | .residual .third => (⟨2000209560163373505947796, 0⟩, ⟨2000210483950669917620742, 0⟩)
  | .score .fourth => (⟨4145721575454186138639756, 0⟩, ⟨4145723478972115029008178, 0⟩)
  | .residual .fourth => (⟨1853548028953260101360244, 0⟩, ⟨1853548804575870170991822, 0⟩)
  | .score .fifth => (⟨2267379549080095444622784, 0⟩, ⟨2267380590286361171832596, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0129_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0129 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0129_first hr
  · exact w150D6Samples0129_second hr
  · exact w150D6Samples0129_third hr
  · exact w150D6Samples0129_fourth hr
  · exact w150D6Samples0129_fifth hr

theorem w150D6Charge0129_checked :
    blockCheck w150D6Packet0129 w150D6Samples0129 MeshSide.shared 20000000 w150D6Charge0129 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0129_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0129 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0129 b :=
  blockPrices_sound w150D6Charge0129_checked w150D6Charge0129_columns hb

theorem w150D6Charge0129_peak :
    packetPeaks w150D6Packet0129 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0129_checked w150D6Charge0129_columns (by decide)

def w150D6Charge0130 : Component → Lanes × Lanes
  | .rough => (⟨612014085876267380000000, 0⟩, ⟨612014206532277280000000, 0⟩)
  | .score .first => (⟨0, 4566570869464253691692592⟩, ⟨0, 4566569969184139024007982⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7344170478387327360000000⟩, ⟨0, 7344169030515208560000000⟩)
  | .residual .second => (⟨7344169030515208560000000, 0⟩, ⟨7344170478387327360000000, 0⟩)
  | .score .third => (⟨0, 2080851545885037373069584⟩, ⟨0, 2080851135653964236217114⟩)
  | .residual .third => (⟨2080851135653964236217114, 0⟩, ⟨2080851545885037373069584, 0⟩)
  | .score .fourth => (⟨4447305805046893397639574, 0⟩, ⟨4447306681814578366495344, 0⟩)
  | .residual .fourth => (⟨2896863225468315162360426, 0⟩, ⟨2896863796572748993504656, 0⟩)
  | .score .fifth => (⟨2430713822756410906506416, 0⟩, ⟨2430714301961445285172096, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0130_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0130 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0130_first hr
  · exact w150D6Samples0130_second hr
  · exact w150D6Samples0130_third hr
  · exact w150D6Samples0130_fourth hr
  · exact w150D6Samples0130_fifth hr

theorem w150D6Charge0130_checked :
    blockCheck w150D6Packet0130 w150D6Samples0130 MeshSide.shared 20000000 w150D6Charge0130 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0130_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0130 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0130 b :=
  blockPrices_sound w150D6Charge0130_checked w150D6Charge0130_columns hb

theorem w150D6Charge0130_peak :
    packetPeaks w150D6Packet0130 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0130_checked w150D6Charge0130_columns (by decide)

def w150D6Charge0131 : Component → Lanes × Lanes
  | .rough => (⟨643574134882490520000000, 0⟩, ⟨643574235915956440000000, 0⟩)
  | .score .first => (⟨0, 4787205651553633160781836⟩, ⟨0, 4787204900019541122583788⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7722890830991477280000000⟩, ⟨0, 7722889618589886240000000⟩)
  | .residual .second => (⟨7722889618589886240000000, 0⟩, ⟨7722890830991477280000000, 0⟩)
  | .score .third => (⟨0, 1861418129004787718845720⟩, ⟨0, 1861417836784380803372760⟩)
  | .residual .third => (⟨1861417836784380803372760, 0⟩, ⟨1861418129004787718845720, 0⟩)
  | .score .fourth => (⟨4118878067263094669946912, 0⟩, ⟨4118878713877842345356064, 0⟩)
  | .residual .fourth => (⟨3604011551326791570053088, 0⟩, ⟨3604012117113634934643936, 0⟩)
  | .score .fifth => (⟨2249578184976567540428556, 0⟩, ⟨2249578538133521133202732, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0131_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0131 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0131_first hr
  · exact w150D6Samples0131_second hr
  · exact w150D6Samples0131_third hr
  · exact w150D6Samples0131_fourth hr
  · exact w150D6Samples0131_fifth hr

theorem w150D6Charge0131_checked :
    blockCheck w150D6Packet0131 w150D6Samples0131 MeshSide.shared 20000000 w150D6Charge0131 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0131_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0131 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0131 b :=
  blockPrices_sound w150D6Charge0131_checked w150D6Charge0131_columns hb

theorem w150D6Charge0131_peak :
    packetPeaks w150D6Packet0131 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0131_checked w150D6Charge0131_columns (by decide)

def w150D6Charge0132 : Component → Lanes × Lanes
  | .rough => (⟨435221848739589920000000, 0⟩, ⟨435222068480162600000000, 0⟩)
  | .score .first => (⟨0, 3227341330864906094397740⟩, ⟨0, 3227339701402882822909808⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5222664821761951200000000⟩, ⟨0, 5222662184875079040000000⟩)
  | .residual .second => (⟨5222662184875079040000000, 0⟩, ⟨5222664821761951200000000, 0⟩)
  | .score .third => (⟨0, 1037839553594613275325820⟩, ⟨0, 1037839029596695032743344⟩)
  | .residual .third => (⟨1037839029596695032743344, 0⟩, ⟨1037839553594613275325820, 0⟩)
  | .score .fourth => (⟨2408229985760688874383888, 0⟩, ⟨2408231201659747592905140, 0⟩)
  | .residual .fourth => (⟨2814432199114390165616112, 0⟩, ⟨2814433620102203607094860, 0⟩)
  | .score .fifth => (⟨1314033730793225351227808, 0⟩, ⟨1314034394239983278375240, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0132_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0132 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0132_first hr
  · exact w150D6Samples0132_second hr
  · exact w150D6Samples0132_third hr
  · exact w150D6Samples0132_fourth hr
  · exact w150D6Samples0132_fifth hr

theorem w150D6Charge0132_checked :
    blockCheck w150D6Packet0132 w150D6Samples0132 MeshSide.shared 20000000 w150D6Charge0132 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0132_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0132 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0132 b :=
  blockPrices_sound w150D6Charge0132_checked w150D6Charge0132_columns hb

theorem w150D6Charge0132_peak :
    packetPeaks w150D6Packet0132 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0132_checked w150D6Charge0132_columns (by decide)

def w150D6Charge0133 : Component → Lanes × Lanes
  | .rough => (⟨304580722271536600000000, 0⟩, ⟨304580765414130820000000, 0⟩)
  | .score .first => (⟨0, 2392132101318919461853230⟩, ⟨0, 2392131762483391133214900⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3654969184969569840000000⟩, ⟨0, 3654968667258439200000000⟩)
  | .residual .second => (⟨3654968667258439200000000, 0⟩, ⟨3654969184969569840000000, 0⟩)
  | .score .third => (⟨0, 1215981718854708314973578⟩, ⟨0, 1215981546615972871002140⟩)
  | .residual .third => (⟨1215981546615972871002140, 0⟩, ⟨1215981718854708314973578, 0⟩)
  | .score .fourth => (⟨1959471069695717225861060, 0⟩, ⟨1959471347246655496821062, 0⟩)
  | .residual .fourth => (⟨1695497597562721974138940, 0⟩, ⟨1695497837722914343178938, 0⟩)
  | .score .fifth => (⟨1382300804445351465337160, 0⟩, ⟨1382301000242518966303532, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0133_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0133 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0133_first hr
  · exact w150D6Samples0133_second hr
  · exact w150D6Samples0133_third hr
  · exact w150D6Samples0133_fourth hr
  · exact w150D6Samples0133_fifth hr

theorem w150D6Charge0133_checked :
    blockCheck w150D6Packet0133 w150D6Samples0133 MeshSide.shared 20000000 w150D6Charge0133 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0133_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0133 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0133 b :=
  blockPrices_sound w150D6Charge0133_checked w150D6Charge0133_columns hb

theorem w150D6Charge0133_peak :
    packetPeaks w150D6Packet0133 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0133_checked w150D6Charge0133_columns (by decide)

def w150D6Charge0134 : Component → Lanes × Lanes
  | .rough => (⟨457607685534976060000000, 0⟩, ⟨457607836407838920000000, 0⟩)
  | .score .first => (⟨0, 3593983992383460313600380⟩, ⟨0, 3593982807450400031295090⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5491294036894067040000000⟩, ⟨0, 5491292226419712720000000⟩)
  | .residual .second => (⟨5491292226419712720000000, 0⟩, ⟨5491294036894067040000000, 0⟩)
  | .score .third => (⟨0, 1714271760590537081492172⟩, ⟨0, 1714271195396788935451146⟩)
  | .residual .third => (⟨1714271195396788935451146, 0⟩, ⟨1714271760590537081492172, 0⟩)
  | .score .fourth => (⟨3004959758630406527862744, 0⟩, ⟨3004960749363070979609808, 0⟩)
  | .residual .fourth => (⟨2486332467789306192137256, 0⟩, ⟨2486333287530996060390192, 0⟩)
  | .score .fifth => (⟨1927465445120687736575668, 0⟩, ⟨1927466080604397825740376, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0134_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0134 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0134_first hr
  · exact w150D6Samples0134_second hr
  · exact w150D6Samples0134_third hr
  · exact w150D6Samples0134_fourth hr
  · exact w150D6Samples0134_fifth hr

theorem w150D6Charge0134_checked :
    blockCheck w150D6Packet0134 w150D6Samples0134 MeshSide.shared 20000000 w150D6Charge0134 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0134_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0134 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0134 b :=
  blockPrices_sound w150D6Charge0134_checked w150D6Charge0134_columns hb

theorem w150D6Charge0134_peak :
    packetPeaks w150D6Packet0134 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0134_checked w150D6Charge0134_columns (by decide)

def w150D6Charge0135 : Component → Lanes × Lanes
  | .rough => (⟨312232970161485040000000, 0⟩, ⟨312233311103503700000000, 0⟩)
  | .score .first => (⟨0, 2445028650639883634615650⟩, ⟨0, 2445025980799817933363480⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3746799733242044400000000⟩, ⟨0, 3746795641937820480000000⟩)
  | .residual .second => (⟨3746795641937820480000000, 0⟩, ⟨3746799733242044400000000, 0⟩)
  | .score .third => (⟨0, 1088014627877477725196220⟩, ⟨0, 1088013439823896096975824⟩)
  | .residual .third => (⟨1088013439823896096975824, 0⟩, ⟨1088014627877477725196220, 0⟩)
  | .score .fourth => (⟨1738098657367962315180896, 0⟩, ⟨1738100555280487590087880, 0⟩)
  | .residual .fourth => (⟨2008696984569858164819104, 0⟩, ⟨2008699177961556809912120, 0⟩)
  | .score .fifth => (⟨1268338627236436214215688, 0⟩, ⟨1268340012195659741422390, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0135_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0135 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0135_first hr
  · exact w150D6Samples0135_second hr
  · exact w150D6Samples0135_third hr
  · exact w150D6Samples0135_fourth hr
  · exact w150D6Samples0135_fifth hr

theorem w150D6Charge0135_checked :
    blockCheck w150D6Packet0135 w150D6Samples0135 MeshSide.shared 20000000 w150D6Charge0135 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0135_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0135 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0135 b :=
  blockPrices_sound w150D6Charge0135_checked w150D6Charge0135_columns hb

theorem w150D6Charge0135_peak :
    packetPeaks w150D6Packet0135 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0135_checked w150D6Charge0135_columns (by decide)

def w150D6Charge0136 : Component → Lanes × Lanes
  | .rough => (⟨770499291579656740000000, 0⟩, ⟨770499500475029520000000, 0⟩)
  | .score .first => (⟨0, 6033607840582599051963240⟩, ⟨0, 6033606204770040718345130⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9245994005700354240000000⟩, ⟨0, 9245991498955880880000000⟩)
  | .residual .second => (⟨9245991498955880880000000, 0⟩, ⟨9245994005700354240000000, 0⟩)
  | .score .third => (⟨0, 2495237051704967329539936⟩, ⟨0, 2495236375204237907886232⟩)
  | .residual .third => (⟨2495236375204237907886232, 0⟩, ⟨2495237051704967329539936, 0⟩)
  | .score .fourth => (⟨4391850353850005422043418, 0⟩, ⟨4391851544554820971668264, 0⟩)
  | .residual .fourth => (⟨4854141145105875457956582, 0⟩, ⟨4854142461145533268331736, 0⟩)
  | .score .fifth => (⟨2878454291412099881028526, 0⟩, ⟨2878455071809679484198648, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0136_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0136 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0136_first hr
  · exact w150D6Samples0136_second hr
  · exact w150D6Samples0136_third hr
  · exact w150D6Samples0136_fourth hr
  · exact w150D6Samples0136_fifth hr

theorem w150D6Charge0136_checked :
    blockCheck w150D6Packet0136 w150D6Samples0136 MeshSide.shared 20000000 w150D6Charge0136 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0136_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0136 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0136 b :=
  blockPrices_sound w150D6Charge0136_checked w150D6Charge0136_columns hb

theorem w150D6Charge0136_peak :
    packetPeaks w150D6Packet0136 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0136_checked w150D6Charge0136_columns (by decide)

def w150D6Charge0137 : Component → Lanes × Lanes
  | .rough => (⟨36189630927880280000000, 0⟩, ⟨36189645617637400000000, 0⟩)
  | .score .first => (⟨0, 282557805614713483886500⟩, ⟨0, 282557690921533542455300⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 434275747411648800000000⟩, ⟨0, 434275571134563360000000⟩)
  | .residual .second => (⟨434275571134563360000000, 0⟩, ⟨434275747411648800000000, 0⟩)
  | .score .third => (⟨0, 107733980206115755198420⟩, ⟨0, 107733936475762064543924⟩)
  | .residual .third => (⟨107733936475762064543924, 0⟩, ⟨107733980206115755198420, 0⟩)
  | .score .fourth => (⟨170091471641933604917596, 0⟩, ⟨170091540683875800533180, 0⟩)
  | .residual .fourth => (⟨264184099492629755082404, 0⟩, ⟨264184206727772999466820, 0⟩)
  | .score .fifth => (⟨129773729322704042046304, 0⟩, ⟨129773781999244681716320, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0137_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0137 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0137_first hr
  · exact w150D6Samples0137_second hr
  · exact w150D6Samples0137_third hr
  · exact w150D6Samples0137_fourth hr
  · exact w150D6Samples0137_fifth hr

theorem w150D6Charge0137_checked :
    blockCheck w150D6Packet0137 w150D6Samples0137 MeshSide.shared 20000000 w150D6Charge0137 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0137_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0137 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0137 b :=
  blockPrices_sound w150D6Charge0137_checked w150D6Charge0137_columns hb

theorem w150D6Charge0137_peak :
    packetPeaks w150D6Packet0137 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0137_checked w150D6Charge0137_columns (by decide)

def w150D6Charge0138 : Component → Lanes × Lanes
  | .rough => (⟨527572758104964820000000, 0⟩, ⟨527572904715467920000000, 0⟩)
  | .score .first => (⟨0, 4119129649214697090314200⟩, ⟨0, 4119128504524238562701950⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6330874856585615040000000⟩, ⟨0, 6330873097259577840000000⟩)
  | .residual .second => (⟨6330873097259577840000000, 0⟩, ⟨6330874856585615040000000, 0⟩)
  | .score .third => (⟨0, 1440682635087929551504040⟩, ⟨0, 1440682234727706253853090⟩)
  | .residual .third => (⟨1440682234727706253853090, 0⟩, ⟨1440682635087929551504040, 0⟩)
  | .score .fourth => (⟨2549937987086292558133980, 0⟩, ⟨2549938695704555000984880, 0⟩)
  | .residual .fourth => (⟨3780935110173285281866020, 0⟩, ⟨3780936160881060039015120, 0⟩)
  | .score .fifth => (⟨1719682493192040586849840, 0⟩, ⟨1719682971085395817647040, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0138_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0138 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0138_first hr
  · exact w150D6Samples0138_second hr
  · exact w150D6Samples0138_third hr
  · exact w150D6Samples0138_fourth hr
  · exact w150D6Samples0138_fifth hr

theorem w150D6Charge0138_checked :
    blockCheck w150D6Packet0138 w150D6Samples0138 MeshSide.shared 20000000 w150D6Charge0138 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0138_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0138 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0138 b :=
  blockPrices_sound w150D6Charge0138_checked w150D6Charge0138_columns hb

theorem w150D6Charge0138_peak :
    packetPeaks w150D6Packet0138 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0138_checked w150D6Charge0138_columns (by decide)

def w150D6Charge0139 : Component → Lanes × Lanes
  | .rough => (⟨34192777140132300000000, 0⟩, ⟨34192781666599840000000, 0⟩)
  | .score .first => (⟨0, 281170050871825312166864⟩, ⟨0, 281170013650311107761830⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 410313379999198080000000⟩, ⟨0, 410313325681587600000000⟩)
  | .residual .second => (⟨410313325681587600000000, 0⟩, ⟨410313379999198080000000, 0⟩)
  | .score .third => (⟨0, 139401515813003885811488⟩, ⟨0, 139401497358920725600860⟩)
  | .residual .third => (⟨139401497358920725600860, 0⟩, ⟨139401515813003885811488, 0⟩)
  | .score .fourth => (⟨161846012394252108776160, 0⟩, ⟨161846033819558353385728, 0⟩)
  | .residual .fourth => (⟨248467313287335491223840, 0⟩, ⟨248467346179639726614272, 0⟩)
  | .score .fifth => (⟨158273718583259072720430, 0⟩, ⟨158273739535662168441744, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0139_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0139 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0139_first hr
  · exact w150D6Samples0139_second hr
  · exact w150D6Samples0139_third hr
  · exact w150D6Samples0139_fourth hr
  · exact w150D6Samples0139_fifth hr

theorem w150D6Charge0139_checked :
    blockCheck w150D6Packet0139 w150D6Samples0139 MeshSide.shared 20000000 w150D6Charge0139 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0139_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0139 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0139 b :=
  blockPrices_sound w150D6Charge0139_checked w150D6Charge0139_columns hb

theorem w150D6Charge0139_peak :
    packetPeaks w150D6Packet0139 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0139_checked w150D6Charge0139_columns (by decide)

def w150D6Charge0140 : Component → Lanes × Lanes
  | .rough => (⟨318543323025979820000000, 0⟩, ⟨318543737923013020000000, 0⟩)
  | .score .first => (⟨0, 2619411309381819542828942⟩, ⟨0, 2619407897649452492803222⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3822524855076156240000000⟩, ⟨0, 3822519876311757840000000⟩)
  | .residual .second => (⟨3822519876311757840000000, 0⟩, ⟨3822524855076156240000000, 0⟩)
  | .score .third => (⟨0, 1220269196515787447882688⟩, ⟨0, 1220267607138854029372608⟩)
  | .residual .third => (⟨1220267607138854029372608, 0⟩, ⟨1220269196515787447882688, 0⟩)
  | .score .fourth => (⟨1550246030229152775548950, 0⟩, ⟨1550248049397134581575950, 0⟩)
  | .residual .fourth => (⟨2272273846082605064451050, 0⟩, ⟨2272276805679021658424050, 0⟩)
  | .score .fifth => (⟨1370545166071873096556926, 0⟩, ⟨1370546951182663892961686, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0140_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0140 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0140_first hr
  · exact w150D6Samples0140_second hr
  · exact w150D6Samples0140_third hr
  · exact w150D6Samples0140_fourth hr
  · exact w150D6Samples0140_fifth hr

theorem w150D6Charge0140_checked :
    blockCheck w150D6Packet0140 w150D6Samples0140 MeshSide.shared 20000000 w150D6Charge0140 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0140_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0140 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0140 b :=
  blockPrices_sound w150D6Charge0140_checked w150D6Charge0140_columns hb

theorem w150D6Charge0140_peak :
    packetPeaks w150D6Packet0140 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0140_checked w150D6Charge0140_columns (by decide)

def w150D6Charge0141 : Component → Lanes × Lanes
  | .rough => (⟨467667525945831280000000, 0⟩, ⟨467667800320182100000000, 0⟩)
  | .score .first => (⟨0, 3845670717559263695250410⟩, ⟨0, 3845668461356450768188088⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5612013603842185200000000⟩, ⟨0, 5612010311349975360000000⟩)
  | .residual .second => (⟨5612010311349975360000000, 0⟩, ⟨5612013603842185200000000, 0⟩)
  | .score .third => (⟨0, 1676411630984411351411260⟩, ⟨0, 1676410647456461290412368⟩)
  | .residual .third => (⟨1676410647456461290412368, 0⟩, ⟨1676411630984411351411260, 0⟩)
  | .score .fourth => (⟨2338340342200806885821424, 0⟩, ⟨2338341714074152357056180, 0⟩)
  | .residual .fourth => (⟨3273669969149168474178576, 0⟩, ⟨3273671889768032842943820, 0⟩)
  | .score .fifth => (⟨1859546397844940550089560, 0⟩, ⟨1859547488816212708660450, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0141_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0141 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0141_first hr
  · exact w150D6Samples0141_second hr
  · exact w150D6Samples0141_third hr
  · exact w150D6Samples0141_fourth hr
  · exact w150D6Samples0141_fifth hr

theorem w150D6Charge0141_checked :
    blockCheck w150D6Packet0141 w150D6Samples0141 MeshSide.shared 20000000 w150D6Charge0141 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0141_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0141 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0141 b :=
  blockPrices_sound w150D6Charge0141_checked w150D6Charge0141_columns hb

theorem w150D6Charge0141_peak :
    packetPeaks w150D6Packet0141 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0141_checked w150D6Charge0141_columns (by decide)

def w150D6Charge0142 : Component → Lanes × Lanes
  | .rough => (⟨4350748543569540000000, 0⟩, ⟨4350749627146320000000, 0⟩)
  | .score .first => (⟨0, 35676169131422922446232⟩, ⟨0, 35676160246087800204654⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 52208995525755840000000⟩, ⟨0, 52208982522834480000000⟩)
  | .residual .second => (⟨52208982522834480000000, 0⟩, ⟨52208995525755840000000, 0⟩)
  | .score .third => (⟨0, 14457898207551610072872⟩, ⟨0, 14457894606737008479234⟩)
  | .residual .third => (⟨14457894606737008479234, 0⟩, ⟨14457898207551610072872, 0⟩)
  | .score .fourth => (⟨17403019408619712703332, 0⟩, ⟨17403023742933117448656, 0⟩)
  | .residual .fourth => (⟨34805963114214767296668, 0⟩, ⟨34805971782822722551344, 0⟩)
  | .score .fifth => (⟨16647362258278963290156, 0⟩, ⟨16647366404391985147248, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0142_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0142 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0142_first hr
  · exact w150D6Samples0142_second hr
  · exact w150D6Samples0142_third hr
  · exact w150D6Samples0142_fourth hr
  · exact w150D6Samples0142_fifth hr

theorem w150D6Charge0142_checked :
    blockCheck w150D6Packet0142 w150D6Samples0142 MeshSide.shared 20000000 w150D6Charge0142 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0142_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0142 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0142 b :=
  blockPrices_sound w150D6Charge0142_checked w150D6Charge0142_columns hb

theorem w150D6Charge0142_peak :
    packetPeaks w150D6Packet0142 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0142_checked w150D6Charge0142_columns (by decide)

def w150D6Charge0143 : Component → Lanes × Lanes
  | .rough => (⟨249944472732495440000000, 0⟩, ⟨249944538814193440000000, 0⟩)
  | .score .first => (⟨0, 2049546492993534160386544⟩, ⟨0, 2049545951123273543726744⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2999334465770321280000000⟩, ⟨0, 2999333672789945280000000⟩)
  | .residual .second => (⟨2999333672789945280000000, 0⟩, ⟨2999334465770321280000000, 0⟩)
  | .score .third => (⟨0, 769061424907840237210352⟩, ⟨0, 769061221579193548956952⟩)
  | .residual .third => (⟨769061221579193548956952, 0⟩, ⟨769061424907840237210352, 0⟩)
  | .score .fourth => (⟨1033105261974107242723704, 0⟩, ⟨1033105535112173380515504, 0⟩)
  | .residual .fourth => (⟨1966228410815838037276296, 0⟩, ⟨1966228930658147899484496, 0⟩)
  | .score .fifth => (⟨874804804752526749515504, 0⟩, ⟨874805036038245071742304, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0143_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0143 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0143_first hr
  · exact w150D6Samples0143_second hr
  · exact w150D6Samples0143_third hr
  · exact w150D6Samples0143_fourth hr
  · exact w150D6Samples0143_fifth hr

theorem w150D6Charge0143_checked :
    blockCheck w150D6Packet0143 w150D6Samples0143 MeshSide.shared 20000000 w150D6Charge0143 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0143_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0143 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0143 b :=
  blockPrices_sound w150D6Charge0143_checked w150D6Charge0143_columns hb

theorem w150D6Charge0143_peak :
    packetPeaks w150D6Packet0143 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0143_checked w150D6Charge0143_columns (by decide)

def w150D6Charge0144 : Component → Lanes × Lanes
  | .rough => (⟨13054458276065540000000, 0⟩, ⟨13054460272376820000000, 0⟩)
  | .score .first => (⟨0, 112168004789988809671614⟩, ⟨0, 112167987637058045374358⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 156653523268521840000000⟩, ⟨0, 156653499312786480000000⟩)
  | .residual .second => (⟨156653499312786480000000, 0⟩, ⟨156653523268521840000000, 0⟩)
  | .score .third => (⟨0, 44720709348530167760978⟩, ⟨0, 44720702500782438137018⟩)
  | .residual .third => (⟨44720702500782438137018, 0⟩, ⟨44720709348530167760978, 0⟩)
  | .score .fourth => (⟨44801847474296515663924, 0⟩, ⟨44801854320613031947748, 0⟩)
  | .residual .fourth => (⟨111851651838489964336076, 0⟩, ⟨111851668947908808052252, 0⟩)
  | .score .fifth => (⟨48874015653602187358312, 0⟩, ⟨48874023139405916380360, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0144_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0144 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0144_first hr
  · exact w150D6Samples0144_second hr
  · exact w150D6Samples0144_third hr
  · exact w150D6Samples0144_fourth hr
  · exact w150D6Samples0144_fifth hr

theorem w150D6Charge0144_checked :
    blockCheck w150D6Packet0144 w150D6Samples0144 MeshSide.shared 20000000 w150D6Charge0144 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0144_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0144 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0144 b :=
  blockPrices_sound w150D6Charge0144_checked w150D6Charge0144_columns hb

theorem w150D6Charge0144_peak :
    packetPeaks w150D6Packet0144 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0144_checked w150D6Charge0144_columns (by decide)

def w150D6ChargePage009 : Component → Lanes × Lanes
  | .rough => (⟨5687185567443541800000000, 0⟩, ⟨5687187900247848240000000, 0⟩)
  | .score .first => (⟨0, 44135175324155857507779044⟩, ⟨0, 44135157007646273349566752⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 68246254802974178880000000⟩, ⟨0, 68246226809322501600000000⟩)
  | .residual .second => (⟨68246226809322501600000000, 0⟩, ⟨68246254802974178880000000, 0⟩)
  | .score .third => (⟨0, 18906563862533968742915870⟩, ⟨0, 18906555861083726748952410⟩)
  | .residual .third => (⟨18906555861083726748952410, 0⟩, ⟨18906563862533968742915870, 0⟩)
  | .score .fourth => (⟨34080287245478415975847318, 0⟩, ⟨34080300719624313995399566, 0⟩)
  | .residual .fourth => (⟨34165939563844085624152682, 0⟩, ⟨34165954083349864884600434, 0⟩)
  | .score .fifth => (⟨21896412143500099788369638, 0⟩, ⟨21896421347674789128944762, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage009_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page009.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage009 b := by
  have h1 := w150D6Charge0129_price hb
  have h2 := w150D6Charge0130_price hb
  have h3 := w150D6Charge0131_price hb
  have h4 := w150D6Charge0132_price hb
  have h5 := w150D6Charge0133_price hb
  have h6 := w150D6Charge0134_price hb
  have h7 := w150D6Charge0135_price hb
  have h8 := w150D6Charge0136_price hb
  have h9 := w150D6Charge0137_price hb
  have h10 := w150D6Charge0138_price hb
  have h11 := w150D6Charge0139_price hb
  have h12 := w150D6Charge0140_price hb
  have h13 := w150D6Charge0141_price hb
  have h14 := w150D6Charge0142_price hb
  have h15 := w150D6Charge0143_price hb
  have h16 := w150D6Charge0144_price hb
  simp only [w150D6Page009, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage009_peak :
    packetPeaks (w150D6Page009.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page009, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0129_peak, w150D6Charge0130_peak, w150D6Charge0131_peak, w150D6Charge0132_peak, w150D6Charge0133_peak, w150D6Charge0134_peak, w150D6Charge0135_peak, w150D6Charge0136_peak, w150D6Charge0137_peak, w150D6Charge0138_peak, w150D6Charge0139_peak, w150D6Charge0140_peak, w150D6Charge0141_peak, w150D6Charge0142_peak, w150D6Charge0143_peak, w150D6Charge0144_peak]


end Goldbach.DS7.Finite
