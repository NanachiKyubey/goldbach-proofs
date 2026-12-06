import Goldbach.DoubleSieve7Data150DegreeD6Page014
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0055
import Goldbach.DoubleSieve7Data150SamplesD6Part0056
import Goldbach.DoubleSieve7Data150SamplesD6Part0057
import Goldbach.DoubleSieve7Data150SamplesD6Part0058

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0209 : Component → Lanes × Lanes
  | .rough => (⟨11071592617301920000000, 0⟩, ⟨11071598066333920000000, 0⟩)
  | .score .first => (⟨0, 105265396399009392282064⟩, ⟨0, 105265344591265827687664⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 132859176796007040000000⟩, ⟨0, 132859111407623040000000⟩)
  | .residual .second => (⟨132859111407623040000000, 0⟩, ⟨132859176796007040000000, 0⟩)
  | .score .third => (⟨0, 56209705120556729164368⟩, ⟨0, 56209677456214140371568⟩)
  | .residual .third => (⟨56209677456214140371568, 0⟩, ⟨56209705120556729164368, 0⟩)
  | .score .fourth => (⟨19190786739425855614544, 0⟩, ⟨19190796184427551656944, 0⟩)
  | .residual .fourth => (⟨113668324668197184385456, 0⟩, ⟨113668380611579488343056, 0⟩)
  | .score .fifth => (⟨61272721188743355308336, 0⟩, ⟨61272751344930457313936, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0209_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0209 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0209_first hr
  · exact w150D6Samples0209_second hr
  · exact w150D6Samples0209_third hr
  · exact w150D6Samples0209_fourth hr
  · exact w150D6Samples0209_fifth hr

theorem w150D6Charge0209_checked :
    blockCheck w150D6Packet0209 w150D6Samples0209 MeshSide.shared 20000000 w150D6Charge0209 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0209_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0209 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0209 b :=
  blockPrices_sound w150D6Charge0209_checked w150D6Charge0209_columns hb

theorem w150D6Charge0209_peak :
    packetPeaks w150D6Packet0209 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0209_checked w150D6Charge0209_columns (by decide)

def w150D6Charge0210 : Component → Lanes × Lanes
  | .rough => (⟨572965704305500000000, 0⟩, ⟨572965968583140000000, 0⟩)
  | .score .first => (⟨0, 5447586648710223853638⟩, ⟨0, 5447584136038578141850⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6875591622997680000000⟩, ⟨0, 6875588451666000000000⟩)
  | .residual .second => (⟨6875588451666000000000, 0⟩, ⟨6875591622997680000000, 0⟩)
  | .score .third => (⟨0, 2908906911650266935606⟩, ⟨0, 2908905569931743073450⟩)
  | .residual .third => (⟨2908905569931743073450, 0⟩, ⟨2908906911650266935606, 0⟩)
  | .score .fourth => (⟨993141910148366856350, 0⟩, ⟨993142368230234980098, 0⟩)
  | .residual .fourth => (⟨5882446541517633143650, 0⟩, ⟨5882449254767445019902, 0⟩)
  | .score .fifth => (⟨3170923015696929945650, 0⟩, ⟨3170924478269724290862, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0210_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0210 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0210_first hr
  · exact w150D6Samples0210_second hr
  · exact w150D6Samples0210_third hr
  · exact w150D6Samples0210_fourth hr
  · exact w150D6Samples0210_fifth hr

theorem w150D6Charge0210_checked :
    blockCheck w150D6Packet0210 w150D6Samples0210 MeshSide.shared 20000000 w150D6Charge0210 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0210_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0210 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0210 b :=
  blockPrices_sound w150D6Charge0210_checked w150D6Charge0210_columns hb

theorem w150D6Charge0210_peak :
    packetPeaks w150D6Packet0210 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0210_checked w150D6Charge0210_columns (by decide)

def w150D6Charge0211 : Component → Lanes × Lanes
  | .rough => (⟨423400411074420000000, 0⟩, ⟨423400573548740000000, 0⟩)
  | .score .first => (⟨0, 4136299744472482368774⟩, ⟨0, 4136298157222652576142⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5080806882584880000000⟩, ⟨0, 5080804932893040000000⟩)
  | .residual .second => (⟨5080804932893040000000, 0⟩, ⟨5080806882584880000000, 0⟩)
  | .score .third => (⟨0, 2260309693290619897462⟩, ⟨0, 2260308825926937962046⟩)
  | .residual .third => (⟨2260308825926937962046, 0⟩, ⟨2260309693290619897462, 0⟩)
  | .score .fourth => (⟨225814554620663542794, 0⟩, ⟨225814641274018732018, 0⟩)
  | .residual .fourth => (⟨4854990378272376457206, 0⟩, ⟨4854992241310861267982, 0⟩)
  | .score .fifth => (⟨2435935485800771807814, 0⟩, ⟨2435936420558866668958, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0211_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0211 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0211_first hr
  · exact w150D6Samples0211_second hr
  · exact w150D6Samples0211_third hr
  · exact w150D6Samples0211_fourth hr
  · exact w150D6Samples0211_fifth hr

theorem w150D6Charge0211_checked :
    blockCheck w150D6Packet0211 w150D6Samples0211 MeshSide.shared 20000000 w150D6Charge0211 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0211_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0211 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0211 b :=
  blockPrices_sound w150D6Charge0211_checked w150D6Charge0211_columns hb

theorem w150D6Charge0211_peak :
    packetPeaks w150D6Packet0211 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0211_checked w150D6Charge0211_columns (by decide)

def w150D6Charge0212 : Component → Lanes × Lanes
  | .rough => (⟨260587655689320000000, 0⟩, ⟨260587675478280000000, 0⟩)
  | .score .first => (⟨0, 2545742265909822263628⟩, ⟨0, 2545742072586819639132⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3127052105739360000000⟩, ⟨0, 3127051868271840000000⟩)
  | .residual .second => (⟨3127051868271840000000, 0⟩, ⟨3127052105739360000000, 0⟩)
  | .score .third => (⟨0, 1391138523736134161964⟩, ⟨0, 1391138418093438089916⟩)
  | .residual .third => (⟨1391138418093438089916, 0⟩, ⟨1391138523736134161964, 0⟩)
  | .score .fourth => (⟨138980699758422464724, 0⟩, ⟨138980710312581298596, 0⟩)
  | .residual .fourth => (⟨2988071168513417535276, 0⟩, ⟨2988071395426778701404, 0⟩)
  | .score .fifth => (⟨1499230281908430301644, 0⟩, ⟨1499230395759594897276, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0212_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0212 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0212_first hr
  · exact w150D6Samples0212_second hr
  · exact w150D6Samples0212_third hr
  · exact w150D6Samples0212_fourth hr
  · exact w150D6Samples0212_fifth hr

theorem w150D6Charge0212_checked :
    blockCheck w150D6Packet0212 w150D6Samples0212 MeshSide.shared 20000000 w150D6Charge0212 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0212_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0212 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0212 b :=
  blockPrices_sound w150D6Charge0212_checked w150D6Charge0212_columns hb

theorem w150D6Charge0212_peak :
    packetPeaks w150D6Packet0212 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0212_checked w150D6Charge0212_columns (by decide)

def w150D6Charge0213 : Component → Lanes × Lanes
  | .rough => (⟨423395004905060000000, 0⟩, ⟨423395168195940000000, 0⟩)
  | .score .first => (⟨0, 4136246938310180725494⟩, ⟨0, 4136245343083184319606⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5080742018351280000000⟩, ⟨0, 5080740058860720000000⟩)
  | .residual .second => (⟨5080740058860720000000, 0⟩, ⟨5080742018351280000000, 0⟩)
  | .score .third => (⟨0, 2260280836996857486822⟩, ⟨0, 2260279965273997509478⟩)
  | .residual .third => (⟨2260279965273997509478, 0⟩, ⟨2260280836996857486822, 0⟩)
  | .score .fourth => (⟨225811671317543608642, 0⟩, ⟨225811758406399397058, 0⟩)
  | .residual .fourth => (⟨4854928387543176391358, 0⟩, ⟨4854930259944880602942, 0⟩)
  | .score .fifth => (⟨2435904382666618359502, 0⟩, ⟨2435905322122600677198, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0213_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0213 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0213_first hr
  · exact w150D6Samples0213_second hr
  · exact w150D6Samples0213_third hr
  · exact w150D6Samples0213_fourth hr
  · exact w150D6Samples0213_fifth hr

theorem w150D6Charge0213_checked :
    blockCheck w150D6Packet0213 w150D6Samples0213 MeshSide.shared 20000000 w150D6Charge0213 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0213_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0213 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0213 b :=
  blockPrices_sound w150D6Charge0213_checked w150D6Charge0213_columns hb

theorem w150D6Charge0213_peak :
    packetPeaks w150D6Packet0213 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0213_checked w150D6Charge0213_columns (by decide)

def w150D6Charge0214 : Component → Lanes × Lanes
  | .rough => (⟨52930352042160000000, 0⟩, ⟨52930353377600000000, 0⟩)
  | .score .first => (⟨0, 517089066071853473760⟩, ⟨0, 517089053025626151816⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 635164240531200000000⟩, ⟨0, 635164224505920000000⟩)
  | .residual .second => (⟨635164224505920000000, 0⟩, ⟨635164240531200000000, 0⟩)
  | .score .third => (⟨0, 282566907753408774880⟩, ⟨0, 282566900624207339208⟩)
  | .residual .third => (⟨282566900624207339208, 0⟩, ⟨282566907753408774880, 0⟩)
  | .score .fourth => (⟨28229646357651833112, 0⟩, ⟨28229647069889660320, 0⟩)
  | .residual .fourth => (⟨606934578148268166888, 0⟩, ⟨606934593461310339680, 0⟩)
  | .score .fifth => (⟨304522431823436124072, 0⟩, ⟨304522439506578605920, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0214_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0214 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0214_first hr
  · exact w150D6Samples0214_second hr
  · exact w150D6Samples0214_third hr
  · exact w150D6Samples0214_fourth hr
  · exact w150D6Samples0214_fifth hr

theorem w150D6Charge0214_checked :
    blockCheck w150D6Packet0214 w150D6Samples0214 MeshSide.shared 20000000 w150D6Charge0214 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0214_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0214 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0214 b :=
  blockPrices_sound w150D6Charge0214_checked w150D6Charge0214_columns hb

theorem w150D6Charge0214_peak :
    packetPeaks w150D6Packet0214 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0214_checked w150D6Charge0214_columns (by decide)

def w150D6Charge0215 : Component → Lanes × Lanes
  | .rough => (⟨7603511521012040000000, 0⟩, ⟨7603512816058720000000, 0⟩)
  | .score .first => (⟨0, 68314672557066215280528⟩, ⟨0, 68314660921564042723596⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 91242153792704640000000⟩, ⟨0, 91242138252144480000000⟩)
  | .residual .second => (⟨91242138252144480000000, 0⟩, ⟨91242153792704640000000, 0⟩)
  | .score .third => (⟨0, 36613876537915873277312⟩, ⟨0, 36613870301761558890784⟩)
  | .residual .third => (⟨36613870301761558890784, 0⟩, ⟨36613876537915873277312, 0⟩)
  | .score .fourth => (⟨82117954080624963946956, 0⟩, ⟨82117968067134158629008, 0⟩)
  | .residual .fourth => (⟨9124184171519516053044, 0⟩, ⟨9124185725570481370992, 0⟩)
  | .score .fifth => (⟨98162525206520778986668, 0⟩, ⟨98162541925776351601424, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0215_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0215 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0215_first hr
  · exact w150D6Samples0215_second hr
  · exact w150D6Samples0215_third hr
  · exact w150D6Samples0215_fourth hr
  · exact w150D6Samples0215_fifth hr

theorem w150D6Charge0215_checked :
    blockCheck w150D6Packet0215 w150D6Samples0215 MeshSide.shared 20000000 w150D6Charge0215 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0215_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0215 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0215 b :=
  blockPrices_sound w150D6Charge0215_checked w150D6Charge0215_columns hb

theorem w150D6Charge0215_peak :
    packetPeaks w150D6Packet0215 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0215_checked w150D6Charge0215_columns (by decide)

def w150D6Charge0216 : Component → Lanes × Lanes
  | .rough => (⟨50975111257881060000000, 0⟩, ⟨50975153527683320000000, 0⟩)
  | .score .first => (⟨0, 457992378790378757770068⟩, ⟨0, 457991999012272203509094⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 611701842332199840000000⟩, ⟨0, 611701335094572720000000⟩)
  | .residual .second => (⟨611701335094572720000000, 0⟩, ⟨611701842332199840000000, 0⟩)
  | .score .third => (⟨0, 232133258964709567233652⟩, ⟨0, 232133066474324048750166⟩)
  | .residual .third => (⟨232133066474324048750166, 0⟩, ⟨232133258964709567233652, 0⟩)
  | .score .fourth => (⟨210697323636338578473432, 0⟩, ⟨210697498351684696375504, 0⟩)
  | .residual .fourth => (⟨401004011458234141526568, 0⟩, ⟨401004343980515143624496, 0⟩)
  | .score .fifth => (⟨251428017759834539726292, 0⟩, ⟨251428226250063027238424, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0216_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0216 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0216_first hr
  · exact w150D6Samples0216_second hr
  · exact w150D6Samples0216_third hr
  · exact w150D6Samples0216_fourth hr
  · exact w150D6Samples0216_fifth hr

theorem w150D6Charge0216_checked :
    blockCheck w150D6Packet0216 w150D6Samples0216 MeshSide.shared 20000000 w150D6Charge0216 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0216_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0216 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0216 b :=
  blockPrices_sound w150D6Charge0216_checked w150D6Charge0216_columns hb

theorem w150D6Charge0216_peak :
    packetPeaks w150D6Packet0216 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0216_checked w150D6Charge0216_columns (by decide)

def w150D6Charge0217 : Component → Lanes × Lanes
  | .rough => (⟨34815843598304660000000, 0⟩, ⟨34815853288632020000000, 0⟩)
  | .score .first => (⟨0, 312807208292523690669198⟩, ⟨0, 312807121228615654498734⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 417790239463584240000000⟩, ⟨0, 417790123179655920000000⟩)
  | .residual .second => (⟨417790123179655920000000, 0⟩, ⟨417790239463584240000000, 0⟩)
  | .score .third => (⟨0, 158546211795875541772222⟩, ⟨0, 158546167667567634076126⟩)
  | .residual .third => (⟨158546167667567634076126, 0⟩, ⟨158546211795875541772222, 0⟩)
  | .score .fourth => (⟨143905621494254508111352, 0⟩, ⟨143905661547645065377144, 0⟩)
  | .residual .fourth => (⟨273884501685401411888648, 0⟩, ⟨273884577915939174622856, 0⟩)
  | .score .fifth => (⟨171724559820451478895812, 0⟩, ⟨171724607616713996949764, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0217_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0217 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0217_first hr
  · exact w150D6Samples0217_second hr
  · exact w150D6Samples0217_third hr
  · exact w150D6Samples0217_fourth hr
  · exact w150D6Samples0217_fifth hr

theorem w150D6Charge0217_checked :
    blockCheck w150D6Packet0217 w150D6Samples0217 MeshSide.shared 20000000 w150D6Charge0217 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0217_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0217 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0217 b :=
  blockPrices_sound w150D6Charge0217_checked w150D6Charge0217_columns hb

theorem w150D6Charge0217_peak :
    packetPeaks w150D6Packet0217 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0217_checked w150D6Charge0217_columns (by decide)

def w150D6Charge0218 : Component → Lanes × Lanes
  | .rough => (⟨931498444891700000000, 0⟩, ⟨931499448467300000000, 0⟩)
  | .score .first => (⟨0, 8612791356891348173590⟩, ⟨0, 8612782077672484556110⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 11177993381607600000000⟩, ⟨0, 11177981338700400000000⟩)
  | .residual .second => (⟨11177981338700400000000, 0⟩, ⟨11177993381607600000000, 0⟩)
  | .score .third => (⟨0, 4729155631908192454400⟩, ⟨0, 4729150536827128697600⟩)
  | .residual .third => (⟨4729150536827128697600, 0⟩, ⟨4729155631908192454400, 0⟩)
  | .score .fourth => (⟨8942388703804255077630, 0⟩, ⟨8942398338133929022470, 0⟩)
  | .residual .fourth => (⟨2235592634896144922370, 0⟩, ⟨2235595043473670977530, 0⟩)
  | .score .fifth => (⟨12234213666402679404390, 0⟩, ⟨12234226847270976200910, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0218_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0218 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0218_first hr
  · exact w150D6Samples0218_second hr
  · exact w150D6Samples0218_third hr
  · exact w150D6Samples0218_fourth hr
  · exact w150D6Samples0218_fifth hr

theorem w150D6Charge0218_checked :
    blockCheck w150D6Packet0218 w150D6Samples0218 MeshSide.shared 20000000 w150D6Charge0218 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0218_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0218 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0218 b :=
  blockPrices_sound w150D6Charge0218_checked w150D6Charge0218_columns hb

theorem w150D6Charge0218_peak :
    packetPeaks w150D6Packet0218 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0218_checked w150D6Charge0218_columns (by decide)

def w150D6Charge0219 : Component → Lanes × Lanes
  | .rough => (⟨27242474119690860000000, 0⟩, ⟨27242488469053740000000, 0⟩)
  | .score .first => (⟨0, 251888360870795531247042⟩, ⟨0, 251888228194314838623138⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 326909861628644880000000⟩, ⟨0, 326909689436290320000000⟩)
  | .residual .second => (⟨326909689436290320000000, 0⟩, ⟨326909861628644880000000, 0⟩)
  | .score .third => (⟨0, 131183192927752454531730⟩, ⟨0, 131183123829981110489970⟩)
  | .residual .third => (⟨131183123829981110489970, 0⟩, ⟨131183192927752454531730, 0⟩)
  | .score .fourth => (⟨79911362755326452137992, 0⟩, ⟨79911404846846384341128, 0⟩)
  | .residual .fourth => (⟨246998326680963867862008, 0⟩, ⟨246998456781798495658872, 0⟩)
  | .score .fifth => (⟨140465416621567021619652, 0⟩, ⟨140465490608578125592068, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0219_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0219 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0219_first hr
  · exact w150D6Samples0219_second hr
  · exact w150D6Samples0219_third hr
  · exact w150D6Samples0219_fourth hr
  · exact w150D6Samples0219_fifth hr

theorem w150D6Charge0219_checked :
    blockCheck w150D6Packet0219 w150D6Samples0219 MeshSide.shared 20000000 w150D6Charge0219 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0219_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0219 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0219 b :=
  blockPrices_sound w150D6Charge0219_checked w150D6Charge0219_columns hb

theorem w150D6Charge0219_peak :
    packetPeaks w150D6Packet0219 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0219_checked w150D6Charge0219_columns (by decide)

def w150D6Charge0220 : Component → Lanes × Lanes
  | .rough => (⟨19737645242764960000000, 0⟩, ⟨19737651198615600000000, 0⟩)
  | .score .first => (⟨0, 182497447452584578449480⟩, ⟨0, 182497392383846749853168⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 236851814383387200000000⟩, ⟨0, 236851742913179520000000⟩)
  | .residual .second => (⟨236851742913179520000000, 0⟩, ⟨236851814383387200000000, 0⟩)
  | .score .third => (⟨0, 95044478336475974776200⟩, ⟨0, 95044449656735339351920⟩)
  | .residual .third => (⟨95044449656735339351920, 0⟩, ⟨95044478336475974776200, 0⟩)
  | .score .fourth => (⟨57897169031005488024512, 0⟩, ⟨57897186501523727980320, 0⟩)
  | .residual .fourth => (⟨178954573882174031975488, 0⟩, ⟨178954627881863472019680, 0⟩)
  | .score .fifth => (⟨100599080941419031242992, 0⟩, ⟨100599111297274212498120, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0220_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0220 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0220_first hr
  · exact w150D6Samples0220_second hr
  · exact w150D6Samples0220_third hr
  · exact w150D6Samples0220_fourth hr
  · exact w150D6Samples0220_fifth hr

theorem w150D6Charge0220_checked :
    blockCheck w150D6Packet0220 w150D6Samples0220 MeshSide.shared 20000000 w150D6Charge0220 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0220_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0220 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0220 b :=
  blockPrices_sound w150D6Charge0220_checked w150D6Charge0220_columns hb

theorem w150D6Charge0220_peak :
    packetPeaks w150D6Packet0220 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0220_checked w150D6Charge0220_columns (by decide)

def w150D6Charge0221 : Component → Lanes × Lanes
  | .rough => (⟨22498966550915900000000, 0⟩, ⟨22498971665212980000000, 0⟩)
  | .score .first => (⟨0, 208029053603773816294734⟩, ⟨0, 208029006316173421386970⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 269987659982555760000000⟩, ⟨0, 269987598610990800000000⟩)
  | .residual .second => (⟨269987598610990800000000, 0⟩, ⟨269987659982555760000000, 0⟩)
  | .score .third => (⟨0, 108341311917464099155710⟩, ⟨0, 108341287290131640243050⟩)
  | .residual .third => (⟨108341287290131640243050, 0⟩, ⟨108341311917464099155710, 0⟩)
  | .score .fourth => (⟨65997055545357303541480, 0⟩, ⟨65997070547315180156856, 0⟩)
  | .residual .fourth => (⟨203990543065633496458520, 0⟩, ⟨203990589435240579843144, 0⟩)
  | .score .fifth => (⟨116007330914368698659380, 0⟩, ⟨116007357284288953054236, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0221_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0221 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0221_first hr
  · exact w150D6Samples0221_second hr
  · exact w150D6Samples0221_third hr
  · exact w150D6Samples0221_fourth hr
  · exact w150D6Samples0221_fifth hr

theorem w150D6Charge0221_checked :
    blockCheck w150D6Packet0221 w150D6Samples0221 MeshSide.shared 20000000 w150D6Charge0221 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0221_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0221 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0221 b :=
  blockPrices_sound w150D6Charge0221_checked w150D6Charge0221_columns hb

theorem w150D6Charge0221_peak :
    packetPeaks w150D6Packet0221 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0221_checked w150D6Charge0221_columns (by decide)

def w150D6Charge0222 : Component → Lanes × Lanes
  | .rough => (⟨29844350842700000000, 0⟩, ⟨29844351608240000000, 0⟩)
  | .score .first => (⟨0, 283751043299303140808⟩, ⟨0, 283751036020781009090⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 358132219298880000000⟩, ⟨0, 358132210112400000000⟩)
  | .residual .second => (⟨358132210112400000000, 0⟩, ⟨358132219298880000000, 0⟩)
  | .score .third => (⟨0, 159323068290375203136⟩, ⟨0, 159323064203565635280⟩)
  | .residual .third => (⟨159323064203565635280, 0⟩, ⟨159323068290375203136, 0⟩)
  | .score .fourth => (⟨250692663471648286530, 0⟩, ⟨250692669902187272136, 0⟩)
  | .residual .fourth => (⟨107439546640751713470, 0⟩, ⟨107439549396692727864, 0⟩)
  | .score .fifth => (⟨398650592991142301090, 0⟩, ⟨398650603216962811208, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0222_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0222 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0222_first hr
  · exact w150D6Samples0222_second hr
  · exact w150D6Samples0222_third hr
  · exact w150D6Samples0222_fourth hr
  · exact w150D6Samples0222_fifth hr

theorem w150D6Charge0222_checked :
    blockCheck w150D6Packet0222 w150D6Samples0222 MeshSide.shared 20000000 w150D6Charge0222 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0222_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0222 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0222 b :=
  blockPrices_sound w150D6Charge0222_checked w150D6Charge0222_columns hb

theorem w150D6Charge0222_peak :
    packetPeaks w150D6Packet0222 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0222_checked w150D6Charge0222_columns (by decide)

def w150D6Charge0223 : Component → Lanes × Lanes
  | .rough => (⟨3335719916548900000000, 0⟩, ⟨3335722583180580000000, 0⟩)
  | .score .first => (⟨0, 31715038596221475970086⟩, ⟨0, 31715013242696251918630⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 40028670998166960000000⟩, ⟨0, 40028638998586800000000⟩)
  | .residual .second => (⟨40028638998586800000000, 0⟩, ⟨40028670998166960000000, 0⟩)
  | .score .third => (⟨0, 16935223049209557340182⟩, ⟨0, 16935209510912782124310⟩)
  | .residual .third => (⟨16935209510912782124310, 0⟩, ⟨16935223049209557340182, 0⟩)
  | .score .fourth => (⟨5781927420135103989080, 0⟩, ⟨5781932042306993631576, 0⟩)
  | .residual .fourth => (⟨34246711578451696010920, 0⟩, ⟨34246738955859966368424, 0⟩)
  | .score .fifth => (⟨17945733503148080854980, 0⟩, ⟨17945747849275057199556, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0223_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0223 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0223_first hr
  · exact w150D6Samples0223_second hr
  · exact w150D6Samples0223_third hr
  · exact w150D6Samples0223_fourth hr
  · exact w150D6Samples0223_fifth hr

theorem w150D6Charge0223_checked :
    blockCheck w150D6Packet0223 w150D6Samples0223 MeshSide.shared 20000000 w150D6Charge0223 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0223_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0223 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0223 b :=
  blockPrices_sound w150D6Charge0223_checked w150D6Charge0223_columns hb

theorem w150D6Charge0223_peak :
    packetPeaks w150D6Packet0223 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0223_checked w150D6Charge0223_columns (by decide)

def w150D6Charge0224 : Component → Lanes × Lanes
  | .rough => (⟨4986809976850220000000, 0⟩, ⟨4986812097022880000000, 0⟩)
  | .score .first => (⟨0, 47413096918384516000496⟩, ⟨0, 47413076760425913088274⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 59841745164274560000000⟩, ⟨0, 59841719722202640000000⟩)
  | .residual .second => (⟨59841719722202640000000, 0⟩, ⟨59841745164274560000000, 0⟩)
  | .score .third => (⟨0, 25317685467432966410352⟩, ⟨0, 25317674703469236039138⟩)
  | .residual .third => (⟨25317674703469236039138, 0⟩, ⟨25317685467432966410352, 0⟩)
  | .score .fourth => (⟨8643823242205625154184, 0⟩, ⟨8643826917179767155136, 0⟩)
  | .residual .fourth => (⟨51197896479997014845816, 0⟩, ⟨51197918247094792844864, 0⟩)
  | .score .fifth => (⟨26532635154817144018794, 0⟩, ⟨26532646435328716374576, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0224_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0224 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0224_first hr
  · exact w150D6Samples0224_second hr
  · exact w150D6Samples0224_third hr
  · exact w150D6Samples0224_fourth hr
  · exact w150D6Samples0224_fifth hr

theorem w150D6Charge0224_checked :
    blockCheck w150D6Packet0224 w150D6Samples0224 MeshSide.shared 20000000 w150D6Charge0224 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0224_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0224 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0224 b :=
  blockPrices_sound w150D6Charge0224_checked w150D6Charge0224_columns hb

theorem w150D6Charge0224_peak :
    packetPeaks w150D6Packet0224 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0224_checked w150D6Charge0224_columns (by decide)

def w150D6ChargePage014 : Component → Lanes × Lanes
  | .rough => (⟨184962296725021380000000, 0⟩, ⟨184962387251053000000000, 0⟩)
  | .score .first => (⟨0, 1691602160544403187963388⟩, ⟨0, 1691601334526825029683014⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2219548647012636000000000⟩, ⟨0, 2219547560700256560000000⟩)
  | .residual .second => (⟨2219547560700256560000000, 0⟩, ⟨2219548647012636000000000, 0⟩)
  | .score .third => (⟨0, 874316625691018618575998⟩, ⟨0, 874316200171978508644010⟩)
  | .residual .third => (⟨874316200171978508644010, 0⟩, ⟨874316625691018618575998, 0⟩)
  | .score .fourth => (⟨684948083794152430663314, 0⟩, ⟨684948415139392765666312, 0⟩)
  | .residual .fourth => (⟨1534599476906104129336686, 0⟩, ⟨1534600231873243234333688, 0⟩)
  | .score .fifth => (⟨1006617400968160137557068, 0⟩, ⟨1006617877118934201974436, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage014_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page014.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage014 b := by
  have h1 := w150D6Charge0209_price hb
  have h2 := w150D6Charge0210_price hb
  have h3 := w150D6Charge0211_price hb
  have h4 := w150D6Charge0212_price hb
  have h5 := w150D6Charge0213_price hb
  have h6 := w150D6Charge0214_price hb
  have h7 := w150D6Charge0215_price hb
  have h8 := w150D6Charge0216_price hb
  have h9 := w150D6Charge0217_price hb
  have h10 := w150D6Charge0218_price hb
  have h11 := w150D6Charge0219_price hb
  have h12 := w150D6Charge0220_price hb
  have h13 := w150D6Charge0221_price hb
  have h14 := w150D6Charge0222_price hb
  have h15 := w150D6Charge0223_price hb
  have h16 := w150D6Charge0224_price hb
  simp only [w150D6Page014, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage014_peak :
    packetPeaks (w150D6Page014.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page014, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0209_peak, w150D6Charge0210_peak, w150D6Charge0211_peak, w150D6Charge0212_peak, w150D6Charge0213_peak, w150D6Charge0214_peak, w150D6Charge0215_peak, w150D6Charge0216_peak, w150D6Charge0217_peak, w150D6Charge0218_peak, w150D6Charge0219_peak, w150D6Charge0220_peak, w150D6Charge0221_peak, w150D6Charge0222_peak, w150D6Charge0223_peak, w150D6Charge0224_peak]


end Goldbach.DS7.Finite
