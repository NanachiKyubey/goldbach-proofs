import Goldbach.DoubleSieve7Data150DegreeD5Page006
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0017
import Goldbach.DoubleSieve7Data150SamplesD5Part0018
import Goldbach.DoubleSieve7Data150SamplesD5Part0019
import Goldbach.DoubleSieve7Data150SamplesD5Part0020
import Goldbach.DoubleSieve7Data150SamplesD5Part0021
import Goldbach.DoubleSieve7Data150SamplesD5Part0022

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0081 : Component → Lanes × Lanes
  | .rough => (⟨1343146150273524580000000, 0⟩, ⟨1343146768955250800000000, 0⟩)
  | .score .first => (⟨248005585261611156316918, 0⟩, ⟨248005699123052888725648, 0⟩)
  | .residual .first => (⟨248005585261611156316918, 0⟩, ⟨248005699123052888725648, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1168892590805610490416884, 0⟩, ⟨1168893131568943790568834, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨1645540814036813727989770, 0⟩, ⟨1645541581468342186582698, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨292435489049400118010918, 0⟩, ⟨292435622039383805286634, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0081_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0081 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0081_first hr
  · exact w150D5Samples0081_second hr
  · exact w150D5Samples0081_third hr
  · exact w150D5Samples0081_fourth hr
  · exact w150D5Samples0081_fifth hr

theorem w150D5Charge0081_checked :
    blockCheck w150D5Packet0081 w150D5Samples0081 MeshSide.shared 20000000 w150D5Charge0081 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0081_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0081 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0081 b :=
  blockPrices_sound w150D5Charge0081_checked w150D5Charge0081_columns hb

theorem w150D5Charge0081_peak :
    packetPeaks w150D5Packet0081 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0081_checked w150D5Charge0081_columns (by decide)

def w150D5Charge0082 : Component → Lanes × Lanes
  | .rough => (⟨18947074362664865760000000, 0⟩, ⟨18947080679800287780000000, 0⟩)
  | .score .first => (⟨7241605242115407057362504, 0⟩, ⟨7241606472778819461085118, 0⟩)
  | .residual .first => (⟨7241605242115407057362504, 0⟩, ⟨7241606472778819461085118, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨11154309626501089037522026, 1649980814121127224440280⟩, ⟨11154314329080548496665824, 1649980626207769909809720⟩)
  | .residual .third => (⟨7406590401610406727653122, 0⟩, ⟨7406591198091358252220590, 0⟩)
  | .score .fourth => (⟨21417831633688861100156314, 0⟩, ⟨21417839247677051516582176, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨10606408884147421934485464, 0⟩, ⟨10606410894001814857922974, 0⟩)
  | .residual .fifth => (⟨2813073745309018560, 0⟩, ⟨2813074065684981440, 0⟩)

private theorem w150D5Charge0082_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0082 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0082_first hr
  · exact w150D5Samples0082_second hr
  · exact w150D5Samples0082_third hr
  · exact w150D5Samples0082_fourth hr
  · exact w150D5Samples0082_fifth hr

theorem w150D5Charge0082_checked :
    blockCheck w150D5Packet0082 w150D5Samples0082 MeshSide.shared 20000000 w150D5Charge0082 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0082_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0082 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0082 b :=
  blockPrices_sound w150D5Charge0082_checked w150D5Charge0082_columns hb

theorem w150D5Charge0082_peak :
    packetPeaks w150D5Packet0082 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0082_checked w150D5Charge0082_columns (by decide)

def w150D5Charge0083 : Component → Lanes × Lanes
  | .rough => (⟨60312496719689471440000000, 0⟩, ⟨60312543302208319080000000, 0⟩)
  | .score .first => (⟨44321718342828312053517512, 0⟩, ⟨44321749452493639138345052, 0⟩)
  | .residual .first => (⟨44321718342828312053517512, 0⟩, ⟨44321749452493639138345052, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨11182739316500999237852628, 10445701942060916238896048⟩, ⟨11182751777681825172334432, 10445693885975420468468002⟩)
  | .residual .third => (⟨43584672912302733284132886, 0⟩, ⟨43584699616872730204906668, 0⟩)
  | .score .fourth => (⟨35071402638780671665668654, 0⟩, ⟨35071428142856979260929732, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨67437876303529267617250714, 0⟩, ⟨67437924308057648348224788, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0083_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0083 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0083_first hr
  · exact w150D5Samples0083_second hr
  · exact w150D5Samples0083_third hr
  · exact w150D5Samples0083_fourth hr
  · exact w150D5Samples0083_fifth hr

theorem w150D5Charge0083_checked :
    blockCheck w150D5Packet0083 w150D5Samples0083 MeshSide.shared 20000000 w150D5Charge0083 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0083_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0083 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0083 b :=
  blockPrices_sound w150D5Charge0083_checked w150D5Charge0083_columns hb

theorem w150D5Charge0083_peak :
    packetPeaks w150D5Packet0083 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0083_checked w150D5Charge0083_columns (by decide)

def w150D5Charge0084 : Component → Lanes × Lanes
  | .rough => (⟨64920875477457004460000000, 0⟩, ⟨64920931657113117900000000, 0⟩)
  | .score .first => (⟨43497449323138821155383850, 0⟩, ⟨43497482338628047942788430, 0⟩)
  | .residual .first => (⟨43497449323138821155383850, 0⟩, ⟨43497482338628047942788430, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨5749934554033966684316302, 10990632195226316453885930⟩, ⟨5749943390723578711609854, 10990621645664997604747168⟩)
  | .residual .third => (⟨48738136414769852075814716, 0⟩, ⟨48738171143130785685064506, 0⟩)
  | .score .fourth => (⟨29329723382469224577463794, 0⟩, ⟨29329744465391321143753892, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨77291297967620445650411492, 0⟩, ⟨77291361402310493214550280, 0⟩)
  | .residual .fifth => (⟨959635156365261008, 0⟩, ⟨959635225487047072, 0⟩)

private theorem w150D5Charge0084_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0084 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0084_first hr
  · exact w150D5Samples0084_second hr
  · exact w150D5Samples0084_third hr
  · exact w150D5Samples0084_fourth hr
  · exact w150D5Samples0084_fifth hr

theorem w150D5Charge0084_checked :
    blockCheck w150D5Packet0084 w150D5Samples0084 MeshSide.shared 20000000 w150D5Charge0084 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0084_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0084 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0084 b :=
  blockPrices_sound w150D5Charge0084_checked w150D5Charge0084_columns hb

theorem w150D5Charge0084_peak :
    packetPeaks w150D5Packet0084 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0084_checked w150D5Charge0084_columns (by decide)

def w150D5Charge0085 : Component → Lanes × Lanes
  | .rough => (⟨87336275080118115120000000, 0⟩, ⟨87336312087702595920000000, 0⟩)
  | .score .first => (⟨52039586280444996260327656, 0⟩, ⟨52039611195619001730910064, 0⟩)
  | .residual .first => (⟨52039586280444996260327656, 0⟩, ⟨52039611195619001730910064, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨30198083900142226093965698, 1367564225791225795942084⟩, ⟨30198090008740326194431884, 1367562680815569057316826⟩)
  | .residual .third => (⟨23209065061118339223678784, 0⟩, ⟨23209085412669901332420264, 0⟩)
  | .score .fourth => (⟨89012737712865675689475172, 0⟩, ⟨89012773165334960061861736, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨70958393518255837439086360, 0⟩, ⟨70958431061384582058450532, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0085_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0085 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0085_first hr
  · exact w150D5Samples0085_second hr
  · exact w150D5Samples0085_third hr
  · exact w150D5Samples0085_fourth hr
  · exact w150D5Samples0085_fifth hr

theorem w150D5Charge0085_checked :
    blockCheck w150D5Packet0085 w150D5Samples0085 MeshSide.shared 20000000 w150D5Charge0085 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0085_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0085 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0085 b :=
  blockPrices_sound w150D5Charge0085_checked w150D5Charge0085_columns hb

theorem w150D5Charge0085_peak :
    packetPeaks w150D5Packet0085 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0085_checked w150D5Charge0085_columns (by decide)

def w150D5Charge0086 : Component → Lanes × Lanes
  | .rough => (⟨71001620266813732700000000, 0⟩, ⟨71001640177940250560000000, 0⟩)
  | .score .first => (⟨33279193088952150277025758, 0⟩, ⟨33279202888363272944472860, 0⟩)
  | .residual .first => (⟨33279193088952150277025758, 0⟩, ⟨33279202888363272944472860, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨39749461807466248944212666, 1175867231295744135329688⟩, ⟨39749471012419982470043074, 1175866244963707112867856⟩)
  | .residual .third => (⟨12465815253415244538079928, 0⟩, ⟨12465821128232789406351660, 0⟩)
  | .score .fourth => (⟨55290065493218593282912774, 0⟩, ⟨55290080300636061271575286, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨41857178735009893698045266, 0⟩, ⟨41857192932046872016954228, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0086_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0086 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0086_first hr
  · exact w150D5Samples0086_second hr
  · exact w150D5Samples0086_third hr
  · exact w150D5Samples0086_fourth hr
  · exact w150D5Samples0086_fifth hr

theorem w150D5Charge0086_checked :
    blockCheck w150D5Packet0086 w150D5Samples0086 MeshSide.shared 20000000 w150D5Charge0086 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0086_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0086 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0086 b :=
  blockPrices_sound w150D5Charge0086_checked w150D5Charge0086_columns hb

theorem w150D5Charge0086_peak :
    packetPeaks w150D5Packet0086 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0086_checked w150D5Charge0086_columns (by decide)

def w150D5Charge0087 : Component → Lanes × Lanes
  | .rough => (⟨52140112983985314860000000, 0⟩, ⟨52140138914512670340000000, 0⟩)
  | .score .first => (⟨6481108297860344216795682, 0⟩, ⟨6481111465930609942504998, 0⟩)
  | .residual .first => (⟨6481108297860344216795682, 0⟩, ⟨6481111465930609942504998, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨43380260748912556147462576, 0⟩, ⟨43380282267815287189888764, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨67782235517372982093035262, 0⟩, ⟨67782269227102626113539578, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨10658601818446141229905378, 0⟩, ⟨10658607119224183450044582, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0087_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0087 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0087_first hr
  · exact w150D5Samples0087_second hr
  · exact w150D5Samples0087_third hr
  · exact w150D5Samples0087_fourth hr
  · exact w150D5Samples0087_fifth hr

theorem w150D5Charge0087_checked :
    blockCheck w150D5Packet0087 w150D5Samples0087 MeshSide.shared 20000000 w150D5Charge0087 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0087_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0087 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0087 b :=
  blockPrices_sound w150D5Charge0087_checked w150D5Charge0087_columns hb

theorem w150D5Charge0087_peak :
    packetPeaks w150D5Packet0087 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0087_checked w150D5Charge0087_columns (by decide)

def w150D5Charge0088 : Component → Lanes × Lanes
  | .rough => (⟨35939675390813690240000000, 0⟩, ⟨35939705629144962540000000, 0⟩)
  | .score .first => (⟨15250820021361257706707624, 0⟩, ⟨15250834217366748857644846, 0⟩)
  | .residual .first => (⟨15250820021361257706707624, 0⟩, ⟨15250834217366748857644846, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨16699152905235683324407262, 1100086854579251533883648⟩, ⟨16699165468815001494093036, 1100085990055090107047490⟩)
  | .residual .third => (⟨6914182745591871593211120, 0⟩, ⟨6914187490253426244388746, 0⟩)
  | .score .fourth => (⟨45080764266658510727273408, 0⟩, ⟨45080802984210587056436318, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨24275363845257328633819012, 0⟩, ⟨24275386152375113416102524, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0088_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0088 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0088_first hr
  · exact w150D5Samples0088_second hr
  · exact w150D5Samples0088_third hr
  · exact w150D5Samples0088_fourth hr
  · exact w150D5Samples0088_fifth hr

theorem w150D5Charge0088_checked :
    blockCheck w150D5Packet0088 w150D5Samples0088 MeshSide.shared 20000000 w150D5Charge0088 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0088_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0088 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0088 b :=
  blockPrices_sound w150D5Charge0088_checked w150D5Charge0088_columns hb

theorem w150D5Charge0088_peak :
    packetPeaks w150D5Packet0088 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0088_checked w150D5Charge0088_columns (by decide)

def w150D5Charge0089 : Component → Lanes × Lanes
  | .rough => (⟨4585286552626453340000000, 0⟩, ⟨4585290568665313480000000, 0⟩)
  | .score .first => (⟨580856376670553166777292, 73194164705711063952270⟩, ⟨580856837854485714113578, 73194150423958062435090⟩)
  | .residual .first => (⟨580856376670553166777292, 0⟩, ⟨580856837854485714113578, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨3679440118649724321397710, 0⟩, ⟨3679443393389643542990266, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨5547672067539830388497012, 0⟩, ⟨5547677207935440164224118, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1019007005485360778035972, 0⟩, ⟨1019007842389260810561074, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0089_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0089 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0089_first hr
  · exact w150D5Samples0089_second hr
  · exact w150D5Samples0089_third hr
  · exact w150D5Samples0089_fourth hr
  · exact w150D5Samples0089_fifth hr

theorem w150D5Charge0089_checked :
    blockCheck w150D5Packet0089 w150D5Samples0089 MeshSide.shared 20000000 w150D5Charge0089 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0089_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0089 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0089 b :=
  blockPrices_sound w150D5Charge0089_checked w150D5Charge0089_columns hb

theorem w150D5Charge0089_peak :
    packetPeaks w150D5Packet0089 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0089_checked w150D5Charge0089_columns (by decide)

def w150D5Charge0090 : Component → Lanes × Lanes
  | .rough => (⟨2163047880302749500000000, 0⟩, ⟨2163048573851469040000000, 0⟩)
  | .score .first => (⟨0, 474769949063778100295182⟩, ⟨0, 474769809026761614382648⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨556837009194773260653394, 0⟩, ⟨556837199926926647175528, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨999161133403510896738600, 0⟩, ⟨999161453769477363070112, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0090_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0090 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0090_first hr
  · exact w150D5Samples0090_second hr
  · exact w150D5Samples0090_third hr
  · exact w150D5Samples0090_fourth hr
  · exact w150D5Samples0090_fifth hr

theorem w150D5Charge0090_checked :
    blockCheck w150D5Packet0090 w150D5Samples0090 MeshSide.shared 20000000 w150D5Charge0090 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0090_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0090 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0090 b :=
  blockPrices_sound w150D5Charge0090_checked w150D5Charge0090_columns hb

theorem w150D5Charge0090_peak :
    packetPeaks w150D5Packet0090 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0090_checked w150D5Charge0090_columns (by decide)

def w150D5Charge0091 : Component → Lanes × Lanes
  | .rough => (⟨1566374684080182580000000, 0⟩, ⟨1566375101696139080000000, 0⟩)
  | .score .first => (⟨26108495408280750933314, 84790132155185384611756⟩, ⟨26108514837185014470280, 84790115090544286851740⟩)
  | .residual .first => (⟨26108495408280750933314, 0⟩, ⟨26108514837185014470280, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨404302591339483404959658, 0⟩, ⟨404302702717519093092524, 0⟩)
  | .residual .third => (⟨75425216927251352, 0⟩, ⟨75425273055699040, 0⟩)
  | .score .fourth => (⟨1063610931622982044644360, 0⟩, ⟨1063611145275769822289968, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1644300701785101301772186, 0⟩, ⟨1644301137743449323959288, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0091_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0091 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0091_first hr
  · exact w150D5Samples0091_second hr
  · exact w150D5Samples0091_third hr
  · exact w150D5Samples0091_fourth hr
  · exact w150D5Samples0091_fifth hr

theorem w150D5Charge0091_checked :
    blockCheck w150D5Packet0091 w150D5Samples0091 MeshSide.shared 20000000 w150D5Charge0091 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0091_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0091 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0091 b :=
  blockPrices_sound w150D5Charge0091_checked w150D5Charge0091_columns hb

theorem w150D5Charge0091_peak :
    packetPeaks w150D5Packet0091 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0091_checked w150D5Charge0091_columns (by decide)

def w150D5Charge0092 : Component → Lanes × Lanes
  | .rough => (⟨632327674977887660000000, 0⟩, ⟨632327934107233420000000, 0⟩)
  | .score .first => (⟨3890469944416370692058, 37184123263780962516782⟩, ⟨3890470136478322020008, 37184107402402111922160⟩)
  | .residual .first => (⟨3890469944416370692058, 0⟩, ⟨3890470136478322020008, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨153571839135752084814594, 0⟩, ⟨153571903591192716865624, 0⟩)
  | .residual .third => (⟨864566984194848340256, 0⟩, ⟨864567026876175894656, 0⟩)
  | .score .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨662694267790348643856458, 0⟩, ⟨662694532697756037289444, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0092_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0092 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0092_first hr
  · exact w150D5Samples0092_second hr
  · exact w150D5Samples0092_third hr
  · exact w150D5Samples0092_fourth hr
  · exact w150D5Samples0092_fifth hr

theorem w150D5Charge0092_checked :
    blockCheck w150D5Packet0092 w150D5Samples0092 MeshSide.shared 20000000 w150D5Charge0092 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0092_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0092 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0092 b :=
  blockPrices_sound w150D5Charge0092_checked w150D5Charge0092_columns hb

theorem w150D5Charge0092_peak :
    packetPeaks w150D5Packet0092 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0092_checked w150D5Charge0092_columns (by decide)

def w150D5Charge0093 : Component → Lanes × Lanes
  | .rough => (⟨2211196320731595520000000, 0⟩, ⟨2211198007613840100000000, 0⟩)
  | .score .first => (⟨94238282684971276204964, 96685235286511050096684⟩, ⟨94238384934443202494714, 96685176735110445027108⟩)
  | .residual .first => (⟨94238282684971276204964, 0⟩, ⟨94238384934443202494714, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨496075863208038236359688, 0⟩, ⟨496076213615596822278310, 0⟩)
  | .residual .third => (⟨9063697826565991419792, 0⟩, ⟨9063698505438317746672, 0⟩)
  | .score .fourth => (⟨737065587656953222106368, 0⟩, ⟨737066149951147207589340, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2641031286735265481704180, 0⟩, ⟨2641033430728437326526966, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0093_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0093 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0093_first hr
  · exact w150D5Samples0093_second hr
  · exact w150D5Samples0093_third hr
  · exact w150D5Samples0093_fourth hr
  · exact w150D5Samples0093_fifth hr

theorem w150D5Charge0093_checked :
    blockCheck w150D5Packet0093 w150D5Samples0093 MeshSide.shared 20000000 w150D5Charge0093 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0093_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0093 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0093 b :=
  blockPrices_sound w150D5Charge0093_checked w150D5Charge0093_columns hb

theorem w150D5Charge0093_peak :
    packetPeaks w150D5Packet0093 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0093_checked w150D5Charge0093_columns (by decide)

def w150D5Charge0094 : Component → Lanes × Lanes
  | .rough => (⟨270930608474752200000000, 0⟩, ⟨270930624206415860000000, 0⟩)
  | .score .first => (⟨0, 67777152280015195100100⟩, ⟨0, 67777148046935661083370⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 14637135774910128000000⟩, ⟨0, 14637134096028048000000⟩)
  | .residual .second => (⟨14637134096028048000000, 0⟩, ⟨14637135774910128000000, 0⟩)
  | .score .third => (⟨65188957323482360593514, 8632165439961227678920⟩, ⟨65188961023675601070272, 8632164449850314477720⟩)
  | .residual .third => (⟨8632164449850314477720, 0⟩, ⟨8632165439961227678920, 0⟩)
  | .score .fourth => (⟨4472643429301893874694, 0⟩, ⟨4472643942304209667596, 0⟩)
  | .residual .fourth => (⟨10164676048987975110332, 0⟩, ⟨10164677214878261808052, 0⟩)
  | .score .fifth => (⟨109463330012177181153258, 0⟩, ⟨109463336987705078543252, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0094_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0094 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0094_first hr
  · exact w150D5Samples0094_second hr
  · exact w150D5Samples0094_third hr
  · exact w150D5Samples0094_fourth hr
  · exact w150D5Samples0094_fifth hr

theorem w150D5Charge0094_checked :
    blockCheck w150D5Packet0094 w150D5Samples0094 MeshSide.shared 20000000 w150D5Charge0094 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0094_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0094 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0094 b :=
  blockPrices_sound w150D5Charge0094_checked w150D5Charge0094_columns hb

theorem w150D5Charge0094_peak :
    packetPeaks w150D5Packet0094 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0094_checked w150D5Charge0094_columns (by decide)

def w150D5Charge0095 : Component → Lanes × Lanes
  | .rough => (⟨1304969386147829140000000, 0⟩, ⟨1304969858317044660000000, 0⟩)
  | .score .first => (⟨0, 301148546688753554710530⟩, ⟨0, 301148437726027604552370⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨321221215829876282818022, 0⟩, ⟨321221332055414672261718, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨913478570303480398, 0⟩, ⟨913478900821931262, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨474555901683877895465506, 0⟩, ⟨474556073389582410038514, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0095_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0095 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0095_first hr
  · exact w150D5Samples0095_second hr
  · exact w150D5Samples0095_third hr
  · exact w150D5Samples0095_fourth hr
  · exact w150D5Samples0095_fifth hr

theorem w150D5Charge0095_checked :
    blockCheck w150D5Packet0095 w150D5Samples0095 MeshSide.shared 20000000 w150D5Charge0095 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0095_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0095 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0095 b :=
  blockPrices_sound w150D5Charge0095_checked w150D5Charge0095_columns hb

theorem w150D5Charge0095_peak :
    packetPeaks w150D5Packet0095 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0095_checked w150D5Charge0095_columns (by decide)

def w150D5Charge0096 : Component → Lanes × Lanes
  | .rough => (⟨193236578064240880000000, 0⟩, ⟨193236807623512580000000, 0⟩)
  | .score .first => (⟨0, 15236239189094908151550⟩, ⟨0, 15236221088920232785800⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨76922708783896107578264, 0⟩, ⟨76922800165772057337274, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨135265604644968616, 0⟩, ⟨135265765336458806, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨70271061322795388734640, 0⟩, ⟨70271144802713220254740, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0096_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0096 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0096_first hr
  · exact w150D5Samples0096_second hr
  · exact w150D5Samples0096_third hr
  · exact w150D5Samples0096_fourth hr
  · exact w150D5Samples0096_fifth hr

theorem w150D5Charge0096_checked :
    blockCheck w150D5Packet0096 w150D5Samples0096 MeshSide.shared 20000000 w150D5Charge0096 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0096_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0096 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0096 b :=
  blockPrices_sound w150D5Charge0096_checked w150D5Charge0096_columns hb

theorem w150D5Charge0096_peak :
    packetPeaks w150D5Packet0096 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0096_checked w150D5Charge0096_columns (by decide)

def w150D5ChargePage006 : Component → Lanes × Lanes
  | .rough => (⟨404868646117221409980000000, 0⟩, ⟨404868876693458423140000000, 0⟩)
  | .score .first => (⟨203064579806671121448045132, 1150785542632830219434854⟩, ⟨203064697938065785159575596, 1150785165540660019040286⟩)
  | .residual .first => (⟨203064579806671121448045132, 0⟩, ⟨203064697938065785159575596, 0⟩)
  | .score .second => (⟨0, 14637135774910128000000⟩, ⟨0, 14637134096028048000000⟩)
  | .residual .second => (⟨14637134096028048000000, 0⟩, ⟨14637135774910128000000, 0⟩)
  | .score .third => (⟨165036395753063406019330886, 26738465428514542610056598⟩, ⟨165036475893331234672707218, 26738443238132404574734782⟩)
  | .residual .third => (⟨142337023293494275524059676, 0⟩, ⟨142337116495648539902371722, 0⟩)
  | .score .fourth => (⟨351983123738084575361546596, 0⟩, ⟨351983307310527256173422506, 0⟩)
  | .residual .fourth => (⟨10164676048987975110332, 0⟩, ⟨10164677214878261808052, 0⟩)
  | .score .fifth => (⟨310998041249534173888475404, 0⟩, ⟨310998238443948472737779932, 0⟩)
  | .residual .fifth => (⟨3772708901674279568, 0⟩, ⟨3772709291172028512, 0⟩)

theorem w150D5ChargePage006_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page006.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage006 b := by
  have h1 := w150D5Charge0081_price hb
  have h2 := w150D5Charge0082_price hb
  have h3 := w150D5Charge0083_price hb
  have h4 := w150D5Charge0084_price hb
  have h5 := w150D5Charge0085_price hb
  have h6 := w150D5Charge0086_price hb
  have h7 := w150D5Charge0087_price hb
  have h8 := w150D5Charge0088_price hb
  have h9 := w150D5Charge0089_price hb
  have h10 := w150D5Charge0090_price hb
  have h11 := w150D5Charge0091_price hb
  have h12 := w150D5Charge0092_price hb
  have h13 := w150D5Charge0093_price hb
  have h14 := w150D5Charge0094_price hb
  have h15 := w150D5Charge0095_price hb
  have h16 := w150D5Charge0096_price hb
  simp only [w150D5Page006, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage006_peak :
    packetPeaks (w150D5Page006.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page006, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0081_peak, w150D5Charge0082_peak, w150D5Charge0083_peak, w150D5Charge0084_peak, w150D5Charge0085_peak, w150D5Charge0086_peak, w150D5Charge0087_peak, w150D5Charge0088_peak, w150D5Charge0089_peak, w150D5Charge0090_peak, w150D5Charge0091_peak, w150D5Charge0092_peak, w150D5Charge0093_peak, w150D5Charge0094_peak, w150D5Charge0095_peak, w150D5Charge0096_peak]


end Goldbach.DS7.Finite
