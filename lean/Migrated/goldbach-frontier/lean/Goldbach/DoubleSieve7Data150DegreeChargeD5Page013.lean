import Goldbach.DoubleSieve7Data150DegreeD5Page013
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0038
import Goldbach.DoubleSieve7Data150SamplesD5Part0039
import Goldbach.DoubleSieve7Data150SamplesD5Part0040
import Goldbach.DoubleSieve7Data150SamplesD5Part0041
import Goldbach.DoubleSieve7Data150SamplesD5Part0042

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0193 : Component → Lanes × Lanes
  | .rough => (⟨114151763267263115500000000, 0⟩, ⟨114151901565782583780000000, 0⟩)
  | .score .first => (⟨18392490845869132327511592, 94917866678203752826⟩, ⟨18392503201923711185655600, 94917698173061817878⟩)
  | .residual .first => (⟨18392490845869132327511592, 0⟩, ⟨18392503201923711185655600, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨3813029222721304241306976, 106084674522698311982⟩, ⟨3813031784310029854676800, 106084486193422031746⟩)
  | .residual .third => (⟨14579567707634021508236362, 0⟩, ⟨14579577502288204029290782, 0⟩)
  | .score .fourth => (⟨168344346703047542397780238, 0⟩, ⟨168344607664254806127827314, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨45317164978178872772257368, 22333615688989118312⟩, ⟨45317195422199126573672400, 22333576040720427736⟩)
  | .residual .fifth => (⟨128418062234142459482, 0⟩, ⟨128418290211687430294, 0⟩)

private theorem w150D5Charge0193_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0193 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0193_first hr
  · exact w150D5Samples0193_second hr
  · exact w150D5Samples0193_third hr
  · exact w150D5Samples0193_fourth hr
  · exact w150D5Samples0193_fifth hr

theorem w150D5Charge0193_checked :
    blockCheck w150D5Packet0193 w150D5Samples0193 MeshSide.shared 20000000 w150D5Charge0193 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0193_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0193 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0193 b :=
  blockPrices_sound w150D5Charge0193_checked w150D5Charge0193_columns hb

theorem w150D5Charge0193_peak :
    packetPeaks w150D5Packet0193 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0193_checked w150D5Charge0193_columns (by decide)

def w150D5Charge0194 : Component → Lanes × Lanes
  | .rough => (⟨34848401678064400220000000, 0⟩, ⟨34848426088751574960000000, 0⟩)
  | .score .first => (⟨0, 53044973146074598216⟩, ⟨0, 53044939909644150646⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 61563996165025683012⟩, ⟨0, 61563955981023363122⟩)
  | .residual .third => (⟨61563955981023363122, 0⟩, ⟨61563996165025683012, 0⟩)
  | .score .fourth => (⟨71241523444146082555720286, 0⟩, ⟨71241565506351536849047448, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 13939370435500629984⟩, ⟨0, 13939360671225760088⟩)
  | .residual .fifth => (⟨75503316652249123210, 0⟩, ⟨75503366600526312996, 0⟩)

private theorem w150D5Charge0194_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0194 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0194_first hr
  · exact w150D5Samples0194_second hr
  · exact w150D5Samples0194_third hr
  · exact w150D5Samples0194_fourth hr
  · exact w150D5Samples0194_fifth hr

theorem w150D5Charge0194_checked :
    blockCheck w150D5Packet0194 w150D5Samples0194 MeshSide.shared 20000000 w150D5Charge0194 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0194_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0194 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0194 b :=
  blockPrices_sound w150D5Charge0194_checked w150D5Charge0194_columns hb

theorem w150D5Charge0194_peak :
    packetPeaks w150D5Packet0194 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0194_checked w150D5Charge0194_columns (by decide)

def w150D5Charge0195 : Component → Lanes × Lanes
  | .rough => (⟨65223361082811549360000000, 0⟩, ⟨65223427902481088520000000, 0⟩)
  | .score .first => (⟨5108833504782783413308220, 51582814154046477718⟩, ⟨5108834810693101953062642, 51582735776948322388⟩)
  | .residual .first => (⟨5108833504782783413308220, 0⟩, ⟨5108834810693101953062642, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 2751030539505445475699484⟩, ⟨0, 2751029836212187261948296⟩)
  | .residual .third => (⟨7859863340994970675256516, 0⟩, ⟨7859865350198547428762126, 0⟩)
  | .score .fourth => (⟨104357462522867886631014168, 0⟩, ⟨104357569434426014857415076, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨16785018099909331266008160, 15871635124321993144⟩, ⟨16785022390463782302109776, 15871611008291791504⟩)
  | .residual .fifth => (⟨79358055041458957520, 0⟩, ⟨79358175621609965720, 0⟩)

private theorem w150D5Charge0195_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0195 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0195_first hr
  · exact w150D5Samples0195_second hr
  · exact w150D5Samples0195_third hr
  · exact w150D5Samples0195_fourth hr
  · exact w150D5Samples0195_fifth hr

theorem w150D5Charge0195_checked :
    blockCheck w150D5Packet0195 w150D5Samples0195 MeshSide.shared 20000000 w150D5Charge0195 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0195_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0195 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0195 b :=
  blockPrices_sound w150D5Charge0195_checked w150D5Charge0195_columns hb

theorem w150D5Charge0195_peak :
    packetPeaks w150D5Packet0195 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0195_checked w150D5Charge0195_columns (by decide)

def w150D5Charge0196 : Component → Lanes × Lanes
  | .rough => (⟨15851527734043561800000000, 0⟩, ⟨15851535449762537560000000, 0⟩)
  | .score .first => (⟨7126230206358827221889640, 0⟩, ⟨7126232955473576469551824, 0⟩)
  | .residual .first => (⟨7126230206358827221889640, 0⟩, ⟨7126232955473576469551824, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨122311515165461932815330, 1136650285915562002848040⟩, ⟨122311569758218400263538, 1136650011031818145041400⟩)
  | .residual .third => (⟨8140568702225183434115710, 0⟩, ⟨8140571671630920072136326, 0⟩)
  | .score .fourth => (⟨21165492912479283136630340, 0⟩, ⟨21165500632939409699298828, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨17384624733271116054668680, 0⟩, ⟨17384631074594824098493416, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0196_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0196 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0196_first hr
  · exact w150D5Samples0196_second hr
  · exact w150D5Samples0196_third hr
  · exact w150D5Samples0196_fourth hr
  · exact w150D5Samples0196_fifth hr

theorem w150D5Charge0196_checked :
    blockCheck w150D5Packet0196 w150D5Samples0196 MeshSide.shared 20000000 w150D5Charge0196 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0196_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0196 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0196 b :=
  blockPrices_sound w150D5Charge0196_checked w150D5Charge0196_columns hb

theorem w150D5Charge0196_peak :
    packetPeaks w150D5Packet0196 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0196_checked w150D5Charge0196_columns (by decide)

def w150D5Charge0197 : Component → Lanes × Lanes
  | .rough => (⟨231918644957293840000000, 0⟩, ⟨231918719179386080000000, 0⟩)
  | .score .first => (⟨1094004883608839877168, 49320072314729729803136⟩, ⟨1094004982948206464720, 49320056294685099109032⟩)
  | .residual .first => (⟨1094004883608839877168, 0⟩, ⟨1094004982948206464720, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1518621533633755131093728, 0⟩, ⟨1518622019531218455000840, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 1577047545530416441324688⟩, ⟨0, 1577047040820107565023224⟩)
  | .residual .fourth => (⟨1577047040820107565023224, 0⟩, ⟨1577047545530416441324688, 0⟩)
  | .score .fifth => (⟨90686647978049051093376, 0⟩, ⟨90686676347909996506512, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0197_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0197 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0197_first hr
  · exact w150D5Samples0197_second hr
  · exact w150D5Samples0197_third hr
  · exact w150D5Samples0197_fourth hr
  · exact w150D5Samples0197_fifth hr

theorem w150D5Charge0197_checked :
    blockCheck w150D5Packet0197 w150D5Samples0197 MeshSide.shared 20000000 w150D5Charge0197 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0197_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0197 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0197 b :=
  blockPrices_sound w150D5Charge0197_checked w150D5Charge0197_columns hb

theorem w150D5Charge0197_peak :
    packetPeaks w150D5Packet0197 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0197_checked w150D5Charge0197_columns (by decide)

def w150D5Charge0198 : Component → Lanes × Lanes
  | .rough => (⟨107986044933002420000000, 0⟩, ⟨107986054695349660000000, 0⟩)
  | .score .first => (⟨2215458854978501293824, 21227504406312118041232⟩, ⟨2215458936863638472032, 21227502289928382776944⟩)
  | .residual .first => (⟨2215458854978501293824, 0⟩, ⟨2215458936863638472032, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨696916353232632765551342, 0⟩, ⟨696916416670750879952586, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 734305226323267395241520⟩, ⟨0, 734305159939301844324360⟩)
  | .residual .fourth => (⟨734305159939301844324360, 0⟩, ⟨734305226323267395241520, 0⟩)
  | .score .fifth => (⟨57106807174722282823182, 0⟩, ⟨57106810936928798667186, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0198_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0198 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0198_first hr
  · exact w150D5Samples0198_second hr
  · exact w150D5Samples0198_third hr
  · exact w150D5Samples0198_fourth hr
  · exact w150D5Samples0198_fifth hr

theorem w150D5Charge0198_checked :
    blockCheck w150D5Packet0198 w150D5Samples0198 MeshSide.shared 20000000 w150D5Charge0198 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0198_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0198 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0198 b :=
  blockPrices_sound w150D5Charge0198_checked w150D5Charge0198_columns hb

theorem w150D5Charge0198_peak :
    packetPeaks w150D5Packet0198 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0198_checked w150D5Charge0198_columns (by decide)

def w150D5Charge0199 : Component → Lanes × Lanes
  | .rough => (⟨138963047641789880000000, 0⟩, ⟨138963171108277260000000, 0⟩)
  | .score .first => (⟨0, 29049487744427122709672⟩, ⟨0, 29049459316400464078352⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨910554480497400652282976, 0⟩, ⟨910555286892732458791088, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 944949619121553811310904⟩, ⟨0, 944948779549390240715952⟩)
  | .residual .fourth => (⟨944948779549390240715952, 0⟩, ⟨944949619121553811310904, 0⟩)
  | .score .fifth => (⟨39337146671437914060944, 0⟩, ⟨39337181621874363487784, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0199_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0199 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0199_first hr
  · exact w150D5Samples0199_second hr
  · exact w150D5Samples0199_third hr
  · exact w150D5Samples0199_fourth hr
  · exact w150D5Samples0199_fifth hr

theorem w150D5Charge0199_checked :
    blockCheck w150D5Packet0199 w150D5Samples0199 MeshSide.shared 20000000 w150D5Charge0199 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0199_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0199 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0199 b :=
  blockPrices_sound w150D5Charge0199_checked w150D5Charge0199_columns hb

theorem w150D5Charge0199_peak :
    packetPeaks w150D5Packet0199 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0199_checked w150D5Charge0199_columns (by decide)

def w150D5Charge0200 : Component → Lanes × Lanes
  | .rough => (⟨12699917478802780000000, 0⟩, ⟨12699918725156760000000, 0⟩)
  | .score .first => (⟨1396852943848330518680, 3133742959903608⟩, ⟨1396853073548163781368, 3133742588353296⟩)
  | .residual .first => (⟨1396852943848330518680, 0⟩, ⟨1396853073548163781368, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨81605987321369094700882, 0⟩, ⟨81605995206964712880576, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 53550696473958410062704⟩, ⟨0, 53550693654359671521112⟩)
  | .residual .fourth => (⟨53550693654359671521112, 0⟩, ⟨53550696473958410062704, 0⟩)
  | .score .fifth => (⟨50884356590936850570070, 0⟩, ⟨50884364560837082187150, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0200_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0200 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0200_first hr
  · exact w150D5Samples0200_second hr
  · exact w150D5Samples0200_third hr
  · exact w150D5Samples0200_fourth hr
  · exact w150D5Samples0200_fifth hr

theorem w150D5Charge0200_checked :
    blockCheck w150D5Packet0200 w150D5Samples0200 MeshSide.shared 20000000 w150D5Charge0200 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0200_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0200 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0200 b :=
  blockPrices_sound w150D5Charge0200_checked w150D5Charge0200_columns hb

theorem w150D5Charge0200_peak :
    packetPeaks w150D5Packet0200 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0200_checked w150D5Charge0200_columns (by decide)

def w150D5Charge0201 : Component → Lanes × Lanes
  | .rough => (⟨1033508972346049480000000, 0⟩, ⟨1033509330452185200000000, 0⟩)
  | .score .first => (⟨454179355908278361914232, 0⟩, ⟨454179516611623739762216, 0⟩)
  | .residual .first => (⟨454179355908278361914232, 0⟩, ⟨454179516611623739762216, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨19074568770800067999600, 937722366120714466392496⟩, ⟨19074572332042691033850, 937722034170514954681606⟩)
  | .residual .third => (⟨1391456072938670645164990, 0⟩, ⟨1391456565509074342950224, 0⟩)
  | .score .fourth => (⟨1439419843931405521090540, 0⟩, ⟨1439420378130473219267364, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1898769071422069773192712, 0⟩, ⟨1898769719886230309362352, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0201_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0201 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0201_first hr
  · exact w150D5Samples0201_second hr
  · exact w150D5Samples0201_third hr
  · exact w150D5Samples0201_fourth hr
  · exact w150D5Samples0201_fifth hr

theorem w150D5Charge0201_checked :
    blockCheck w150D5Packet0201 w150D5Samples0201 MeshSide.shared 20000000 w150D5Charge0201 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0201_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0201 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0201 b :=
  blockPrices_sound w150D5Charge0201_checked w150D5Charge0201_columns hb

theorem w150D5Charge0201_peak :
    packetPeaks w150D5Packet0201 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0201_checked w150D5Charge0201_columns (by decide)

def w150D5Charge0202 : Component → Lanes × Lanes
  | .rough => (⟨2777551744864716880000000, 0⟩, ⟨2777553851859915780000000, 0⟩)
  | .score .first => (⟨0, 3333064622231898936⟩, ⟨0, 3333062093837660256⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 3610820007417890514⟩, ⟨0, 3610817268324131944⟩)
  | .residual .third => (⟨3610817268324131944, 0⟩, ⟨3610820007417890514, 0⟩)
  | .score .fourth => (⟨370340140063570755176104, 0⟩, ⟨370340420996193708669474, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2040966687030203908215664, 0⟩, ⟨2040968235266710622487084, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0202_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0202 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0202_first hr
  · exact w150D5Samples0202_second hr
  · exact w150D5Samples0202_third hr
  · exact w150D5Samples0202_fourth hr
  · exact w150D5Samples0202_fifth hr

theorem w150D5Charge0202_checked :
    blockCheck w150D5Packet0202 w150D5Samples0202 MeshSide.shared 20000000 w150D5Charge0202 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0202_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0202 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0202 b :=
  blockPrices_sound w150D5Charge0202_checked w150D5Charge0202_columns hb

theorem w150D5Charge0202_peak :
    packetPeaks w150D5Packet0202 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0202_checked w150D5Charge0202_columns (by decide)

def w150D5Charge0203 : Component → Lanes × Lanes
  | .rough => (⟨2123834543002342540000000, 0⟩, ⟨2123835123714922060000000, 0⟩)
  | .score .first => (⟨67741302695344826401800, 121117483160285123233584⟩, ⟨67741308915242414792352, 121117435016786937562848⟩)
  | .residual .first => (⟨67741302695344826401800, 0⟩, ⟨67741308915242414792352, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨250304301791506146525000, 41689280341844009469064⟩, ⟨250304401286452899192540, 41689276513708754417452⟩)
  | .residual .third => (⟨109430579209053580819252, 0⟩, ⟨109430589257086424261416, 0⟩)
  | .score .fourth => (⟨213200151669777762876082, 0⟩, ⟨213200201282243255756608, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1515606538594433943872812, 0⟩, ⟨1515606888703380124810588, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0203_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0203 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0203_first hr
  · exact w150D5Samples0203_second hr
  · exact w150D5Samples0203_third hr
  · exact w150D5Samples0203_fourth hr
  · exact w150D5Samples0203_fifth hr

theorem w150D5Charge0203_checked :
    blockCheck w150D5Packet0203 w150D5Samples0203 MeshSide.shared 20000000 w150D5Charge0203 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0203_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0203 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0203 b :=
  blockPrices_sound w150D5Charge0203_checked w150D5Charge0203_columns hb

theorem w150D5Charge0203_peak :
    packetPeaks w150D5Packet0203 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0203_checked w150D5Charge0203_columns (by decide)

def w150D5Charge0204 : Component → Lanes × Lanes
  | .rough => (⟨643187776050690420000000, 0⟩, ⟨643187888395009500000000, 0⟩)
  | .score .first => (⟨0, 140524528550302106033296⟩, ⟨0, 140524503072382379794480⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨305788206811716999650618, 0⟩, ⟨305788260376026423536862, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨197634535461415336722460, 0⟩, ⟨197634568076153692145300, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0204_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0204 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0204_first hr
  · exact w150D5Samples0204_second hr
  · exact w150D5Samples0204_third hr
  · exact w150D5Samples0204_fourth hr
  · exact w150D5Samples0204_fifth hr

theorem w150D5Charge0204_checked :
    blockCheck w150D5Packet0204 w150D5Samples0204 MeshSide.shared 20000000 w150D5Charge0204 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0204_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0204 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0204 b :=
  blockPrices_sound w150D5Charge0204_checked w150D5Charge0204_columns hb

theorem w150D5Charge0204_peak :
    packetPeaks w150D5Packet0204 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0204_checked w150D5Charge0204_columns (by decide)

def w150D5Charge0205 : Component → Lanes × Lanes
  | .rough => (⟨58626548757144260000000, 0⟩, ⟨58626551797617000000000, 0⟩)
  | .score .first => (⟨1910016183321759869096, 53798251528418232⟩, ⟨1910016290914269058456, 53798248812327024⟩)
  | .residual .first => (⟨1910016183321759869096, 0⟩, ⟨1910016290914269058456, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨22807738461966415290584, 21267354840375278773008⟩, ⟨22807739388579709042112, 21267350326534235037660⟩)
  | .residual .third => (⟨21704346994298342011820, 0⟩, ⟨21704351600888762827216, 0⟩)
  | .score .fourth => (⟨21882383328359006825820, 0⟩, ⟨21882387972736349830416, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨75901463341297765107300, 0⟩, ⟨75901471457026272167192, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0205_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0205 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0205_first hr
  · exact w150D5Samples0205_second hr
  · exact w150D5Samples0205_third hr
  · exact w150D5Samples0205_fourth hr
  · exact w150D5Samples0205_fifth hr

theorem w150D5Charge0205_checked :
    blockCheck w150D5Packet0205 w150D5Samples0205 MeshSide.shared 20000000 w150D5Charge0205 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0205_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0205 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0205 b :=
  blockPrices_sound w150D5Charge0205_checked w150D5Charge0205_columns hb

theorem w150D5Charge0205_peak :
    packetPeaks w150D5Packet0205 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0205_checked w150D5Charge0205_columns (by decide)

def w150D5Charge0206 : Component → Lanes × Lanes
  | .rough => (⟨1890644780583505420000000, 0⟩, ⟨1890645946954306640000000, 0⟩)
  | .score .first => (⟨873085804530331169541712, 0⟩, ⟨873086342422694062702424, 0⟩)
  | .residual .first => (⟨873085804530331169541712, 0⟩, ⟨873086342422694062702424, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 1814180443444661206917766⟩, ⟨0, 1814179312718230110700188⟩)
  | .residual .third => (⟨2687265117248561280241900, 0⟩, ⟨2687266785867355269620190, 0⟩)
  | .score .fourth => (⟨4385388437597569757622156, 0⟩, ⟨4385391208485446326101840, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2740266259825770276191036, 0⟩, ⟨2740267946595277143491256, 0⟩)
  | .residual .fifth => (⟨526645050176633370, 0⟩, ⟨526645388576209446, 0⟩)

private theorem w150D5Charge0206_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0206 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0206_first hr
  · exact w150D5Samples0206_second hr
  · exact w150D5Samples0206_third hr
  · exact w150D5Samples0206_fourth hr
  · exact w150D5Samples0206_fifth hr

theorem w150D5Charge0206_checked :
    blockCheck w150D5Packet0206 w150D5Samples0206 MeshSide.shared 20000000 w150D5Charge0206 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0206_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0206 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0206 b :=
  blockPrices_sound w150D5Charge0206_checked w150D5Charge0206_columns hb

theorem w150D5Charge0206_peak :
    packetPeaks w150D5Packet0206 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0206_checked w150D5Charge0206_columns (by decide)

def w150D5Charge0207 : Component → Lanes × Lanes
  | .rough => (⟨268395372286902460000000, 0⟩, ⟨268395480041750020000000, 0⟩)
  | .score .first => (⟨34468604157610885373544, 149067663516261552⟩, ⟨34468615075990204458720, 149067590816441808⟩)
  | .residual .first => (⟨34468604157610885373544, 0⟩, ⟨34468615075990204458720, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 66381986363622693979610⟩, ⟨0, 66381963912015954277078⟩)
  | .residual .third => (⟨100850568069626839650622, 0⟩, ⟨100850601439612898438330, 0⟩)
  | .score .fourth => (⟨161306578757746667858524, 0⟩, ⟨161306640649548486949988, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨232349573925790800315768, 0⟩, ⟨232349659054566541753914, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0207_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0207 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0207_first hr
  · exact w150D5Samples0207_second hr
  · exact w150D5Samples0207_third hr
  · exact w150D5Samples0207_fourth hr
  · exact w150D5Samples0207_fifth hr

theorem w150D5Charge0207_checked :
    blockCheck w150D5Packet0207 w150D5Samples0207 MeshSide.shared 20000000 w150D5Charge0207 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0207_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0207 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0207 b :=
  blockPrices_sound w150D5Charge0207_checked w150D5Charge0207_columns hb

theorem w150D5Charge0207_peak :
    packetPeaks w150D5Packet0207 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0207_checked w150D5Charge0207_columns (by decide)

def w150D5Charge0208 : Component → Lanes × Lanes
  | .rough => (⟨1974777011971530220000000, 0⟩, ⟨1974777417441090420000000, 0⟩)
  | .score .first => (⟨87231488808325895703784, 1877580368067293232⟩, ⟨87231499408389803700540, 1877579944122520920⟩)
  | .residual .first => (⟨87231488808325895703784, 0⟩, ⟨87231499408389803700540, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 50533548145129488755484⟩, ⟨0, 50533541750514149816658⟩)
  | .residual .third => (⟨137765030558840045520442, 0⟩, ⟨137765047553519292456024, 0⟩)
  | .score .fourth => (⟨788423161435053988644856, 2229691132881780⟩, ⟨788423323584422316227528, 2229691075562988⟩)
  | .residual .fourth => (⟨2229691075562988, 0⟩, ⟨2229691132881780, 0⟩)
  | .score .fifth => (⟨1246453368856169021728764, 0⟩, ⟨1246453605524708230497468, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0208_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0208 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0208_first hr
  · exact w150D5Samples0208_second hr
  · exact w150D5Samples0208_third hr
  · exact w150D5Samples0208_fourth hr
  · exact w150D5Samples0208_fifth hr

theorem w150D5Charge0208_checked :
    blockCheck w150D5Packet0208 w150D5Samples0208 MeshSide.shared 20000000 w150D5Charge0208 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0208_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0208 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0208 b :=
  blockPrices_sound w150D5Charge0208_checked w150D5Charge0208_columns hb

theorem w150D5Charge0208_peak :
    packetPeaks w150D5Packet0208 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0208_checked w150D5Charge0208_columns (by decide)

def w150D5ChargePage013 : Component → Lanes × Lanes
  | .rough => (⟨241337148167056397480000000, 0⟩, ⟨241337390461142751200000000, 0⟩)
  | .score .first => (⟨32150877445976391533203292, 361444038474682828425240⟩, ⟨32150894583808604111462894, 361443918005663094915872⟩)
  | .residual .first => (⟨32150877445976391533203292, 0⟩, ⟨32150894583808604111462894, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨7741013908407913447217036, 6819627064168049764720460⟩, ⟨7741018045753016484370792, 6819624585894966335447150⟩)
  | .residual .third => (⟨35028536640646475698512680, 0⟩, ⟨35028553640161380964316160, 0⟩)
  | .score .fourth => (⟨372488786279324278181239114, 3309853089678887190821596⟩, ⟨372489207799072831196391884, 3309851676192850397147636⟩)
  | .residual .fourth => (⟨3309851676192850397147636, 0⟩, ⟨3309853089678887190821596, 0⟩)
  | .score .fifth => (⟨89672770268231617016828296, 52144621248811741440⟩, ⟨89672816015289336151839378, 52144547720237979328⟩)
  | .residual .fifth => (⟨283806078978027173582, 0⟩, ⟨283806477822399918456, 0⟩)

theorem w150D5ChargePage013_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page013.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage013 b := by
  have h1 := w150D5Charge0193_price hb
  have h2 := w150D5Charge0194_price hb
  have h3 := w150D5Charge0195_price hb
  have h4 := w150D5Charge0196_price hb
  have h5 := w150D5Charge0197_price hb
  have h6 := w150D5Charge0198_price hb
  have h7 := w150D5Charge0199_price hb
  have h8 := w150D5Charge0200_price hb
  have h9 := w150D5Charge0201_price hb
  have h10 := w150D5Charge0202_price hb
  have h11 := w150D5Charge0203_price hb
  have h12 := w150D5Charge0204_price hb
  have h13 := w150D5Charge0205_price hb
  have h14 := w150D5Charge0206_price hb
  have h15 := w150D5Charge0207_price hb
  have h16 := w150D5Charge0208_price hb
  simp only [w150D5Page013, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage013_peak :
    packetPeaks (w150D5Page013.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page013, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0193_peak, w150D5Charge0194_peak, w150D5Charge0195_peak, w150D5Charge0196_peak, w150D5Charge0197_peak, w150D5Charge0198_peak, w150D5Charge0199_peak, w150D5Charge0200_peak, w150D5Charge0201_peak, w150D5Charge0202_peak, w150D5Charge0203_peak, w150D5Charge0204_peak, w150D5Charge0205_peak, w150D5Charge0206_peak, w150D5Charge0207_peak, w150D5Charge0208_peak]


end Goldbach.DS7.Finite
