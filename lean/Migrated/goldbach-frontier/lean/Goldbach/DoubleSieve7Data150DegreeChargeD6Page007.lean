import Goldbach.DoubleSieve7Data150DegreeD6Page007
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0020
import Goldbach.DoubleSieve7Data150SamplesD6Part0021
import Goldbach.DoubleSieve7Data150SamplesD6Part0022
import Goldbach.DoubleSieve7Data150SamplesD6Part0023
import Goldbach.DoubleSieve7Data150SamplesD6Part0024

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0097 : Component → Lanes × Lanes
  | .rough => (⟨154964217717088620000000, 0⟩, ⟨154964253253314440000000, 0⟩)
  | .score .first => (⟨0, 1453088629833669939908876⟩, ⟨0, 1453088296613042587650498⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1859571039039773280000000⟩, ⟨0, 1859570612605063440000000⟩)
  | .residual .second => (⟨1859570612605063440000000, 0⟩, ⟨1859571039039773280000000, 0⟩)
  | .score .third => (⟨0, 655618702600687495913672⟩, ⟨0, 655618552254954345774156⟩)
  | .residual .third => (⟨655618552254954345774156, 0⟩, ⟨655618702600687495913672, 0⟩)
  | .score .fourth => (⟨315095004438552061426248, 0⟩, ⟨315095076695795684755376, 0⟩)
  | .residual .fourth => (⟨1544475608166511378573752, 0⟩, ⟨1544475962343977595244624, 0⟩)
  | .score .fifth => (⟨660998011101628903546560, 0⟩, ⟨660998162680973704046720, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0097_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0097 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0097_first hr
  · exact w150D6Samples0097_second hr
  · exact w150D6Samples0097_third hr
  · exact w150D6Samples0097_fourth hr
  · exact w150D6Samples0097_fifth hr

theorem w150D6Charge0097_checked :
    blockCheck w150D6Packet0097 w150D6Samples0097 MeshSide.shared 20000000 w150D6Charge0097 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0097_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0097 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0097 b :=
  blockPrices_sound w150D6Charge0097_checked w150D6Charge0097_columns hb

theorem w150D6Charge0097_peak :
    packetPeaks w150D6Packet0097 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0097_checked w150D6Charge0097_columns (by decide)

def w150D6Charge0098 : Component → Lanes × Lanes
  | .rough => (⟨77535468270640000000, 0⟩, ⟨77535471772780000000, 0⟩)
  | .score .first => (⟨0, 757462283351890309690⟩, ⟨0, 757462249138659895720⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 930425661273360000000⟩, ⟨0, 930425619247680000000⟩)
  | .residual .second => (⟨930425619247680000000, 0⟩, ⟨930425661273360000000, 0⟩)
  | .score .third => (⟨0, 363030500841928881922⟩, ⟨0, 363030484449081307012⟩)
  | .residual .third => (⟨363030484449081307012, 0⟩, ⟨363030500841928881922, 0⟩)
  | .score .fourth => (⟨147588068876642790572, 0⟩, ⟨147588075531051339332, 0⟩)
  | .residual .fourth => (⟨782837550371037209428, 0⟩, ⟨782837585742308660668, 0⟩)
  | .score .fifth => (⟨381792800926506206172, 0⟩, ⟨381792818161770649062, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0098_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0098 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0098_first hr
  · exact w150D6Samples0098_second hr
  · exact w150D6Samples0098_third hr
  · exact w150D6Samples0098_fourth hr
  · exact w150D6Samples0098_fifth hr

theorem w150D6Charge0098_checked :
    blockCheck w150D6Packet0098 w150D6Samples0098 MeshSide.shared 20000000 w150D6Charge0098 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0098_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0098 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0098 b :=
  blockPrices_sound w150D6Charge0098_checked w150D6Charge0098_columns hb

theorem w150D6Charge0098_peak :
    packetPeaks w150D6Packet0098 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0098_checked w150D6Charge0098_columns (by decide)

def w150D6Charge0099 : Component → Lanes × Lanes
  | .rough => (⟨1341618816944560000000, 0⟩, ⟨1341619184205280000000, 0⟩)
  | .score .first => (⟨0, 13106593761819260663440⟩, ⟨0, 13106590173962797083880⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 16099430210463360000000⟩, ⟨0, 16099425803334720000000⟩)
  | .residual .second => (⟨16099425803334720000000, 0⟩, ⟨16099430210463360000000, 0⟩)
  | .score .third => (⟨0, 6181774421881279199104⟩, ⟨0, 6181772729655234889408⟩)
  | .residual .third => (⟨6181772729655234889408, 0⟩, ⟨6181774421881279199104, 0⟩)
  | .score .fourth => (⟨2295668509298186701448, 0⟩, ⟨2295669137724725564624, 0⟩)
  | .residual .fourth => (⟨13803757294036533298552, 0⟩, ⟨13803761072738634435376, 0⟩)
  | .score .fifth => (⟨6396879841051223972448, 0⟩, ⟨6396881592161648562624, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0099_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0099 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0099_first hr
  · exact w150D6Samples0099_second hr
  · exact w150D6Samples0099_third hr
  · exact w150D6Samples0099_fourth hr
  · exact w150D6Samples0099_fifth hr

theorem w150D6Charge0099_checked :
    blockCheck w150D6Packet0099 w150D6Samples0099 MeshSide.shared 20000000 w150D6Charge0099 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0099_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0099 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0099 b :=
  blockPrices_sound w150D6Charge0099_checked w150D6Charge0099_columns hb

theorem w150D6Charge0099_peak :
    packetPeaks w150D6Packet0099 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0099_checked w150D6Charge0099_columns (by decide)

def w150D6Charge0100 : Component → Lanes × Lanes
  | .rough => (⟨51187035401420000000, 0⟩, ⟨51187063172940000000, 0⟩)
  | .score .first => (⟨0, 500058474689828087370⟩, ⟨0, 500058203383309014410⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 614244758075280000000⟩, ⟨0, 614244424817040000000⟩)
  | .residual .second => (⟨614244424817040000000, 0⟩, ⟨614244758075280000000, 0⟩)
  | .score .third => (⟨0, 239595059080136103678⟩, ⟨0, 239594929087935678654⟩)
  | .residual .third => (⟨239594929087935678654, 0⟩, ⟨239595059080136103678, 0⟩)
  | .score .fourth => (⟨97255735809352890224, 0⟩, ⟨97255788575440845168, 0⟩)
  | .residual .fourth => (⟨516988689007687109776, 0⟩, ⟨516988969499839154832, 0⟩)
  | .score .fifth => (⟨251905667037154195754, 0⟩, ⟨251905803708544038378, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0100_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0100 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0100_first hr
  · exact w150D6Samples0100_second hr
  · exact w150D6Samples0100_third hr
  · exact w150D6Samples0100_fourth hr
  · exact w150D6Samples0100_fifth hr

theorem w150D6Charge0100_checked :
    blockCheck w150D6Packet0100 w150D6Samples0100 MeshSide.shared 20000000 w150D6Charge0100 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0100_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0100 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0100 b :=
  blockPrices_sound w150D6Charge0100_checked w150D6Charge0100_columns hb

theorem w150D6Charge0100_peak :
    packetPeaks w150D6Packet0100 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0100_checked w150D6Charge0100_columns (by decide)

def w150D6Charge0101 : Component → Lanes × Lanes
  | .rough => (⟨7249514045356420000000, 0⟩, ⟨7249515141780500000000, 0⟩)
  | .score .first => (⟨0, 70822220680869593807750⟩, ⟨0, 70822209969644548416910⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 86994181701366000000000⟩, ⟨0, 86994168544277040000000⟩)
  | .residual .second => (⟨86994168544277040000000, 0⟩, ⟨86994181701366000000000, 0⟩)
  | .score .third => (⟨0, 32873795627269176731950⟩, ⟨0, 32873790655402724724758⟩)
  | .residual .third => (⟨32873790655402724724758, 0⟩, ⟨32873795627269176731950, 0⟩)
  | .score .fourth => (⟨11035423415554476002748, 0⟩, ⟨11035425084563445446700, 0⟩)
  | .residual .fourth => (⟨75958745128722563997252, 0⟩, ⟨75958756616802554553300, 0⟩)
  | .score .fifth => (⟨33454933449820631421218, 0⟩, ⟨33454938509579726953450, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0101_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0101 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0101_first hr
  · exact w150D6Samples0101_second hr
  · exact w150D6Samples0101_third hr
  · exact w150D6Samples0101_fourth hr
  · exact w150D6Samples0101_fifth hr

theorem w150D6Charge0101_checked :
    blockCheck w150D6Packet0101 w150D6Samples0101 MeshSide.shared 20000000 w150D6Charge0101 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0101_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0101 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0101 b :=
  blockPrices_sound w150D6Charge0101_checked w150D6Charge0101_columns hb

theorem w150D6Charge0101_peak :
    packetPeaks w150D6Packet0101 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0101_checked w150D6Charge0101_columns (by decide)

def w150D6Charge0102 : Component → Lanes × Lanes
  | .rough => (⟨116483919286602820000000, 0⟩, ⟨116483975881542240000000, 0⟩)
  | .score .first => (⟨0, 1137959392363106245757520⟩, ⟨0, 1137958839473814943544110⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1397807710578506880000000⟩, ⟨0, 1397807031439233840000000⟩)
  | .residual .second => (⟨1397807031439233840000000, 0⟩, ⟨1397807710578506880000000, 0⟩)
  | .score .third => (⟨0, 519698267206463610076320⟩, ⟨0, 519698014705707805351260⟩)
  | .residual .third => (⟨519698014705707805351260, 0⟩, ⟨519698267206463610076320, 0⟩)
  | .score .fourth => (⟨155312727183558647320210, 0⟩, ⟨155312802643883471052720, 0⟩)
  | .residual .fourth => (⟨1242494304255675192679790, 0⟩, ⟨1242494907934623408947280, 0⟩)
  | .score .fifth => (⟨519697082834353512528700, 0⟩, ⟨519697335334656557738400, 0⟩)
  | .residual .fifth => (⟨931871354292822560, 0⟩, ⟨931871807052337920, 0⟩)

private theorem w150D6Charge0102_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0102 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0102_first hr
  · exact w150D6Samples0102_second hr
  · exact w150D6Samples0102_third hr
  · exact w150D6Samples0102_fourth hr
  · exact w150D6Samples0102_fifth hr

theorem w150D6Charge0102_checked :
    blockCheck w150D6Packet0102 w150D6Samples0102 MeshSide.shared 20000000 w150D6Charge0102 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0102_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0102 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0102 b :=
  blockPrices_sound w150D6Charge0102_checked w150D6Charge0102_columns hb

theorem w150D6Charge0102_peak :
    packetPeaks w150D6Packet0102 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0102_checked w150D6Charge0102_columns (by decide)

def w150D6Charge0103 : Component → Lanes × Lanes
  | .rough => (⟨113780851053546480000000, 0⟩, ⟨113780926393717280000000, 0⟩)
  | .score .first => (⟨0, 703453466626555007445388⟩, ⟨0, 703452995540293080781736⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1365371116724607360000000⟩, ⟨0, 1365370212642557760000000⟩)
  | .residual .second => (⟨1365370212642557760000000, 0⟩, ⟨1365371116724607360000000, 0⟩)
  | .score .third => (⟨0, 169559423042084233181306⟩, ⟨0, 169559287628582798671576⟩)
  | .residual .third => (⟨169559287628582798671576, 0⟩, ⟨169559423042084233181306, 0⟩)
  | .score .fourth => (⟨920884362901803544105368, 0⟩, ⟨920884997626129430602746, 0⟩)
  | .residual .fourth => (⟨444485849740754215894632, 0⟩, ⟨444486119098477929397254, 0⟩)
  | .score .fifth => (⟨278444548090556540486880, 0⟩, ⟨278444753218357578667994, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0103_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0103 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0103_first hr
  · exact w150D6Samples0103_second hr
  · exact w150D6Samples0103_third hr
  · exact w150D6Samples0103_fourth hr
  · exact w150D6Samples0103_fifth hr

theorem w150D6Charge0103_checked :
    blockCheck w150D6Packet0103 w150D6Samples0103 MeshSide.shared 20000000 w150D6Charge0103 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0103_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0103 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0103 b :=
  blockPrices_sound w150D6Charge0103_checked w150D6Charge0103_columns hb

theorem w150D6Charge0103_peak :
    packetPeaks w150D6Packet0103 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0103_checked w150D6Charge0103_columns (by decide)

def w150D6Charge0104 : Component → Lanes × Lanes
  | .rough => (⟨201316513235281480000000, 0⟩, ⟨201316747791039700000000, 0⟩)
  | .score .first => (⟨0, 1341162979561224016248370⟩, ⟨0, 1341161417800778349479016⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2415800973492476400000000⟩, ⟨0, 2415798158823377760000000⟩)
  | .residual .second => (⟨2415798158823377760000000, 0⟩, ⟨2415800973492476400000000, 0⟩)
  | .score .third => (⟨0, 478784102819976969650792⟩, ⟨0, 478783563449388484139742⟩)
  | .residual .third => (⟨478783563449388484139742, 0⟩, ⟨478784102819976969650792, 0⟩)
  | .score .fourth => (⟨1631530084342036398167742, 0⟩, ⟨1631531953732608062789928, 0⟩)
  | .residual .fourth => (⟨784268074481341361832258, 0⟩, ⟨784269019759868337210072, 0⟩)
  | .score .fifth => (⟨640565465390102029870378, 0⟩, ⟨640566194399017721738446, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0104_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0104 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0104_first hr
  · exact w150D6Samples0104_second hr
  · exact w150D6Samples0104_third hr
  · exact w150D6Samples0104_fourth hr
  · exact w150D6Samples0104_fifth hr

theorem w150D6Charge0104_checked :
    blockCheck w150D6Packet0104 w150D6Samples0104 MeshSide.shared 20000000 w150D6Charge0104 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0104_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0104 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0104 b :=
  blockPrices_sound w150D6Charge0104_checked w150D6Charge0104_columns hb

theorem w150D6Charge0104_peak :
    packetPeaks w150D6Packet0104 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0104_checked w150D6Charge0104_columns (by decide)

def w150D6Charge0105 : Component → Lanes × Lanes
  | .rough => (⟨84623490452631400000000, 0⟩, ⟨84623507625071580000000, 0⟩)
  | .score .first => (⟨0, 561119413385581718353026⟩, ⟨0, 561119299518999835545580⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1015482091500858960000000⟩, ⟨0, 1015481885431576800000000⟩)
  | .residual .second => (⟨1015481885431576800000000, 0⟩, ⟨1015482091500858960000000, 0⟩)
  | .score .third => (⟨0, 143209470521858523271698⟩, ⟨0, 143209441460713047691340⟩)
  | .residual .third => (⟨143209441460713047691340, 0⟩, ⟨143209470521858523271698, 0⟩)
  | .score .fourth => (⟨586723321284309802455180, 0⟩, ⟨586723440346653875884146, 0⟩)
  | .residual .fourth => (⟨428758564147266997544820, 0⟩, ⟨428758651154205084115854, 0⟩)
  | .score .fifth => (⟨214813193252103888907480, 0⟩, ⟨214813236843625477837956, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0105_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0105 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0105_first hr
  · exact w150D6Samples0105_second hr
  · exact w150D6Samples0105_third hr
  · exact w150D6Samples0105_fourth hr
  · exact w150D6Samples0105_fifth hr

theorem w150D6Charge0105_checked :
    blockCheck w150D6Packet0105 w150D6Samples0105 MeshSide.shared 20000000 w150D6Charge0105 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0105_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0105 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0105 b :=
  blockPrices_sound w150D6Charge0105_checked w150D6Charge0105_columns hb

theorem w150D6Charge0105_peak :
    packetPeaks w150D6Packet0105 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0105_checked w150D6Charge0105_columns (by decide)

def w150D6Charge0106 : Component → Lanes × Lanes
  | .rough => (⟨791717985508405940000000, 0⟩, ⟨791718213541648380000000, 0⟩)
  | .score .first => (⟨0, 5615113615753672909397454⟩, ⟨0, 5615111998470474710061002⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9500618562499780560000000⟩, ⟨0, 9500615826100871280000000⟩)
  | .residual .second => (⟨9500615826100871280000000, 0⟩, ⟨9500618562499780560000000, 0⟩)
  | .score .third => (⟨0, 2880392729832308895940116⟩, ⟨0, 2880391905335974751804852⟩)
  | .residual .third => (⟨2880391905335974751804852, 0⟩, ⟨2880392729832308895940116, 0⟩)
  | .score .fourth => (⟨6960659235645238267454686, 0⟩, ⟨6960661243252758232352430, 0⟩)
  | .residual .fourth => (⟨2539956590455633012545314, 0⟩, ⟨2539957319247022327647570, 0⟩)
  | .score .fifth => (⟨3411558842108698123554490, 0⟩, ⟨3411559817924733079829982, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0106_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0106 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0106_first hr
  · exact w150D6Samples0106_second hr
  · exact w150D6Samples0106_third hr
  · exact w150D6Samples0106_fourth hr
  · exact w150D6Samples0106_fifth hr

theorem w150D6Charge0106_checked :
    blockCheck w150D6Packet0106 w150D6Samples0106 MeshSide.shared 20000000 w150D6Charge0106 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0106_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0106 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0106 b :=
  blockPrices_sound w150D6Charge0106_checked w150D6Charge0106_columns hb

theorem w150D6Charge0106_peak :
    packetPeaks w150D6Packet0106 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0106_checked w150D6Charge0106_columns (by decide)

def w150D6Charge0107 : Component → Lanes × Lanes
  | .rough => (⟨142806295288365260000000, 0⟩, ⟨142806431079706120000000, 0⟩)
  | .score .first => (⟨0, 1009532406462106696836156⟩, ⟨0, 1009531446521030663650938⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1713677172956473440000000⟩, ⟨0, 1713675543460383120000000⟩)
  | .residual .second => (⟨1713675543460383120000000, 0⟩, ⟨1713677172956473440000000, 0⟩)
  | .score .third => (⟨0, 471261979437114918442436⟩, ⟨0, 471261531324970386335878⟩)
  | .residual .third => (⟨471261531324970386335878, 0⟩, ⟨471261979437114918442436, 0⟩)
  | .score .fourth => (⟨1118650108047238308566614, 0⟩, ⟨1118651171746830950364068, 0⟩)
  | .residual .fourth => (⟨595025435413144811433386, 0⟩, ⟨595026001209642489635932, 0⟩)
  | .score .fifth => (⟨579451309303474859417884, 0⟩, ⟨579451860290881223512808, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0107_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0107 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0107_first hr
  · exact w150D6Samples0107_second hr
  · exact w150D6Samples0107_third hr
  · exact w150D6Samples0107_fourth hr
  · exact w150D6Samples0107_fifth hr

theorem w150D6Charge0107_checked :
    blockCheck w150D6Packet0107 w150D6Samples0107 MeshSide.shared 20000000 w150D6Charge0107 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0107_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0107 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0107 b :=
  blockPrices_sound w150D6Charge0107_checked w150D6Charge0107_columns hb

theorem w150D6Charge0107_peak :
    packetPeaks w150D6Packet0107 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0107_checked w150D6Charge0107_columns (by decide)

def w150D6Charge0108 : Component → Lanes × Lanes
  | .rough => (⟨572209640527209760000000, 0⟩, ⟨572209939177921320000000, 0⟩)
  | .score .first => (⟨0, 4045087273257353553887916⟩, ⟨0, 4045085162024902373106288⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6866519270135055840000000⟩, ⟨0, 6866515686326517120000000⟩)
  | .residual .second => (⟨6866515686326517120000000, 0⟩, ⟨6866519270135055840000000, 0⟩)
  | .score .third => (⟨0, 1747444181073403789963980⟩, ⟨0, 1747443269038480316390640⟩)
  | .residual .third => (⟨1747443269038480316390640, 0⟩, ⟨1747444181073403789963980, 0⟩)
  | .score .fourth => (⟨4558606635760115338560672, 0⟩, ⟨4558609015012436633831304, 0⟩)
  | .residual .fourth => (⟨2307909050566401781439328, 0⟩, ⟨2307910255122619206168696, 0⟩)
  | .score .fifth => (⟨2135073586412870495199136, 0⟩, ⟨2135074700761879413799752, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0108_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0108 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0108_first hr
  · exact w150D6Samples0108_second hr
  · exact w150D6Samples0108_third hr
  · exact w150D6Samples0108_fourth hr
  · exact w150D6Samples0108_fifth hr

theorem w150D6Charge0108_checked :
    blockCheck w150D6Packet0108 w150D6Samples0108 MeshSide.shared 20000000 w150D6Charge0108 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0108_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0108 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0108 b :=
  blockPrices_sound w150D6Charge0108_checked w150D6Charge0108_columns hb

theorem w150D6Charge0108_peak :
    packetPeaks w150D6Packet0108 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0108_checked w150D6Charge0108_columns (by decide)

def w150D6Charge0109 : Component → Lanes × Lanes
  | .rough => (⟨66172537119352420000000, 0⟩, ⟨66172602447664060000000, 0⟩)
  | .score .first => (⟨0, 466262698141810879644758⟩, ⟨0, 466262237828120264160506⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 794071229371968720000000⟩, ⟨0, 794070445432229040000000⟩)
  | .residual .second => (⟨794070445432229040000000, 0⟩, ⟨794071229371968720000000, 0⟩)
  | .score .third => (⟨0, 184774618058444174370780⟩, ⟨0, 184774435641350313947460⟩)
  | .residual .third => (⟨184774435641350313947460, 0⟩, ⟨184774618058444174370780, 0⟩)
  | .score .fourth => (⟨461002374752860586416724, 0⟩, ⟨461002829873793161741132, 0⟩)
  | .residual .fourth => (⟨333068070679368453583276, 0⟩, ⟨333068399498175558258868, 0⟩)
  | .score .fifth => (⟨236989364937460526377910, 0⟩, ⟨236989598903328573355130, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0109_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0109 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0109_first hr
  · exact w150D6Samples0109_second hr
  · exact w150D6Samples0109_third hr
  · exact w150D6Samples0109_fourth hr
  · exact w150D6Samples0109_fifth hr

theorem w150D6Charge0109_checked :
    blockCheck w150D6Packet0109 w150D6Samples0109 MeshSide.shared 20000000 w150D6Charge0109 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0109_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0109 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0109 b :=
  blockPrices_sound w150D6Charge0109_checked w150D6Charge0109_columns hb

theorem w150D6Charge0109_peak :
    packetPeaks w150D6Packet0109 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0109_checked w150D6Charge0109_columns (by decide)

def w150D6Charge0110 : Component → Lanes × Lanes
  | .rough => (⟨446034374387203440000000, 0⟩, ⟨446034551299993960000000, 0⟩)
  | .score .first => (⟨0, 3142830501763779531197828⟩, ⟨0, 3142829255208075319747992⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5352414615599927520000000⟩, ⟨0, 5352412492646441280000000⟩)
  | .residual .second => (⟨5352412492646441280000000, 0⟩, ⟨5352414615599927520000000, 0⟩)
  | .score .third => (⟨0, 1135674976310351581198432⟩, ⟨0, 1135674525862222401027648⟩)
  | .residual .third => (⟨1135674525862222401027648, 0⟩, ⟨1135674976310351581198432, 0⟩)
  | .score .fourth => (⟨3166846511338203553618920, 0⟩, ⟨3166847767419989265966780, 0⟩)
  | .residual .fourth => (⟨2185565981308237726381080, 0⟩, ⟨2185566848179938254033220, 0⟩)
  | .score .fifth => (⟨1451868962916872500448808, 0⟩, ⟨1451869538778744249433372, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0110_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0110 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0110_first hr
  · exact w150D6Samples0110_second hr
  · exact w150D6Samples0110_third hr
  · exact w150D6Samples0110_fourth hr
  · exact w150D6Samples0110_fifth hr

theorem w150D6Charge0110_checked :
    blockCheck w150D6Packet0110 w150D6Samples0110 MeshSide.shared 20000000 w150D6Charge0110 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0110_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0110 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0110 b :=
  blockPrices_sound w150D6Charge0110_checked w150D6Charge0110_columns hb

theorem w150D6Charge0110_peak :
    packetPeaks w150D6Packet0110 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0110_checked w150D6Charge0110_columns (by decide)

def w150D6Charge0111 : Component → Lanes × Lanes
  | .rough => (⟨16206473482280660000000, 0⟩, ⟨16206475646090840000000, 0⟩)
  | .score .first => (⟨0, 113819412255441642596132⟩, ⟨0, 113819397058824666878318⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 194477707753090080000000⟩, ⟨0, 194477681787367920000000⟩)
  | .residual .second => (⟨194477681787367920000000, 0⟩, ⟨194477707753090080000000, 0⟩)
  | .score .third => (⟨0, 37025649735105007144388⟩, ⟨0, 37025644791619479045662⟩)
  | .residual .third => (⟨37025644791619479045662, 0⟩, ⟨37025649735105007144388, 0⟩)
  | .score .fourth => (⟨98859577377516178543630, 0⟩, ⟨98859590576770177499620, 0⟩)
  | .residual .fourth => (⟨95618104409851741456370, 0⟩, ⟨95618117176319902500380, 0⟩)
  | .score .fifth => (⟨50323816367437079538616, 0⟩, ⟨50323823086430343024784, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0111_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0111 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0111_first hr
  · exact w150D6Samples0111_second hr
  · exact w150D6Samples0111_third hr
  · exact w150D6Samples0111_fourth hr
  · exact w150D6Samples0111_fifth hr

theorem w150D6Charge0111_checked :
    blockCheck w150D6Packet0111 w150D6Samples0111 MeshSide.shared 20000000 w150D6Charge0111 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0111_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0111 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0111 b :=
  blockPrices_sound w150D6Charge0111_checked w150D6Charge0111_columns hb

theorem w150D6Charge0111_peak :
    packetPeaks w150D6Packet0111 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0111_checked w150D6Charge0111_columns (by decide)

def w150D6Charge0112 : Component → Lanes × Lanes
  | .rough => (⟨234996017993841060000000, 0⟩, ⟨234996078405216560000000, 0⟩)
  | .score .first => (⟨0, 1650396798817088650202888⟩, ⟨0, 1650396374543026657499238⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2819952940862598720000000⟩, ⟨0, 2819952215926092720000000⟩)
  | .residual .second => (⟨2819952215926092720000000, 0⟩, ⟨2819952940862598720000000, 0⟩)
  | .score .third => (⟨0, 479031727458838744891864⟩, ⟨0, 479031604312249404670914⟩)
  | .residual .third => (⟨479031604312249404670914, 0⟩, ⟨479031727458838744891864, 0⟩)
  | .score .fourth => (⟨1464809796806507640331128, 0⟩, ⟨1464810173371078505850528, 0⟩)
  | .residual .fourth => (⟨1355142419119585079668872, 0⟩, ⟨1355142767491520214149472, 0⟩)
  | .score .fifth => (⟨653016992630855673925368, 0⟩, ⟨653017160504571520196768, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0112_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0112 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0112_first hr
  · exact w150D6Samples0112_second hr
  · exact w150D6Samples0112_third hr
  · exact w150D6Samples0112_fourth hr
  · exact w150D6Samples0112_fifth hr

theorem w150D6Charge0112_checked :
    blockCheck w150D6Packet0112 w150D6Samples0112 MeshSide.shared 20000000 w150D6Charge0112 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0112_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0112 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0112 b :=
  blockPrices_sound w150D6Charge0112_checked w150D6Charge0112_columns hb

theorem w150D6Charge0112_peak :
    packetPeaks w150D6Packet0112 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0112_checked w150D6Charge0112_columns (by decide)

def w150D6ChargePage007 : Component → Lanes × Lanes
  | .rough => (⟨2950032171417782380000000, 0⟩, ⟨2950033559403857980000000, 0⟩)
  | .score .first => (⟨0, 21325012923422121364344562⟩, ⟨0, 21325003041197512766516142⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 35400402712846295760000000⟩, ⟨0, 35400386057013388560000000⟩)
  | .residual .second => (⟨35400386057013388560000000, 0⟩, ⟨35400402712846295760000000, 0⟩)
  | .score .third => (⟨0, 8942134023705710464962438⟩, ⟨0, 8942129964604808511450960⟩)
  | .residual .third => (⟨8942129964604808511450960, 0⟩, ⟨8942134023705710464962438, 0⟩)
  | .score .fourth => (⟨21452555675607478985352114, 0⟩, ⟨21452566000385122115886602, 0⟩)
  | .residual .fourth => (⟨13947830381405909574647886, 0⟩, ⟨13947836712461173644113398, 0⟩)
  | .score .fifth => (⟨10873286687105249649597802, 0⟩, ⟨10873291701450811133385626, 0⟩)
  | .residual .fifth => (⟨931871354292822560, 0⟩, ⟨931871807052337920, 0⟩)

theorem w150D6ChargePage007_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page007.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage007 b := by
  have h1 := w150D6Charge0097_price hb
  have h2 := w150D6Charge0098_price hb
  have h3 := w150D6Charge0099_price hb
  have h4 := w150D6Charge0100_price hb
  have h5 := w150D6Charge0101_price hb
  have h6 := w150D6Charge0102_price hb
  have h7 := w150D6Charge0103_price hb
  have h8 := w150D6Charge0104_price hb
  have h9 := w150D6Charge0105_price hb
  have h10 := w150D6Charge0106_price hb
  have h11 := w150D6Charge0107_price hb
  have h12 := w150D6Charge0108_price hb
  have h13 := w150D6Charge0109_price hb
  have h14 := w150D6Charge0110_price hb
  have h15 := w150D6Charge0111_price hb
  have h16 := w150D6Charge0112_price hb
  simp only [w150D6Page007, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage007_peak :
    packetPeaks (w150D6Page007.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page007, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0097_peak, w150D6Charge0098_peak, w150D6Charge0099_peak, w150D6Charge0100_peak, w150D6Charge0101_peak, w150D6Charge0102_peak, w150D6Charge0103_peak, w150D6Charge0104_peak, w150D6Charge0105_peak, w150D6Charge0106_peak, w150D6Charge0107_peak, w150D6Charge0108_peak, w150D6Charge0109_peak, w150D6Charge0110_peak, w150D6Charge0111_peak, w150D6Charge0112_peak]


end Goldbach.DS7.Finite
