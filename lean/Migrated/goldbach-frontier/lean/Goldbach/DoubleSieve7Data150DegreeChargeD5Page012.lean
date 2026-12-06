import Goldbach.DoubleSieve7Data150DegreeD5Page012
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0034
import Goldbach.DoubleSieve7Data150SamplesD5Part0035
import Goldbach.DoubleSieve7Data150SamplesD5Part0036
import Goldbach.DoubleSieve7Data150SamplesD5Part0037

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0177 : Component → Lanes × Lanes
  | .rough => (⟨67211153412490491900000000, 0⟩, ⟨67211234758965116320000000, 0⟩)
  | .score .first => (⟨0, 4136159223696285568797904⟩, ⟨0, 4136154217658641124378430⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨9823661784081200329825392, 0⟩, ⟨9823673673127638025877632, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨43313985856527212539184160, 0⟩, ⟨43314038279969936938005248, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨71022420894080476332978258, 0⟩, ⟨71022506853628398671954096, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0177_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0177 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0177_first hr
  · exact w150D5Samples0177_second hr
  · exact w150D5Samples0177_third hr
  · exact w150D5Samples0177_fourth hr
  · exact w150D5Samples0177_fifth hr

theorem w150D5Charge0177_checked :
    blockCheck w150D5Packet0177 w150D5Samples0177 MeshSide.shared 20000000 w150D5Charge0177 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0177_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0177 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0177 b :=
  blockPrices_sound w150D5Charge0177_checked w150D5Charge0177_columns hb

theorem w150D5Charge0177_peak :
    packetPeaks w150D5Packet0177 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0177_checked w150D5Charge0177_columns (by decide)

def w150D5Charge0178 : Component → Lanes × Lanes
  | .rough => (⟨85253728521204930320000000, 0⟩, ⟨85253789296606981960000000, 0⟩)
  | .score .first => (⟨15675169149849193151558984, 1115340330711512144201046⟩, ⟨15675180305699889191715666, 1115338918753604784832400⟩)
  | .residual .first => (⟨15675169149849193151558984, 0⟩, ⟨15675180305699889191715666, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2648723751856550757864384, 36222655002310683561737712⟩, ⟨2648727105109938049131648, 36222630370488714105464080⟩)
  | .residual .third => (⟨51897799520337907257023064, 0⟩, ⟨51897835308010572753453378, 0⟩)
  | .score .fourth => (⟨156911346810619427022489728, 0⟩, ⟨156911442375610663516018544, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨76941385573551950869124136, 0⟩, ⟨76941448032903993355323836, 0⟩)
  | .residual .fifth => (⟨6792599223355019504, 0⟩, ⟨6792604057575438396, 0⟩)

private theorem w150D5Charge0178_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0178 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0178_first hr
  · exact w150D5Samples0178_second hr
  · exact w150D5Samples0178_third hr
  · exact w150D5Samples0178_fourth hr
  · exact w150D5Samples0178_fifth hr

theorem w150D5Charge0178_checked :
    blockCheck w150D5Packet0178 w150D5Samples0178 MeshSide.shared 20000000 w150D5Charge0178 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0178_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0178 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0178 b :=
  blockPrices_sound w150D5Charge0178_checked w150D5Charge0178_columns hb

theorem w150D5Charge0178_peak :
    packetPeaks w150D5Packet0178 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0178_checked w150D5Charge0178_columns (by decide)

def w150D5Charge0179 : Component → Lanes × Lanes
  | .rough => (⟨121555159581808983360000000, 0⟩, ⟨121555195055098946140000000, 0⟩)
  | .score .first => (⟨15329488810589856638687550, 93715728735734756624⟩, ⟨15329491750745975200874850, 93715690090454338150⟩)
  | .residual .first => (⟨15329488810589856638687550, 0⟩, ⟨15329491750745975200874850, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 31681388761075238162025098⟩, ⟨0, 31681382684647695838324492⟩)
  | .residual .third => (⟨47010871495237552477012042, 0⟩, ⟨47010880511821213362899948, 0⟩)
  | .score .fourth => (⟨253474488471524969618237824, 0⟩, ⟨253474559784703215000839976, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨68982737128368948484328674, 0⟩, ⟨68982753383317108015323950, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0179_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0179 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0179_first hr
  · exact w150D5Samples0179_second hr
  · exact w150D5Samples0179_third hr
  · exact w150D5Samples0179_fourth hr
  · exact w150D5Samples0179_fifth hr

theorem w150D5Charge0179_checked :
    blockCheck w150D5Packet0179 w150D5Samples0179 MeshSide.shared 20000000 w150D5Charge0179 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0179_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0179 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0179 b :=
  blockPrices_sound w150D5Charge0179_checked w150D5Charge0179_columns hb

theorem w150D5Charge0179_peak :
    packetPeaks w150D5Packet0179 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0179_checked w150D5Charge0179_columns (by decide)

def w150D5Charge0180 : Component → Lanes × Lanes
  | .rough => (⟨24931615433138205280000000, 0⟩, ⟨24931621661410521120000000, 0⟩)
  | .score .first => (⟨494475411558721214377558, 29196994569587950222⟩, ⟨494475799770367790272766, 29196988996226044422⟩)
  | .residual .first => (⟨494475411558721214377558, 0⟩, ⟨494475799770367790272766, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 2715103287128022234970074⟩, ⟨0, 2715102695388927994989282⟩)
  | .residual .third => (⟨3209578106947649209366840, 0⟩, ⟨3209579086898390025242840, 0⟩)
  | .score .fourth => (⟨27390426296562314328912700, 0⟩, ⟨27390433565519699821574604, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨8503020099124785267411270, 0⟩, ⟨8503022863863858074457902, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0180_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0180 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0180_first hr
  · exact w150D5Samples0180_second hr
  · exact w150D5Samples0180_third hr
  · exact w150D5Samples0180_fourth hr
  · exact w150D5Samples0180_fifth hr

theorem w150D5Charge0180_checked :
    blockCheck w150D5Packet0180 w150D5Samples0180 MeshSide.shared 20000000 w150D5Charge0180 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0180_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0180 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0180 b :=
  blockPrices_sound w150D5Charge0180_checked w150D5Charge0180_columns hb

theorem w150D5Charge0180_peak :
    packetPeaks w150D5Packet0180 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0180_checked w150D5Charge0180_columns (by decide)

def w150D5Charge0181 : Component → Lanes × Lanes
  | .rough => (⟨23906643015546488820000000, 0⟩, ⟨23906648868863246840000000, 0⟩)
  | .score .first => (⟨5524082939321845757364878, 0⟩, ⟨5524084290577308800448436, 0⟩)
  | .residual .first => (⟨5524082939321845757364878, 0⟩, ⟨5524084290577308800448436, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 11399311255205453362527306⟩, ⟨0, 11399308463778628339136478⟩)
  | .residual .third => (⟨16923391403100474096501356, 0⟩, ⟨16923395545782762162975742, 0⟩)
  | .score .fourth => (⟨25512056037445630081412268, 0⟩, ⟨25512062281795737443143196, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨19908961518089502871168828, 0⟩, ⟨19908966389551811091890026, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0181_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0181 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0181_first hr
  · exact w150D5Samples0181_second hr
  · exact w150D5Samples0181_third hr
  · exact w150D5Samples0181_fourth hr
  · exact w150D5Samples0181_fifth hr

theorem w150D5Charge0181_checked :
    blockCheck w150D5Packet0181 w150D5Samples0181 MeshSide.shared 20000000 w150D5Charge0181 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0181_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0181 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0181 b :=
  blockPrices_sound w150D5Charge0181_checked w150D5Charge0181_columns hb

theorem w150D5Charge0181_peak :
    packetPeaks w150D5Packet0181 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0181_checked w150D5Charge0181_columns (by decide)

def w150D5Charge0182 : Component → Lanes × Lanes
  | .rough => (⟨3170226094377703140000000, 0⟩, ⟨3170227538099957340000000, 0⟩)
  | .score .first => (⟨0, 4121295799529944542⟩, ⟨0, 4121293922691014082⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 4438318553339940276⟩, ⟨0, 4438316532128784396⟩)
  | .residual .third => (⟨4438316532128784396, 0⟩, ⟨4438318553339940276, 0⟩)
  | .score .fourth => (⟨3381579995728113604018776, 0⟩, ⟨3381581535701020535926056, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨788491025650995818493264, 0⟩, ⟨788491384730129949707184, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0182_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0182 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0182_first hr
  · exact w150D5Samples0182_second hr
  · exact w150D5Samples0182_third hr
  · exact w150D5Samples0182_fourth hr
  · exact w150D5Samples0182_fifth hr

theorem w150D5Charge0182_checked :
    blockCheck w150D5Packet0182 w150D5Samples0182 MeshSide.shared 20000000 w150D5Charge0182 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0182_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0182 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0182 b :=
  blockPrices_sound w150D5Charge0182_checked w150D5Charge0182_columns hb

theorem w150D5Charge0182_peak :
    packetPeaks w150D5Packet0182 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0182_checked w150D5Charge0182_columns (by decide)

def w150D5Charge0183 : Component → Lanes × Lanes
  | .rough => (⟨96249273992092809820000000, 0⟩, ⟨96249313404717206640000000, 0⟩)
  | .score .first => (⟨31882788671973029508074194, 0⟩, ⟨31882802655755440452245688, 0⟩)
  | .residual .first => (⟨31882788671973029508074194, 0⟩, ⟨31882802655755440452245688, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨5933887683853404226466, 53792809190218753243125594⟩, ⟨5933888106277645642932, 53792787447861099636761774⟩)
  | .residual .third => (⟨85669642232150275740609502, 0⟩, ⟨85669677957867916049728350, 0⟩)
  | .score .fourth => (⟨118281735360435594924698008, 0⟩, ⟨118281785279138209194232020, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨107751445361496201269490012, 0⟩, ⟨107751491732683443395975046, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0183_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0183 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0183_first hr
  · exact w150D5Samples0183_second hr
  · exact w150D5Samples0183_third hr
  · exact w150D5Samples0183_fourth hr
  · exact w150D5Samples0183_fifth hr

theorem w150D5Charge0183_checked :
    blockCheck w150D5Packet0183 w150D5Samples0183 MeshSide.shared 20000000 w150D5Charge0183 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0183_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0183 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0183 b :=
  blockPrices_sound w150D5Charge0183_checked w150D5Charge0183_columns hb

theorem w150D5Charge0183_peak :
    packetPeaks w150D5Packet0183 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0183_checked w150D5Charge0183_columns (by decide)

def w150D5Charge0184 : Component → Lanes × Lanes
  | .rough => (⟨166925602798824075140000000, 0⟩, ⟨166925817698856631720000000, 0⟩)
  | .score .first => (⟨21796161049573013893255598, 75327339203062673688⟩, ⟨21796200447691724941052452, 75327315922456553280⟩)
  | .residual .first => (⟨21796161049573013893255598, 0⟩, ⟨21796200447691724941052452, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 12135165946652372407534908⟩, ⟨0, 12135154030451799920026002⟩)
  | .residual .third => (⟨33931315080024813813281600, 0⟩, ⟨33931366394344097348587360, 0⟩)
  | .score .fourth => (⟨213170528736905849013871364, 0⟩, ⟨213170821439134759271547160, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨101667332093021549214734862, 0⟩, ⟨101667490418029148306519460, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0184_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0184 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0184_first hr
  · exact w150D5Samples0184_second hr
  · exact w150D5Samples0184_third hr
  · exact w150D5Samples0184_fourth hr
  · exact w150D5Samples0184_fifth hr

theorem w150D5Charge0184_checked :
    blockCheck w150D5Packet0184 w150D5Samples0184 MeshSide.shared 20000000 w150D5Charge0184 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0184_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0184 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0184 b :=
  blockPrices_sound w150D5Charge0184_checked w150D5Charge0184_columns hb

theorem w150D5Charge0184_peak :
    packetPeaks w150D5Packet0184 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0184_checked w150D5Charge0184_columns (by decide)

def w150D5Charge0185 : Component → Lanes × Lanes
  | .rough => (⟨100770598798254383880000000, 0⟩, ⟨100770643555310834720000000, 0⟩)
  | .score .first => (⟨18120065049628508542655520, 25209889031614502358⟩, ⟨18120072306601281012510406, 25209874594065532228⟩)
  | .residual .first => (⟨18120065049628508542655520, 0⟩, ⟨18120072306601281012510406, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 29959885886967081464257740⟩, ⟨0, 29959876174525631724914182⟩)
  | .residual .third => (⟨48079941224154140267569702, 0⟩, ⟨48079958193568362476768146, 0⟩)
  | .score .fourth => (⟨91904880039301008566739992, 0⟩, ⟨91904918159994376585165016, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨79874779173999610891893762, 0⟩, ⟨79874814382798551659816452, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0185_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0185 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0185_first hr
  · exact w150D5Samples0185_second hr
  · exact w150D5Samples0185_third hr
  · exact w150D5Samples0185_fourth hr
  · exact w150D5Samples0185_fifth hr

theorem w150D5Charge0185_checked :
    blockCheck w150D5Packet0185 w150D5Samples0185 MeshSide.shared 20000000 w150D5Charge0185 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0185_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0185 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0185 b :=
  blockPrices_sound w150D5Charge0185_checked w150D5Charge0185_columns hb

theorem w150D5Charge0185_peak :
    packetPeaks w150D5Packet0185 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0185_checked w150D5Charge0185_columns (by decide)

def w150D5Charge0186 : Component → Lanes × Lanes
  | .rough => (⟨25557832728366558840000000, 0⟩, ⟨25557852446105159220000000, 0⟩)
  | .score .first => (⟨142363105374975106362994, 79478874503471990602⟩, ⟨142363144560122517249240, 79478810559818051582⟩)
  | .residual .first => (⟨142363105374975106362994, 0⟩, ⟨142363144560122517249240, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨46725240052686456002812, 32299372335344908612⟩, ⟨46725252992217804577268, 32299346957323488042⟩)
  | .residual .third => (⟨95854182884119747221728, 0⟩, ⟨95854209284271075972172, 0⟩)
  | .score .fourth => (⟨13860119192751261536103764, 0⟩, ⟨13860129771941790152623472, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨10977175413844118854358970, 54103829652618⟩, ⟨10977183711697488953634948, 54103783650084⟩)
  | .residual .fifth => (⟨54103783650084, 0⟩, ⟨54103829652618, 0⟩)

private theorem w150D5Charge0186_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0186 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0186_first hr
  · exact w150D5Samples0186_second hr
  · exact w150D5Samples0186_third hr
  · exact w150D5Samples0186_fourth hr
  · exact w150D5Samples0186_fifth hr

theorem w150D5Charge0186_checked :
    blockCheck w150D5Packet0186 w150D5Samples0186 MeshSide.shared 20000000 w150D5Charge0186 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0186_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0186 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0186 b :=
  blockPrices_sound w150D5Charge0186_checked w150D5Charge0186_columns hb

theorem w150D5Charge0186_peak :
    packetPeaks w150D5Packet0186 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0186_checked w150D5Charge0186_columns (by decide)

def w150D5Charge0187 : Component → Lanes × Lanes
  | .rough => (⟨70935892661285527680000000, 0⟩, ⟨70935937481923794340000000, 0⟩)
  | .score .first => (⟨33456873689910738017791552, 0⟩, ⟨33456896233886697552394138, 0⟩)
  | .residual .first => (⟨33456873689910738017791552, 0⟩, ⟨33456896233886697552394138, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1703839527372155267696846, 15074052352654773254876260⟩, ⟨1703840133377642148236458, 15074038650682434097653710⟩)
  | .residual .third => (⟨46827072813221016847748416, 0⟩, ⟨46827108453163828659033940, 0⟩)
  | .score .fourth => (⟨98522194519868453310791808, 0⟩, ⟨98522256770831627875159204, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨85572131997749889812450816, 0⟩, ⟨85572188750591033591502046, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0187_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0187 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0187_first hr
  · exact w150D5Samples0187_second hr
  · exact w150D5Samples0187_third hr
  · exact w150D5Samples0187_fourth hr
  · exact w150D5Samples0187_fifth hr

theorem w150D5Charge0187_checked :
    blockCheck w150D5Packet0187 w150D5Samples0187 MeshSide.shared 20000000 w150D5Charge0187 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0187_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0187 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0187 b :=
  blockPrices_sound w150D5Charge0187_checked w150D5Charge0187_columns hb

theorem w150D5Charge0187_peak :
    packetPeaks w150D5Packet0187 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0187_checked w150D5Charge0187_columns (by decide)

def w150D5Charge0188 : Component → Lanes × Lanes
  | .rough => (⟨84233311988230228360000000, 0⟩, ⟨84233434221658020840000000, 0⟩)
  | .score .first => (⟨26653590529115641473087772, 0⟩, ⟨26653628188049804508255196, 0⟩)
  | .residual .first => (⟨26653590529115641473087772, 0⟩, ⟨26653628188049804508255196, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨9047606108544669896611902, 452528703482784679802784⟩, ⟨9047616967988214036676862, 452528578838602636315520⟩)
  | .residual .third => (⟨22127043794182419879263542, 0⟩, ⟨22127073654959110413182790, 0⟩)
  | .score .fourth => (⟨67325505189000663090652194, 0⟩, ⟨67325606344733758282836958, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨82878288812778862391790912, 0⟩, ⟨82878403514120748743731752, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0188_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0188 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0188_first hr
  · exact w150D5Samples0188_second hr
  · exact w150D5Samples0188_third hr
  · exact w150D5Samples0188_fourth hr
  · exact w150D5Samples0188_fifth hr

theorem w150D5Charge0188_checked :
    blockCheck w150D5Packet0188 w150D5Samples0188 MeshSide.shared 20000000 w150D5Charge0188 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0188_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0188 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0188 b :=
  blockPrices_sound w150D5Charge0188_checked w150D5Charge0188_columns hb

theorem w150D5Charge0188_peak :
    packetPeaks w150D5Packet0188 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0188_checked w150D5Charge0188_columns (by decide)

def w150D5Charge0189 : Component → Lanes × Lanes
  | .rough => (⟨5848959434480311280000000, 0⟩, ⟨5848960494549076260000000, 0⟩)
  | .score .first => (⟨1594232643048284915863666, 0⟩, ⟨1594232937935061591233228, 0⟩)
  | .residual .first => (⟨1594232643048284915863666, 0⟩, ⟨1594232937935061591233228, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2591547681837215667377834, 0⟩, ⟨2591548144761331860386550, 0⟩)
  | .residual .third => (⟨4833294979822459026126, 0⟩, ⟨4833297043633851387820, 0⟩)
  | .score .fourth => (⟨1903824170051972193836406, 0⟩, ⟨1903824519808198732379260, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨6645586185884243537136952, 0⟩, ⟨6645587409997468127690416, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0189_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0189 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0189_first hr
  · exact w150D5Samples0189_second hr
  · exact w150D5Samples0189_third hr
  · exact w150D5Samples0189_fourth hr
  · exact w150D5Samples0189_fifth hr

theorem w150D5Charge0189_checked :
    blockCheck w150D5Packet0189 w150D5Samples0189 MeshSide.shared 20000000 w150D5Charge0189 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0189_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0189 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0189 b :=
  blockPrices_sound w150D5Charge0189_checked w150D5Charge0189_columns hb

theorem w150D5Charge0189_peak :
    packetPeaks w150D5Packet0189 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0189_checked w150D5Charge0189_columns (by decide)

def w150D5Charge0190 : Component → Lanes × Lanes
  | .rough => (⟨14588787907265338460000000, 0⟩, ⟨14588789814226503220000000, 0⟩)
  | .score .first => (⟨583829372476332740873472, 586403948855238307315908⟩, ⟨583829462949883912980656, 586403879755543941491150⟩)
  | .residual .first => (⟨583829372476332740873472, 0⟩, ⟨583829462949883912980656, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2185745196785578500045010, 0⟩, ⟨2185745504203845254446022, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨4684869218378011615310400, 3859154318393037408960⟩, ⟨4684869830408080826970240, 3859153729785739375360⟩)
  | .residual .fourth => (⟨3859153729785739375360, 0⟩, ⟨3859154318393037408960, 0⟩)
  | .score .fifth => (⟨17294255282607043852865464, 0⟩, ⟨17294257543211105479743848, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0190_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0190 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0190_first hr
  · exact w150D5Samples0190_second hr
  · exact w150D5Samples0190_third hr
  · exact w150D5Samples0190_fourth hr
  · exact w150D5Samples0190_fifth hr

theorem w150D5Charge0190_checked :
    blockCheck w150D5Packet0190 w150D5Samples0190 MeshSide.shared 20000000 w150D5Charge0190 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0190_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0190 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0190 b :=
  blockPrices_sound w150D5Charge0190_checked w150D5Charge0190_columns hb

theorem w150D5Charge0190_peak :
    packetPeaks w150D5Packet0190 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0190_checked w150D5Charge0190_columns (by decide)

def w150D5Charge0191 : Component → Lanes × Lanes
  | .rough => (⟨2479377125128344480000000, 0⟩, ⟨2479378138159572680000000, 0⟩)
  | .score .first => (⟨781955131418340256976976, 0⟩, ⟨781955450911877222237316, 0⟩)
  | .residual .first => (⟨781955131418340256976976, 0⟩, ⟨781955450911877222237316, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨164210633554907974421324, 0⟩, ⟨164210699931942495397028, 0⟩)
  | .residual .third => (⟨617744497863432282555652, 0⟩, ⟨617744750979934726840288, 0⟩)
  | .score .fourth => (⟨1460081882843105857833888, 0⟩, ⟨1460082479407673651268808, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1925848328714303994725328, 0⟩, ⟨1925849115858473935273884, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0191_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0191 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0191_first hr
  · exact w150D5Samples0191_second hr
  · exact w150D5Samples0191_third hr
  · exact w150D5Samples0191_fourth hr
  · exact w150D5Samples0191_fifth hr

theorem w150D5Charge0191_checked :
    blockCheck w150D5Packet0191 w150D5Samples0191 MeshSide.shared 20000000 w150D5Charge0191 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0191_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0191 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0191 b :=
  blockPrices_sound w150D5Charge0191_checked w150D5Charge0191_columns hb

theorem w150D5Charge0191_peak :
    packetPeaks w150D5Packet0191 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0191_checked w150D5Charge0191_columns (by decide)

def w150D5Charge0192 : Component → Lanes × Lanes
  | .rough => (⟨30285406504067106500000000, 0⟩, ⟨30285428406992905720000000, 0⟩)
  | .score .first => (⟨9551523559256749096264050, 0⟩, ⟨9551530467082528479724764, 0⟩)
  | .residual .first => (⟨9551523559256749096264050, 0⟩, ⟨9551530467082528479724764, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1980168904699322064553400, 0⟩, ⟨1980170336791461350434192, 0⟩)
  | .residual .third => (⟨7571354654557427031710650, 0⟩, ⟨7571360130291067129290572, 0⟩)
  | .score .fourth => (⟨17834791207423980787048900, 0⟩, ⟨17834804105851096445194232, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨23533950488550385802299950, 0⟩, ⟨23533967508707313331523556, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0192_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0192 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0192_first hr
  · exact w150D5Samples0192_second hr
  · exact w150D5Samples0192_third hr
  · exact w150D5Samples0192_fourth hr
  · exact w150D5Samples0192_fifth hr

theorem w150D5Charge0192_checked :
    blockCheck w150D5Packet0192 w150D5Samples0192 MeshSide.shared 20000000 w150D5Charge0192 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0192_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0192 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0192 b :=
  blockPrices_sound w150D5Charge0192_checked w150D5Charge0192_columns hb

theorem w150D5Charge0192_peak :
    packetPeaks w150D5Packet0192 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0192_checked w150D5Charge0192_columns (by decide)

def w150D5ChargePage012 : Component → Lanes × Lanes
  | .rough => (⟨923903569996561487260000000, 0⟩, ⟨923904272841544475080000000, 0⟩)
  | .score .first => (⟨181586599113095230313194764, 5838210553384879022132894⟩, ⟨181586743442217963173194802, 5838204066141875562235724⟩)
  | .residual .first => (⟨181586599113095230313194764, 0⟩, ⟨181586743442217963173194802, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨30198162716468140318625370, 193432937123386051055706364⟩, ⟨30198191706390508670806592, 193432845834327023745857958⟩)
  | .residual .third => (⟨363966446737957583237674616, 0⟩, ⟨363966671932333713375303622, 0⟩)
  | .score .fourth => (⟨1138932412985367568091142180, 3859154318393037408960⟩, ⟨1138933216524549844272883994, 3859153729785739375360⟩)
  | .residual .fourth => (⟨3859153729785739375360, 0⟩, ⟨3859154318393037408960, 0⟩)
  | .score .fifth => (⟨764267809377512869265251458, 54103829652618⟩, ⟨764268422995690074684068402, 54103783650084⟩)
  | .residual .fifth => (⟨6792653327138669588, 0⟩, ⟨6792658161405091014, 0⟩)

theorem w150D5ChargePage012_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page012.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage012 b := by
  have h1 := w150D5Charge0177_price hb
  have h2 := w150D5Charge0178_price hb
  have h3 := w150D5Charge0179_price hb
  have h4 := w150D5Charge0180_price hb
  have h5 := w150D5Charge0181_price hb
  have h6 := w150D5Charge0182_price hb
  have h7 := w150D5Charge0183_price hb
  have h8 := w150D5Charge0184_price hb
  have h9 := w150D5Charge0185_price hb
  have h10 := w150D5Charge0186_price hb
  have h11 := w150D5Charge0187_price hb
  have h12 := w150D5Charge0188_price hb
  have h13 := w150D5Charge0189_price hb
  have h14 := w150D5Charge0190_price hb
  have h15 := w150D5Charge0191_price hb
  have h16 := w150D5Charge0192_price hb
  simp only [w150D5Page012, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage012_peak :
    packetPeaks (w150D5Page012.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page012, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0177_peak, w150D5Charge0178_peak, w150D5Charge0179_peak, w150D5Charge0180_peak, w150D5Charge0181_peak, w150D5Charge0182_peak, w150D5Charge0183_peak, w150D5Charge0184_peak, w150D5Charge0185_peak, w150D5Charge0186_peak, w150D5Charge0187_peak, w150D5Charge0188_peak, w150D5Charge0189_peak, w150D5Charge0190_peak, w150D5Charge0191_peak, w150D5Charge0192_peak]


end Goldbach.DS7.Finite
