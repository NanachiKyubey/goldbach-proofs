import Goldbach.DoubleSieve7Data150DegreeD6Page011
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0034
import Goldbach.DoubleSieve7Data150SamplesD6Part0035
import Goldbach.DoubleSieve7Data150SamplesD6Part0036
import Goldbach.DoubleSieve7Data150SamplesD6Part0037
import Goldbach.DoubleSieve7Data150SamplesD6Part0038
import Goldbach.DoubleSieve7Data150SamplesD6Part0039
import Goldbach.DoubleSieve7Data150SamplesD6Part0040

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0161 : Component → Lanes × Lanes
  | .rough => (⟨13434908530460360000000, 0⟩, ⟨13434910296474920000000, 0⟩)
  | .score .first => (⟨0, 66141159678226223513472⟩, ⟨0, 66141150983992437845376⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 128975138846159232000000⟩, ⟨0, 128975121892419456000000⟩)
  | .residual .second => (⟨128975121892419456000000, 0⟩, ⟨128975138846159232000000, 0⟩)
  | .score .third => (⟨0, 5684063344089083513472⟩, ⟨0, 5684062596920817845376⟩)
  | .residual .third => (⟨5684062596920817845376, 0⟩, ⟨5684063344089083513472, 0⟩)
  | .score .fourth => (⟨90013961046081329531980, 0⟩, ⟨90013972878388594612060, 0⟩)
  | .residual .fourth => (⟨38961160846338126468020, 0⟩, ⟨38961165967770637387940, 0⟩)
  | .score .fifth => (⟨43731442765596270743852, 0⟩, ⟨43731448514080860627644, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0161_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0161 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0161_first hr
  · exact w150D6Samples0161_second hr
  · exact w150D6Samples0161_third hr
  · exact w150D6Samples0161_fourth hr
  · exact w150D6Samples0161_fifth hr

theorem w150D6Charge0161_checked :
    blockCheck w150D6Packet0161 w150D6Samples0161 MeshSide.shared 20000000 w150D6Charge0161 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0161_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0161 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0161 b :=
  blockPrices_sound w150D6Charge0161_checked w150D6Charge0161_columns hb

theorem w150D6Charge0161_peak :
    packetPeaks w150D6Packet0161 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0161_checked w150D6Charge0161_columns (by decide)

def w150D6Charge0162 : Component → Lanes × Lanes
  | .rough => (⟨449835232708100000000, 0⟩, ⟨449835421801880000000, 0⟩)
  | .score .first => (⟨0, 2204195636072152288648⟩, ⟨0, 2204194709511760457260⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4318420049298048000000⟩, ⟨0, 4318418233997760000000⟩)
  | .residual .second => (⟨4318418233997760000000, 0⟩, ⟨4318420049298048000000, 0⟩)
  | .score .third => (⟨38060873924095236670, 0⟩, ⟨38060889923452328116, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨2803975409646428804280, 0⟩, ⟨2803976588332024516944, 0⟩)
  | .residual .fourth => (⟨1514442824351331195720, 0⟩, ⟨1514443460966023483056, 0⟩)
  | .score .fifth => (⟨1250021397597228186680, 0⟩, ⟨1250021923059117264464, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0162_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0162 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0162_first hr
  · exact w150D6Samples0162_second hr
  · exact w150D6Samples0162_third hr
  · exact w150D6Samples0162_fourth hr
  · exact w150D6Samples0162_fifth hr

theorem w150D6Charge0162_checked :
    blockCheck w150D6Packet0162 w150D6Samples0162 MeshSide.shared 20000000 w150D6Charge0162 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0162_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0162 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0162 b :=
  blockPrices_sound w150D6Charge0162_checked w150D6Charge0162_columns hb

theorem w150D6Charge0162_peak :
    packetPeaks w150D6Packet0162 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0162_checked w150D6Charge0162_columns (by decide)

def w150D6Charge0163 : Component → Lanes × Lanes
  | .rough => (⟨21862424767404740000000, 0⟩, ⟨21862444780917200000000, 0⟩)
  | .score .first => (⟨0, 116711922512292877198640⟩, ⟨0, 116711815670833066209788⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 209879469896805120000000⟩, ⟨0, 209879277767085504000000⟩)
  | .residual .second => (⟨209879277767085504000000, 0⟩, ⟨209879469896805120000000, 0⟩)
  | .score .third => (⟨0, 27916761330473604086440⟩, ⟨0, 27916735774665169617298⟩)
  | .residual .third => (⟨27916735774665169617298, 0⟩, ⟨27916761330473604086440, 0⟩)
  | .score .fourth => (⟨141377136654210175046702, 0⟩, ⟨141377266075036825833560, 0⟩)
  | .residual .fourth => (⟨68502141112875328953298, 0⟩, ⟨68502203821768294166440, 0⟩)
  | .score .fifth => (⟨86830187911469965363568, 0⟩, ⟨86830267398400905487040, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0163_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0163 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0163_first hr
  · exact w150D6Samples0163_second hr
  · exact w150D6Samples0163_third hr
  · exact w150D6Samples0163_fourth hr
  · exact w150D6Samples0163_fifth hr

theorem w150D6Charge0163_checked :
    blockCheck w150D6Packet0163 w150D6Samples0163 MeshSide.shared 20000000 w150D6Charge0163 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0163_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0163 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0163 b :=
  blockPrices_sound w150D6Charge0163_checked w150D6Charge0163_columns hb

theorem w150D6Charge0163_peak :
    packetPeaks w150D6Packet0163 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0163_checked w150D6Charge0163_columns (by decide)

def w150D6Charge0164 : Component → Lanes × Lanes
  | .rough => (⟨1422960194402460000000, 0⟩, ⟨1422962114128860000000, 0⟩)
  | .score .first => (⟨0, 7563174044346791034292⟩, ⟨0, 7563163840258788766752⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 13660436295637056000000⟩, ⟨0, 13660417866263616000000⟩)
  | .residual .second => (⟨13660417866263616000000, 0⟩, ⟨13660436295637056000000, 0⟩)
  | .score .third => (⟨0, 1085277861973578555446⟩, ⟨0, 1085276385361440436152⟩)
  | .residual .third => (⟨1085276385361440436152, 0⟩, ⟨1085277861973578555446, 0⟩)
  | .score .fourth => (⟨8529206890051467773148, 0⟩, ⟨8529218408320088900474, 0⟩)
  | .residual .fourth => (⟨5131210976212148226852, 0⟩, ⟨5131217887316967099526, 0⟩)
  | .score .fifth => (⟨4965142036439284610202, 0⟩, ⟨4965148746635319916104, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0164_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0164 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0164_first hr
  · exact w150D6Samples0164_second hr
  · exact w150D6Samples0164_third hr
  · exact w150D6Samples0164_fourth hr
  · exact w150D6Samples0164_fifth hr

theorem w150D6Charge0164_checked :
    blockCheck w150D6Packet0164 w150D6Samples0164 MeshSide.shared 20000000 w150D6Charge0164 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0164_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0164 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0164 b :=
  blockPrices_sound w150D6Charge0164_checked w150D6Charge0164_columns hb

theorem w150D6Charge0164_peak :
    packetPeaks w150D6Packet0164 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0164_checked w150D6Charge0164_columns (by decide)

def w150D6Charge0165 : Component → Lanes × Lanes
  | .rough => (⟨745596424182180000000, 0⟩, ⟨745597697740520000000, 0⟩)
  | .score .first => (⟨0, 4257129861540622505268⟩, ⟨0, 4257122592448913759528⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7157737898308992000000⟩, ⟨0, 7157725672148928000000⟩)
  | .residual .second => (⟨7157725672148928000000, 0⟩, ⟨7157737898308992000000, 0⟩)
  | .score .third => (⟨0, 826228726451320933950⟩, ⟨0, 826227305973708774556⟩)
  | .residual .third => (⟨826227305973708774556, 0⟩, ⟨826228726451320933950, 0⟩)
  | .score .fourth => (⟨3942021807059395495042, 0⟩, ⟨3942028556870239443646, 0⟩)
  | .residual .fourth => (⟨3215703865089532504958, 0⟩, ⟨3215709341438752556354, 0⟩)
  | .score .fifth => (⟨2779966184370626639730, 0⟩, ⟨2779970942132658870170, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0165_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0165 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0165_first hr
  · exact w150D6Samples0165_second hr
  · exact w150D6Samples0165_third hr
  · exact w150D6Samples0165_fourth hr
  · exact w150D6Samples0165_fifth hr

theorem w150D6Charge0165_checked :
    blockCheck w150D6Packet0165 w150D6Samples0165 MeshSide.shared 20000000 w150D6Charge0165 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0165_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0165 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0165 b :=
  blockPrices_sound w150D6Charge0165_checked w150D6Charge0165_columns hb

theorem w150D6Charge0165_peak :
    packetPeaks w150D6Packet0165 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0165_checked w150D6Charge0165_columns (by decide)

def w150D6Charge0166 : Component → Lanes × Lanes
  | .rough => (⟨75344268783310580000000, 0⟩, ⟨75344297104461540000000, 0⟩)
  | .score .first => (⟨0, 403961703799205459448528⟩, ⟨0, 403961551954131113687056⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 723305252202830784000000⟩, ⟨0, 723304980319781568000000⟩)
  | .residual .second => (⟨723304980319781568000000, 0⟩, ⟨723305252202830784000000, 0⟩)
  | .score .third => (⟨0, 134460939498564153514800⟩, ⟨0, 134460888956071727279600⟩)
  | .residual .third => (⟨134460888956071727279600, 0⟩, ⟨134460939498564153514800, 0⟩)
  | .score .fourth => (⟨522387357181809793426620, 0⟩, ⟨522387553541950269282060, 0⟩)
  | .residual .fourth => (⟨200917623137971774573380, 0⟩, ⟨200917698660880514717940, 0⟩)
  | .score .fifth => (⟨335122349114607124212038, 0⟩, ⟨335122475083719209442894, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0166_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0166 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0166_first hr
  · exact w150D6Samples0166_second hr
  · exact w150D6Samples0166_third hr
  · exact w150D6Samples0166_fourth hr
  · exact w150D6Samples0166_fifth hr

theorem w150D6Charge0166_checked :
    blockCheck w150D6Packet0166 w150D6Samples0166 MeshSide.shared 20000000 w150D6Charge0166 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0166_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0166 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0166 b :=
  blockPrices_sound w150D6Charge0166_checked w150D6Charge0166_columns hb

theorem w150D6Charge0166_peak :
    packetPeaks w150D6Packet0166 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0166_checked w150D6Charge0166_columns (by decide)

def w150D6Charge0167 : Component → Lanes × Lanes
  | .rough => (⟨152812777014220360000000, 0⟩, ⟨152812856345660640000000, 0⟩)
  | .score .first => (⟨0, 822839193098542464488928⟩, ⟨0, 822838765928866637707272⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1467003420918342144000000⟩, ⟨0, 1467002659336515456000000⟩)
  | .residual .second => (⟨1467002659336515456000000, 0⟩, ⟨1467003420918342144000000, 0⟩)
  | .score .third => (⟨0, 350294790199290936697872⟩, ⟨0, 350294608346854606138428⟩)
  | .residual .third => (⟨350294608346854606138428, 0⟩, ⟨350294790199290936697872, 0⟩)
  | .score .fourth => (⟨1130815420938059645056052, 0⟩, ⟨1130816007991169906265648, 0⟩)
  | .residual .fourth => (⟨336187238398455810943948, 0⟩, ⟨336187412927172237734352, 0⟩)
  | .score .fifth => (⟨752465242482945460455640, 0⟩, ⟨752465633118811211763360, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0167_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0167 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0167_first hr
  · exact w150D6Samples0167_second hr
  · exact w150D6Samples0167_third hr
  · exact w150D6Samples0167_fourth hr
  · exact w150D6Samples0167_fifth hr

theorem w150D6Charge0167_checked :
    blockCheck w150D6Packet0167 w150D6Samples0167 MeshSide.shared 20000000 w150D6Charge0167 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0167_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0167 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0167 b :=
  blockPrices_sound w150D6Charge0167_checked w150D6Charge0167_columns hb

theorem w150D6Charge0167_peak :
    packetPeaks w150D6Packet0167 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0167_checked w150D6Charge0167_columns (by decide)

def w150D6Charge0168 : Component → Lanes × Lanes
  | .rough => (⟨14296802512606840000000, 0⟩, ⟨14296809921961580000000, 0⟩)
  | .score .first => (⟨0, 76323036536216532528596⟩, ⟨0, 76322996981626689228808⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 137249375250831168000000⟩, ⟨0, 137249304121025664000000⟩)
  | .residual .second => (⟨137249304121025664000000, 0⟩, ⟨137249375250831168000000, 0⟩)
  | .score .third => (⟨0, 18255992610987579837766⟩, ⟨0, 18255983149777273205468⟩)
  | .residual .third => (⟨18255983149777273205468, 0⟩, ⟨18255992610987579837766, 0⟩)
  | .score .fourth => (⟨92452736786845053018532, 0⟩, ⟨92452784700714111050234, 0⟩)
  | .residual .fourth => (⟨44796567334180610981468, 0⟩, ⟨44796590550117056949766, 0⟩)
  | .score .fifth => (⟨56782084416988122496288, 0⟩, ⟨56782113844449679099856, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0168_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0168 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0168_first hr
  · exact w150D6Samples0168_second hr
  · exact w150D6Samples0168_third hr
  · exact w150D6Samples0168_fourth hr
  · exact w150D6Samples0168_fifth hr

theorem w150D6Charge0168_checked :
    blockCheck w150D6Packet0168 w150D6Samples0168 MeshSide.shared 20000000 w150D6Charge0168 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0168_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0168 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0168 b :=
  blockPrices_sound w150D6Charge0168_checked w150D6Charge0168_columns hb

theorem w150D6Charge0168_peak :
    packetPeaks w150D6Packet0168 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0168_checked w150D6Charge0168_columns (by decide)

def w150D6Charge0169 : Component → Lanes × Lanes
  | .rough => (⟨949025091243820000000, 0⟩, ⟨949026373123040000000, 0⟩)
  | .score .first => (⟨0, 5044164422073956914268⟩, ⟨0, 5044157608389919077744⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9110653181981184000000⟩, ⟨0, 9110640875940672000000⟩)
  | .residual .second => (⟨9110640875940672000000, 0⟩, ⟨9110653181981184000000, 0⟩)
  | .score .third => (⟨0, 723862235307465940906⟩, ⟨0, 723861249304916006928⟩)
  | .residual .third => (⟨723861249304916006928, 0⟩, ⟨723862235307465940906, 0⟩)
  | .score .fourth => (⟨5688491390609025894692, 0⟩, ⟨5688499081832397747434, 0⟩)
  | .residual .fourth => (⟨3422149485331646105308, 0⟩, ⟨3422154100148786252566, 0⟩)
  | .score .fifth => (⟨3311484889457338607146, 0⟩, ⟨3311489370135696515882, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0169_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0169 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0169_first hr
  · exact w150D6Samples0169_second hr
  · exact w150D6Samples0169_third hr
  · exact w150D6Samples0169_fourth hr
  · exact w150D6Samples0169_fifth hr

theorem w150D6Charge0169_checked :
    blockCheck w150D6Packet0169 w150D6Samples0169 MeshSide.shared 20000000 w150D6Charge0169 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0169_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0169 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0169 b :=
  blockPrices_sound w150D6Charge0169_checked w150D6Charge0169_columns hb

theorem w150D6Charge0169_peak :
    packetPeaks w150D6Packet0169 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0169_checked w150D6Charge0169_columns (by decide)

def w150D6Charge0170 : Component → Lanes × Lanes
  | .rough => (⟨755720205567880000000, 0⟩, ⟨755720354873880000000, 0⟩)
  | .score .first => (⟨0, 4330189089839311755784⟩, ⟨0, 4330188234302099111984⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7254915406789248000000⟩, ⟨0, 7254913973451648000000⟩)
  | .residual .second => (⟨7254913973451648000000, 0⟩, ⟨7254915406789248000000, 0⟩)
  | .score .third => (⟨0, 1211782736800618866476⟩, ⟨0, 1211782496702212393576⟩)
  | .residual .third => (⟨1211782496702212393576, 0⟩, ⟨1211782736800618866476, 0⟩)
  | .score .fourth => (⟨4344374871402452646636, 0⟩, ⟨4344375730344641854136, 0⟩)
  | .residual .fourth => (⟨2910539102049195353364, 0⟩, ⟨2910539676444606145864, 0⟩)
  | .score .fifth => (⟨3169234972808513023252, 0⟩, ⟨3169235599593829564752, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0170_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0170 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0170_first hr
  · exact w150D6Samples0170_second hr
  · exact w150D6Samples0170_third hr
  · exact w150D6Samples0170_fourth hr
  · exact w150D6Samples0170_fifth hr

theorem w150D6Charge0170_checked :
    blockCheck w150D6Packet0170 w150D6Samples0170 MeshSide.shared 20000000 w150D6Charge0170 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0170_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0170 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0170 b :=
  blockPrices_sound w150D6Charge0170_checked w150D6Charge0170_columns hb

theorem w150D6Charge0170_peak :
    packetPeaks w150D6Packet0170 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0170_checked w150D6Charge0170_columns (by decide)

def w150D6Charge0171 : Component → Lanes × Lanes
  | .rough => (⟨120980659594175240000000, 0⟩, ⟨120980715701093200000000, 0⟩)
  | .score .first => (⟨0, 467202743798579981824212⟩, ⟨0, 467202527138605919007776⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1161414870730494720000000⟩, ⟨0, 1161414332104082304000000⟩)
  | .residual .second => (⟨1161414332104082304000000, 0⟩, ⟨1161414870730494720000000, 0⟩)
  | .score .third => (⟨0, 232650920869242469356246⟩, ⟨0, 232650812971160077918000⟩)
  | .residual .third => (⟨232650812971160077918000, 0⟩, ⟨232650920869242469356246, 0⟩)
  | .score .fourth => (⟨1346831348536517473215692, 0⟩, ⟨1346831973191964089136812, 0⟩)
  | .residual .fourth => (⟨67354525335636723844, 0⟩, ⟨67354526781637096222, 0⟩)
  | .score .fifth => (⟨594608071051552322340860, 0⟩, ⟨594608346816606589665862, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0171_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0171 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0171_first hr
  · exact w150D6Samples0171_second hr
  · exact w150D6Samples0171_third hr
  · exact w150D6Samples0171_fourth hr
  · exact w150D6Samples0171_fifth hr

theorem w150D6Charge0171_checked :
    blockCheck w150D6Packet0171 w150D6Samples0171 MeshSide.shared 20000000 w150D6Charge0171 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0171_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0171 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0171 b :=
  blockPrices_sound w150D6Charge0171_checked w150D6Charge0171_columns hb

theorem w150D6Charge0171_peak :
    packetPeaks w150D6Packet0171 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0171_checked w150D6Charge0171_columns (by decide)

def w150D6Charge0172 : Component → Lanes × Lanes
  | .rough => (⟨156832551498462920000000, 0⟩, ⟨156832610191378820000000, 0⟩)
  | .score .first => (⟨0, 605103282535220772721816⟩, ⟨0, 605103057020260053440816⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1505593057837236672000000⟩, ⟨0, 1505592494385244032000000⟩)
  | .residual .second => (⟨1505592494385244032000000, 0⟩, ⟨1505593057837236672000000, 0⟩)
  | .score .third => (⟨0, 290322318675329283819644⟩, ⟨0, 290322230670678653662072⟩)
  | .residual .third => (⟨290322230670678653662072, 0⟩, ⟨290322318675329283819644, 0⟩)
  | .score .fourth => (⟨1735701816177390296731136, 0⟩, ⟨1735702446768302454722784, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨760251124794922059416372, 0⟩, ⟨760251389945377555549898, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0172_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0172 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0172_first hr
  · exact w150D6Samples0172_second hr
  · exact w150D6Samples0172_third hr
  · exact w150D6Samples0172_fourth hr
  · exact w150D6Samples0172_fifth hr

theorem w150D6Charge0172_checked :
    blockCheck w150D6Packet0172 w150D6Samples0172 MeshSide.shared 20000000 w150D6Charge0172 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0172_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0172 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0172 b :=
  blockPrices_sound w150D6Charge0172_checked w150D6Charge0172_columns hb

theorem w150D6Charge0172_peak :
    packetPeaks w150D6Packet0172 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0172_checked w150D6Charge0172_columns (by decide)

def w150D6Charge0173 : Component → Lanes × Lanes
  | .rough => (⟨133032602893089600000000, 0⟩, ⟨133032617166007240000000, 0⟩)
  | .score .first => (⟨0, 515176701539434498833352⟩, ⟨0, 515176646292003061784080⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1277113124793669504000000⟩, ⟨0, 1277112987773660160000000⟩)
  | .residual .second => (⟨1277112987773660160000000, 0⟩, ⟨1277113124793669504000000, 0⟩)
  | .score .third => (⟨0, 288071801156392689465884⟩, ⟨0, 288071770805849728814360⟩)
  | .residual .third => (⟨288071770805849728814360, 0⟩, ⟨288071801156392689465884, 0⟩)
  | .score .fourth => (⟨1510731046977376935006680, 0⟩, ⟨1510731208550609731569892, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨684095300355667392306360, 0⟩, ⟨684095373229618387084984, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0173_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0173 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0173_first hr
  · exact w150D6Samples0173_second hr
  · exact w150D6Samples0173_third hr
  · exact w150D6Samples0173_fourth hr
  · exact w150D6Samples0173_fifth hr

theorem w150D6Charge0173_checked :
    blockCheck w150D6Packet0173 w150D6Samples0173 MeshSide.shared 20000000 w150D6Charge0173 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0173_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0173 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0173 b :=
  blockPrices_sound w150D6Charge0173_checked w150D6Charge0173_columns hb

theorem w150D6Charge0173_peak :
    packetPeaks w150D6Packet0173 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0173_checked w150D6Charge0173_columns (by decide)

def w150D6Charge0174 : Component → Lanes × Lanes
  | .rough => (⟨208998861067003580000000, 0⟩, ⟨208998939015289020000000, 0⟩)
  | .score .first => (⟨0, 797892786442638801286976⟩, ⟨0, 797892489460558272931804⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2006389814546774592000000⟩, ⟨0, 2006389066243234368000000⟩)
  | .residual .second => (⟨2006389066243234368000000, 0⟩, ⟨2006389814546774592000000, 0⟩)
  | .score .third => (⟨0, 200275754343814273483144⟩, ⟨0, 200275692852629287131986⟩)
  | .residual .third => (⟨200275692852629287131986, 0⟩, ⟨200275754343814273483144, 0⟩)
  | .score .fourth => (⟨2141503541732094592988046, 0⟩, ⟨2141504328291235269440164, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨838083519546737156450612, 0⟩, ⟨838083819733507553940858, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0174_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0174 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0174_first hr
  · exact w150D6Samples0174_second hr
  · exact w150D6Samples0174_third hr
  · exact w150D6Samples0174_fourth hr
  · exact w150D6Samples0174_fifth hr

theorem w150D6Charge0174_checked :
    blockCheck w150D6Packet0174 w150D6Samples0174 MeshSide.shared 20000000 w150D6Charge0174 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0174_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0174 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0174 b :=
  blockPrices_sound w150D6Charge0174_checked w150D6Charge0174_columns hb

theorem w150D6Charge0174_peak :
    packetPeaks w150D6Packet0174 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0174_checked w150D6Charge0174_columns (by decide)

def w150D6Charge0175 : Component → Lanes × Lanes
  | .rough => (⟨113724606841566220000000, 0⟩, ⟨113724621298093380000000, 0⟩)
  | .score .first => (⟨0, 432869829106979824616964⟩, ⟨0, 432869774018965261834916⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1091756364461696448000000⟩, ⟨0, 1091756225679035712000000⟩)
  | .residual .second => (⟨1091756225679035712000000, 0⟩, ⟨1091756364461696448000000, 0⟩)
  | .score .third => (⟨0, 80481103059049065443454⟩, ⟨0, 80481091460873735149726⟩)
  | .residual .third => (⟨80481091460873735149726, 0⟩, ⟨80481103059049065443454, 0⟩)
  | .score .fourth => (⟨1139083279628543207177322, 0⟩, ⟨1139083425684373577379138, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨429304406002461004082104, 0⟩, ⟨429304461857832211801116, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0175_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0175 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0175_first hr
  · exact w150D6Samples0175_second hr
  · exact w150D6Samples0175_third hr
  · exact w150D6Samples0175_fourth hr
  · exact w150D6Samples0175_fifth hr

theorem w150D6Charge0175_checked :
    blockCheck w150D6Packet0175 w150D6Samples0175 MeshSide.shared 20000000 w150D6Charge0175 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0175_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0175 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0175 b :=
  blockPrices_sound w150D6Charge0175_checked w150D6Charge0175_columns hb

theorem w150D6Charge0175_peak :
    packetPeaks w150D6Packet0175 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0175_checked w150D6Charge0175_columns (by decide)

def w150D6Charge0176 : Component → Lanes × Lanes
  | .rough => (⟨116302782897485900000000, 0⟩, ⟨116302788923475580000000, 0⟩)
  | .score .first => (⟨0, 414999268157985504484874⟩, ⟨0, 414999246206593605929670⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1057266468980149680000000⟩, ⟨0, 1057266412937671728000000⟩)
  | .residual .second => (⟨1057266412937671728000000, 0⟩, ⟨1057266468980149680000000, 0⟩)
  | .score .third => (⟨49968123624463119164352, 27468376628910961502824⟩, ⟨49968126493980833023954, 27468375791035667889576⟩)
  | .residual .third => (⟨27468375791035667889576, 0⟩, ⟨27468376628910961502824, 0⟩)
  | .score .fourth => (⟨1093536465322477638850132, 0⟩, ⟨1093536520653908683897106, 0⟩)
  | .residual .fourth => (⟨67400610942713161083920, 0⟩, ⟨67400614816054341838642, 0⟩)
  | .score .fifth => (⟨343079207005990461190706, 0⟩, ⟨343079223919665791030360, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0176_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0176 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0176_first hr
  · exact w150D6Samples0176_second hr
  · exact w150D6Samples0176_third hr
  · exact w150D6Samples0176_fourth hr
  · exact w150D6Samples0176_fifth hr

theorem w150D6Charge0176_checked :
    blockCheck w150D6Packet0176 w150D6Samples0176 MeshSide.shared 20000000 w150D6Charge0176 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0176_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0176 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0176 b :=
  blockPrices_sound w150D6Charge0176_checked w150D6Charge0176_columns hb

theorem w150D6Charge0176_peak :
    packetPeaks w150D6Packet0176 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0176_checked w150D6Charge0176_columns (by decide)

def w150D6ChargePage011 : Component → Lanes × Lanes
  | .rough => (⟨1131946383547890780000000, 0⟩, ⟨1131946752706481300000000, 0⟩)
  | .score .first => (⟨0, 4742620480259195775444618⟩, ⟨0, 4742618848641347600780630⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10807448521297004592000000⟩, ⟨0, 10807444979181558576000000⟩)
  | .residual .second => (⟨10807444979181558576000000, 0⟩, ⟨10807448521297004592000000, 0⟩)
  | .score .third => (⟨50006184498387214401022, 1659729973276677085018324⟩, ⟨50006187383904285352070, 1659729400813859022263102⟩)
  | .residual .third => (⟨1659729400813859022263102, 0⟩, ⟨1659729973276677085018324, 0⟩)
  | .score .fourth => (⟨10969742181350174910662692, 0⟩, ⟨10969745586693352905652092, 0⟩)
  | .residual .fourth => (⟨773026742550904303114080, 0⟩, ⟨773027105736859855428668, 0⟩)
  | .score .fifth => (⟨4939828784929610330125410, 0⟩, ⟨4939830420043626577625244, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage011_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page011.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage011 b := by
  have h1 := w150D6Charge0161_price hb
  have h2 := w150D6Charge0162_price hb
  have h3 := w150D6Charge0163_price hb
  have h4 := w150D6Charge0164_price hb
  have h5 := w150D6Charge0165_price hb
  have h6 := w150D6Charge0166_price hb
  have h7 := w150D6Charge0167_price hb
  have h8 := w150D6Charge0168_price hb
  have h9 := w150D6Charge0169_price hb
  have h10 := w150D6Charge0170_price hb
  have h11 := w150D6Charge0171_price hb
  have h12 := w150D6Charge0172_price hb
  have h13 := w150D6Charge0173_price hb
  have h14 := w150D6Charge0174_price hb
  have h15 := w150D6Charge0175_price hb
  have h16 := w150D6Charge0176_price hb
  simp only [w150D6Page011, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage011_peak :
    packetPeaks (w150D6Page011.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page011, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0161_peak, w150D6Charge0162_peak, w150D6Charge0163_peak, w150D6Charge0164_peak, w150D6Charge0165_peak, w150D6Charge0166_peak, w150D6Charge0167_peak, w150D6Charge0168_peak, w150D6Charge0169_peak, w150D6Charge0170_peak, w150D6Charge0171_peak, w150D6Charge0172_peak, w150D6Charge0173_peak, w150D6Charge0174_peak, w150D6Charge0175_peak, w150D6Charge0176_peak]


end Goldbach.DS7.Finite
