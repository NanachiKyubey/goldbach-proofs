import Goldbach.DoubleSieve7Data150DegreeD6Page015
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0058
import Goldbach.DoubleSieve7Data150SamplesD6Part0059
import Goldbach.DoubleSieve7Data150SamplesD6Part0060

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0225 : Component → Lanes × Lanes
  | .rough => (⟨3071818581243560000000, 0⟩, ⟨3071820093308840000000, 0⟩)
  | .score .first => (⟨0, 29205933764146150148828⟩, ⟨0, 29205919387888077308252⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 36861841119706080000000⟩, ⟨0, 36861822974922720000000⟩)
  | .residual .second => (⟨36861822974922720000000, 0⟩, ⟨36861841119706080000000, 0⟩)
  | .score .third => (⟨0, 15595409135500253112636⟩, ⟨0, 15595401458853846459324⟩)
  | .residual .third => (⟨15595401458853846459324, 0⟩, ⟨15595409135500253112636, 0⟩)
  | .score .fourth => (⟨5324497418520684808432, 0⟩, ⟨5324500039439683460848, 0⟩)
  | .residual .fourth => (⟨31537325556402035191568, 0⟩, ⟨31537341080266396539152, 0⟩)
  | .score .fifth => (⟨16525979101401344898792, 0⟩, ⟨16525987236113261094888, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0225_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0225 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0225_first hr
  · exact w150D6Samples0225_second hr
  · exact w150D6Samples0225_third hr
  · exact w150D6Samples0225_fourth hr
  · exact w150D6Samples0225_fifth hr

theorem w150D6Charge0225_checked :
    blockCheck w150D6Packet0225 w150D6Samples0225 MeshSide.shared 20000000 w150D6Charge0225 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0225_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0225 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0225 b :=
  blockPrices_sound w150D6Charge0225_checked w150D6Charge0225_columns hb

theorem w150D6Charge0225_peak :
    packetPeaks w150D6Packet0225 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0225_checked w150D6Charge0225_columns (by decide)

def w150D6Charge0226 : Component → Lanes × Lanes
  | .rough => (⟨1267264109408000000000, 0⟩, ⟨1267264831789460000000, 0⟩)
  | .score .first => (⟨0, 12048769659230703936782⟩, ⟨0, 12048762791046880553600⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 15207177981473520000000⟩, ⟨0, 15207169312896000000000⟩)
  | .residual .second => (⟨15207169312896000000000, 0⟩, ⟨15207177981473520000000, 0⟩)
  | .score .third => (⟨0, 6433812181200716399934⟩, ⟨0, 6433808513722127683200⟩)
  | .residual .third => (⟨6433808513722127683200, 0⟩, ⟨6433812181200716399934, 0⟩)
  | .score .fourth => (⟨2196596023061756377600, 0⟩, ⟨2196597275192413585912, 0⟩)
  | .residual .fourth => (⟨13010573289834243622400, 0⟩, ⟨13010580706281106414088, 0⟩)
  | .score .fifth => (⟨6667402419924427737600, 0⟩, ⟨6667406220559085309112, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0226_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0226 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0226_first hr
  · exact w150D6Samples0226_second hr
  · exact w150D6Samples0226_third hr
  · exact w150D6Samples0226_fourth hr
  · exact w150D6Samples0226_fifth hr

theorem w150D6Charge0226_checked :
    blockCheck w150D6Packet0226 w150D6Samples0226 MeshSide.shared 20000000 w150D6Charge0226 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0226_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0226 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0226 b :=
  blockPrices_sound w150D6Charge0226_checked w150D6Charge0226_columns hb

theorem w150D6Charge0226_peak :
    packetPeaks w150D6Packet0226 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0226_checked w150D6Charge0226_columns (by decide)

def w150D6Charge0227 : Component → Lanes × Lanes
  | .rough => (⟨65501371844500000000, 0⟩, ⟨65501372279700000000, 0⟩)
  | .score .first => (⟨0, 639898305173012257470⟩, ⟨0, 639898300921441141950⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 786016467356400000000⟩, ⟨0, 786016462134000000000⟩)
  | .residual .second => (⟨786016462134000000000, 0⟩, ⟨786016467356400000000, 0⟩)
  | .score .third => (⟨0, 349676868518932624110⟩, ⟨0, 349676866195632090350⟩)
  | .residual .third => (⟨349676866195632090350, 0⟩, ⟨349676868518932624110, 0⟩)
  | .score .fourth => (⟨34934318255704465400, 0⟩, ⟨34934318487812814840, 0⟩)
  | .residual .fourth => (⟨751082143878295534600, 0⟩, ⟨751082148868587185160, 0⟩)
  | .score .fifth => (⟨367044679392807769900, 0⟩, ⟨367044681831502410540, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0227_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0227 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0227_first hr
  · exact w150D6Samples0227_second hr
  · exact w150D6Samples0227_third hr
  · exact w150D6Samples0227_fourth hr
  · exact w150D6Samples0227_fifth hr

theorem w150D6Charge0227_checked :
    blockCheck w150D6Packet0227 w150D6Samples0227 MeshSide.shared 20000000 w150D6Charge0227 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0227_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0227 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0227 b :=
  blockPrices_sound w150D6Charge0227_checked w150D6Charge0227_columns hb

theorem w150D6Charge0227_peak :
    packetPeaks w150D6Packet0227 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0227_checked w150D6Charge0227_columns (by decide)

def w150D6Charge0228 : Component → Lanes × Lanes
  | .rough => (⟨148070416740680000000, 0⟩, ⟨148070418056540000000, 0⟩)
  | .score .first => (⟨0, 1446534725349624352554⟩, ⟨0, 1446534712494678653868⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1776845016678480000000⟩, ⟨0, 1776845000888160000000⟩)
  | .residual .second => (⟨1776845000888160000000, 0⟩, ⟨1776845016678480000000, 0⟩)
  | .score .third => (⟨0, 790468936821750284602⟩, ⟨0, 790468929797076019084⟩)
  | .residual .third => (⟨790468929797076019084, 0⟩, ⟨790468936821750284602, 0⟩)
  | .score .fourth => (⟨78971461467307397296, 0⟩, ⟨78971462169104485288, 0⟩)
  | .residual .fourth => (⟨1697873539420852602704, 0⟩, ⟨1697873554509375514712, 0⟩)
  | .score .fifth => (⟨820948692029644730636, 0⟩, ⟨820948699325184040058, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0228_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0228 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0228_first hr
  · exact w150D6Samples0228_second hr
  · exact w150D6Samples0228_third hr
  · exact w150D6Samples0228_fourth hr
  · exact w150D6Samples0228_fifth hr

theorem w150D6Charge0228_checked :
    blockCheck w150D6Packet0228 w150D6Samples0228 MeshSide.shared 20000000 w150D6Charge0228 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0228_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0228 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0228 b :=
  blockPrices_sound w150D6Charge0228_checked w150D6Charge0228_columns hb

theorem w150D6Charge0228_peak :
    packetPeaks w150D6Packet0228 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0228_checked w150D6Charge0228_columns (by decide)

def w150D6Charge0229 : Component → Lanes × Lanes
  | .rough => (⟨65500784898300000000, 0⟩, ⟨65500785709160000000, 0⟩)
  | .score .first => (⟨0, 639892574827504263516⟩, ⟨0, 639892566906022290330⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 786009428509920000000⟩, ⟨0, 786009418779600000000⟩)
  | .residual .second => (⟨786009418779600000000, 0⟩, ⟨786009428509920000000, 0⟩)
  | .score .third => (⟨0, 349673737131872261308⟩, ⟨0, 349673732803123477290⟩)
  | .residual .third => (⟨349673732803123477290, 0⟩, ⟨349673737131872261308, 0⟩)
  | .score .fourth => (⟨34934005215461606760, 0⟩, ⟨34934005647923408752, 0⟩)
  | .residual .fourth => (⟨751075413564138393240, 0⟩, ⟨751075422861996591248, 0⟩)
  | .score .fifth => (⟨367041390370399029060, 0⟩, ⟨367041394914148882712, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0229_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0229 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0229_first hr
  · exact w150D6Samples0229_second hr
  · exact w150D6Samples0229_third hr
  · exact w150D6Samples0229_fourth hr
  · exact w150D6Samples0229_fifth hr

theorem w150D6Charge0229_checked :
    blockCheck w150D6Packet0229 w150D6Samples0229 MeshSide.shared 20000000 w150D6Charge0229 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0229_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0229 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0229 b :=
  blockPrices_sound w150D6Charge0229_checked w150D6Charge0229_columns hb

theorem w150D6Charge0229_peak :
    packetPeaks w150D6Packet0229 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0229_checked w150D6Charge0229_columns (by decide)

def w150D6Charge0230 : Component → Lanes × Lanes
  | .rough => (⟨70990589468400000000, 0⟩, ⟨70990590060920000000, 0⟩)
  | .score .first => (⟨0, 693523764192850802292⟩, ⟨0, 693523758404383620840⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 851887080731040000000⟩, ⟨0, 851887073620800000000⟩)
  | .residual .second => (⟨851887073620800000000, 0⟩, ⟨851887080731040000000, 0⟩)
  | .score .third => (⟨0, 378980872657336366996⟩, ⟨0, 378980869494188314920⟩)
  | .residual .third => (⟨378980869494188314920, 0⟩, ⟨378980872657336366996, 0⟩)
  | .score .fourth => (⟨37861922213425944480, 0⟩, ⟨37861922529438902224, 0⟩)
  | .residual .fourth => (⟨814025151407374055520, 0⟩, ⟨814025158201601097776, 0⟩)
  | .score .fifth => (⟨389383894366418172480, 0⟩, ⟨389383897616394638624, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0230_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0230 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0230_first hr
  · exact w150D6Samples0230_second hr
  · exact w150D6Samples0230_third hr
  · exact w150D6Samples0230_fourth hr
  · exact w150D6Samples0230_fifth hr

theorem w150D6Charge0230_checked :
    blockCheck w150D6Packet0230 w150D6Samples0230 MeshSide.shared 20000000 w150D6Charge0230 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0230_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0230 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0230 b :=
  blockPrices_sound w150D6Charge0230_checked w150D6Charge0230_columns hb

theorem w150D6Charge0230_peak :
    packetPeaks w150D6Packet0230 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0230_checked w150D6Charge0230_columns (by decide)

def w150D6Charge0231 : Component → Lanes × Lanes
  | .rough => (⟨13087065870080000000, 0⟩, ⟨13087066078040000000, 0⟩)
  | .score .first => (⟨0, 127850625285607707204⟩, ⟨0, 127850623253997575808⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 157044792936480000000⟩, ⟨0, 157044790440960000000⟩)
  | .residual .second => (⟨157044790440960000000, 0⟩, ⟨157044792936480000000, 0⟩)
  | .score .third => (⟨0, 69864861223489710052⟩, ⟨0, 69864860113302258304⟩)
  | .residual .third => (⟨69864860113302258304, 0⟩, ⟨69864861223489710052, 0⟩)
  | .score .fourth => (⟨6979819067364030976, 0⟩, ⟨6979819178276835088, 0⟩)
  | .residual .fourth => (⟨150064971373595969024, 0⟩, ⟨150064973758203164912, 0⟩)
  | .score .fifth => (⟨71006515539305035136, 0⟩, ⟨71006516667633960668, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0231_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0231 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0231_first hr
  · exact w150D6Samples0231_second hr
  · exact w150D6Samples0231_third hr
  · exact w150D6Samples0231_fourth hr
  · exact w150D6Samples0231_fifth hr

theorem w150D6Charge0231_checked :
    blockCheck w150D6Packet0231 w150D6Samples0231 MeshSide.shared 20000000 w150D6Charge0231 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0231_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0231 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0231 b :=
  blockPrices_sound w150D6Charge0231_checked w150D6Charge0231_columns hb

theorem w150D6Charge0231_peak :
    packetPeaks w150D6Packet0231 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0231_checked w150D6Charge0231_columns (by decide)

def w150D6Charge0232 : Component → Lanes × Lanes
  | .rough => (⟨1573243453097520000000, 0⟩, ⟨1573243503987440000000, 0⟩)
  | .score .first => (⟨0, 12936909867282994893848⟩, ⟨0, 12936909448811025027384⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 18878922047849280000000⟩, ⟨0, 18878921437170240000000⟩)
  | .residual .second => (⟨18878921437170240000000, 0⟩, ⟨18878922047849280000000, 0⟩)
  | .score .third => (⟨0, 6873871053117613604632⟩, ⟨0, 6873870830767578726456⟩)
  | .residual .third => (⟨6873870830767578726456, 0⟩, ⟨6873871053117613604632, 0⟩)
  | .score .fourth => (⟨9649233854134237121760, 0⟩, ⟨9649234166259317274720, 0⟩)
  | .residual .fourth => (⟨9229687583036002878240, 0⟩, ⟨9229687881589962725280, 0⟩)
  | .score .fifth => (⟨6901845616553177588088, 0⟩, ⟨6901845839808116667736, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0232_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0232 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0232_first hr
  · exact w150D6Samples0232_second hr
  · exact w150D6Samples0232_third hr
  · exact w150D6Samples0232_fourth hr
  · exact w150D6Samples0232_fifth hr

theorem w150D6Charge0232_checked :
    blockCheck w150D6Packet0232 w150D6Samples0232 MeshSide.shared 20000000 w150D6Charge0232 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0232_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0232 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0232 b :=
  blockPrices_sound w150D6Charge0232_checked w150D6Charge0232_columns hb

theorem w150D6Charge0232_peak :
    packetPeaks w150D6Packet0232 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0232_checked w150D6Charge0232_columns (by decide)

def w150D6Charge0233 : Component → Lanes × Lanes
  | .rough => (⟨50053419579770020000000, 0⟩, ⟨50053456689461860000000, 0⟩)
  | .score .first => (⟨0, 410438580104833692470742⟩, ⟨0, 410438275805186188919094⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 600641480273542320000000⟩, ⟨0, 600641034957240240000000⟩)
  | .residual .second => (⟨600641034957240240000000, 0⟩, ⟨600641480273542320000000, 0⟩)
  | .score .third => (⟨0, 193283575304994619249980⟩, ⟨0, 193283432004323862340860⟩)
  | .residual .third => (⟨193283432004323862340860, 0⟩, ⟨193283575304994619249980, 0⟩)
  | .score .fourth => (⟨276962488590685482926760, 0⟩, ⟨276962693931153509488680, 0⟩)
  | .residual .fourth => (⟨323678546366554757073240, 0⟩, ⟨323678786342388810511320, 0⟩)
  | .score .fifth => (⟨193283091641070719904724, 0⟩, ⟨193283234941489130909332, 0⟩)
  | .residual .fifth => (⟨340363253142436136, 0⟩, ⟨340363505488340648, 0⟩)

private theorem w150D6Charge0233_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0233 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0233_first hr
  · exact w150D6Samples0233_second hr
  · exact w150D6Samples0233_third hr
  · exact w150D6Samples0233_fourth hr
  · exact w150D6Samples0233_fifth hr

theorem w150D6Charge0233_checked :
    blockCheck w150D6Packet0233 w150D6Samples0233 MeshSide.shared 20000000 w150D6Charge0233 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0233_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0233 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0233 b :=
  blockPrices_sound w150D6Charge0233_checked w150D6Charge0233_columns hb

theorem w150D6Charge0233_peak :
    packetPeaks w150D6Packet0233 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0233_checked w150D6Charge0233_columns (by decide)

def w150D6Charge0234 : Component → Lanes × Lanes
  | .rough => (⟨106555388711744000000000, 0⟩, ⟨106555426251651940000000, 0⟩)
  | .score .first => (⟨0, 906541290910443080147374⟩, ⟨0, 906540971532277164742400⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1278665115019823280000000⟩, ⟨0, 1278664664540928000000000⟩)
  | .residual .second => (⟨1278664664540928000000000, 0⟩, ⟨1278665115019823280000000, 0⟩)
  | .score .third => (⟨0, 538105382070260429433730⟩, ⟨0, 538105192493556402848000⟩)
  | .residual .third => (⟨538105192493556402848000, 0⟩, ⟨538105382070260429433730, 0⟩)
  | .score .fourth => (⟨663011805982169862713600, 0⟩, ⟨663012039563994870505186, 0⟩)
  | .residual .fourth => (⟨615652858558758137286400, 0⟩, ⟨615653075455828409494814, 0⟩)
  | .score .fifth => (⟨557484783326882904057600, 0⟩, ⟨557484979731097623378126, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0234_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0234 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0234_first hr
  · exact w150D6Samples0234_second hr
  · exact w150D6Samples0234_third hr
  · exact w150D6Samples0234_fourth hr
  · exact w150D6Samples0234_fifth hr

theorem w150D6Charge0234_checked :
    blockCheck w150D6Packet0234 w150D6Samples0234 MeshSide.shared 20000000 w150D6Charge0234 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0234_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0234 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0234 b :=
  blockPrices_sound w150D6Charge0234_checked w150D6Charge0234_columns hb

theorem w150D6Charge0234_peak :
    packetPeaks w150D6Packet0234 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0234_checked w150D6Charge0234_columns (by decide)

def w150D6Charge0235 : Component → Lanes × Lanes
  | .rough => (⟨196473726396110080000000, 0⟩, ⟨196473924233460460000000, 0⟩)
  | .score .first => (⟨0, 1667006606677095711471246⟩, ⟨0, 1667004928102336146580608⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2357687090801525520000000⟩, ⟨0, 2357684716753320960000000⟩)
  | .residual .second => (⟨2357684716753320960000000, 0⟩, ⟨2357687090801525520000000, 0⟩)
  | .score .third => (⟨0, 892445903027523095675612⟩, ⟨0, 892445004388512848926976⟩)
  | .residual .third => (⟨892445004388512848926976, 0⟩, ⟨892445903027523095675612, 0⟩)
  | .score .fourth => (⟨1104619869687450147137152, 0⟩, ⟨1104620981973923278298374, 0⟩)
  | .residual .fourth => (⟨1253064847065870812862848, 0⟩, ⟨1253066108827602241701626, 0⟩)
  | .score .fifth => (⟨924683395784218571403776, 0⟩, ⟨924684326885370455254712, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0235_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0235 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0235_first hr
  · exact w150D6Samples0235_second hr
  · exact w150D6Samples0235_third hr
  · exact w150D6Samples0235_fourth hr
  · exact w150D6Samples0235_fifth hr

theorem w150D6Charge0235_checked :
    blockCheck w150D6Packet0235 w150D6Samples0235 MeshSide.shared 20000000 w150D6Charge0235 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0235_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0235 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0235 b :=
  blockPrices_sound w150D6Charge0235_checked w150D6Charge0235_columns hb

theorem w150D6Charge0235_peak :
    packetPeaks w150D6Packet0235 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0235_checked w150D6Charge0235_columns (by decide)

def w150D6Charge0236 : Component → Lanes × Lanes
  | .rough => (⟨9280946196419740000000, 0⟩, ⟨9280947309822880000000, 0⟩)
  | .score .first => (⟨0, 78745312091964135087888⟩, ⟨0, 78745302645161474040774⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 111371367717874560000000⟩, ⟨0, 111371354357036880000000⟩)
  | .residual .second => (⟨111371354357036880000000, 0⟩, ⟨111371367717874560000000, 0⟩)
  | .score .third => (⟨0, 41764304658465854202960⟩, ⟨0, 41764299648146713888830⟩)
  | .residual .third => (⟨41764299648146713888830, 0⟩, ⟨41764304658465854202960, 0⟩)
  | .score .fourth => (⟨49189058461471745172778, 0⟩, ⟨49189064362513620167536, 0⟩)
  | .residual .fourth => (⟨62182295895565134827222, 0⟩, ⟨62182303355360939832464, 0⟩)
  | .score .fifth => (⟨42064280247296632009058, 0⟩, ⟨42064285293603411294896, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0236_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0236 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0236_first hr
  · exact w150D6Samples0236_second hr
  · exact w150D6Samples0236_third hr
  · exact w150D6Samples0236_fourth hr
  · exact w150D6Samples0236_fifth hr

theorem w150D6Charge0236_checked :
    blockCheck w150D6Packet0236 w150D6Samples0236 MeshSide.shared 20000000 w150D6Charge0236 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0236_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0236 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0236 b :=
  blockPrices_sound w150D6Charge0236_checked w150D6Charge0236_columns hb

theorem w150D6Charge0236_peak :
    packetPeaks w150D6Packet0236 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0236_checked w150D6Charge0236_columns (by decide)

def w150D6Charge0237 : Component → Lanes × Lanes
  | .rough => (⟨203305818811237440000000, 0⟩, ⟨203305898815726220000000, 0⟩)
  | .score .first => (⟨0, 1720281625313506368330082⟩, ⟨0, 1720280948352076362893664⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2439670785788714640000000⟩, ⟨0, 2439669825734849280000000⟩)
  | .residual .second => (⟨2439669825734849280000000, 0⟩, ⟨2439670785788714640000000, 0⟩)
  | .score .third => (⟨0, 820262025149315440163778⟩, ⟨0, 820261702361612919049056⟩)
  | .residual .third => (⟨820261702361612919049056, 0⟩, ⟨820262025149315440163778, 0⟩)
  | .score .fourth => (⟨1021047952160322693455136, 0⟩, ⟨1021048353961018365119318, 0⟩)
  | .residual .fourth => (⟨1418621873574526586544864, 0⟩, ⟨1418622431827696274880682, 0⟩)
  | .score .fifth => (⟨850004652413912998313760, 0⟩, ⟨850004986906000212680630, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0237_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0237 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0237_first hr
  · exact w150D6Samples0237_second hr
  · exact w150D6Samples0237_third hr
  · exact w150D6Samples0237_fourth hr
  · exact w150D6Samples0237_fifth hr

theorem w150D6Charge0237_checked :
    blockCheck w150D6Packet0237 w150D6Samples0237 MeshSide.shared 20000000 w150D6Charge0237 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0237_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0237 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0237 b :=
  blockPrices_sound w150D6Charge0237_checked w150D6Charge0237_columns hb

theorem w150D6Charge0237_peak :
    packetPeaks w150D6Packet0237 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0237_checked w150D6Charge0237_columns (by decide)

def w150D6Charge0238 : Component → Lanes × Lanes
  | .rough => (⟨76667364927422640000000, 0⟩, ⟨76667423736795900000000, 0⟩)
  | .score .first => (⟨0, 648724710314861563753290⟩, ⟨0, 648724212696815040275784⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 920009084841550800000000⟩, ⟨0, 920008379129071680000000⟩)
  | .residual .second => (⟨920008379129071680000000, 0⟩, ⟨920009084841550800000000, 0⟩)
  | .score .third => (⟨0, 306080291126979860479980⟩, ⟨0, 306080056341601520228208⟩)
  | .residual .third => (⟨306080056341601520228208, 0⟩, ⟨306080291126979860479980, 0⟩)
  | .score .fourth => (⟨360336975495501566886408, 0⟩, ⟨360337251899832292940730, 0⟩)
  | .residual .fourth => (⟨559671403633570113113592, 0⟩, ⟨559671832941718507059270, 0⟩)
  | .score .fifth => (⟨307194324489983695393440, 0⟩, ⟨307194560130085704731400, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0238_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0238 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0238_first hr
  · exact w150D6Samples0238_second hr
  · exact w150D6Samples0238_third hr
  · exact w150D6Samples0238_fourth hr
  · exact w150D6Samples0238_fifth hr

theorem w150D6Charge0238_checked :
    blockCheck w150D6Packet0238 w150D6Samples0238 MeshSide.shared 20000000 w150D6Charge0238 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0238_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0238 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0238 b :=
  blockPrices_sound w150D6Charge0238_checked w150D6Charge0238_columns hb

theorem w150D6Charge0238_peak :
    packetPeaks w150D6Packet0238 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0238_checked w150D6Charge0238_columns (by decide)

def w150D6Charge0239 : Component → Lanes × Lanes
  | .rough => (⟨454341151423849700000000, 0⟩, ⟨454341715929687200000000, 0⟩)
  | .score .first => (⟨0, 3973744660683019106621200⟩, ⟨0, 3973739723425490156377450⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5452100591156246400000000⟩, ⟨0, 5452093817086196400000000⟩)
  | .residual .second => (⟨5452093817086196400000000, 0⟩, ⟨5452100591156246400000000, 0⟩)
  | .score .third => (⟨0, 2142397974970143389289520⟩, ⟨0, 2142395313105470355418270⟩)
  | .residual .third => (⟨2142395313105470355418270, 0⟩, ⟨2142397974970143389289520, 0⟩)
  | .score .fourth => (⟨2322190237632630698495260, 0⟩, ⟨2322193122887335936977760, 0⟩)
  | .residual .fourth => (⟨3129903579453565701504740, 0⟩, ⟨3129907468268910463022240, 0⟩)
  | .score .fifth => (⟨2283417536150076785641750, 0⟩, ⟨2283420373230813511798000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0239_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0239 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0239_first hr
  · exact w150D6Samples0239_second hr
  · exact w150D6Samples0239_third hr
  · exact w150D6Samples0239_fourth hr
  · exact w150D6Samples0239_fifth hr

theorem w150D6Charge0239_checked :
    blockCheck w150D6Packet0239 w150D6Samples0239 MeshSide.shared 20000000 w150D6Charge0239 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0239_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0239 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0239 b :=
  blockPrices_sound w150D6Charge0239_checked w150D6Charge0239_columns hb

theorem w150D6Charge0239_peak :
    packetPeaks w150D6Packet0239 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0239_checked w150D6Charge0239_columns (by decide)

def w150D6Charge0240 : Component → Lanes × Lanes
  | .rough => (⟨308670676182691320000000, 0⟩, ⟨308670795803470080000000, 0⟩)
  | .score .first => (⟨0, 2699683704418284169687680⟩, ⟨0, 2699682658195993241294220⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3704049549641640960000000⟩, ⟨0, 3704048114192295840000000⟩)
  | .residual .second => (⟨3704048114192295840000000, 0⟩, ⟨3704049549641640960000000, 0⟩)
  | .score .third => (⟨0, 1442443754592394086304512⟩, ⟨0, 1442443195594757809433448⟩)
  | .residual .third => (⟨1442443195594757809433448, 0⟩, ⟨1442443754592394086304512, 0⟩)
  | .score .fourth => (⟨1478191025678962893123552, 0⟩, ⟨1478191598530144723903488, 0⟩)
  | .residual .fourth => (⟨2225857088513332946876448, 0⟩, ⟨2225857951111496236096512, 0⟩)
  | .score .fifth => (⟨1497579680330296756083240, 0⟩, ⟨1497580260695266411426560, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0240_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0240 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0240_first hr
  · exact w150D6Samples0240_second hr
  · exact w150D6Samples0240_third hr
  · exact w150D6Samples0240_fourth hr
  · exact w150D6Samples0240_fifth hr

theorem w150D6Charge0240_checked :
    blockCheck w150D6Packet0240 w150D6Samples0240 MeshSide.shared 20000000 w150D6Charge0240 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0240_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0240 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0240 b :=
  blockPrices_sound w150D6Charge0240_checked w150D6Charge0240_columns hb

theorem w150D6Charge0240_peak :
    packetPeaks w150D6Packet0240 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0240_checked w150D6Charge0240_columns (by decide)

def w150D6ChargePage015 : Component → Lanes × Lanes
  | .rough => (⟨1411623968601815980000000, 0⟩, ⟨1411625067431346640000000, 0⟩)
  | .score .first => (⟨0, 12162905803799496275931996⟩, ⟨0, 12162896312345062281296026⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 16939500809176159680000000⟩, ⟨0, 16939487623221791760000000⟩)
  | .residual .second => (⟨16939487623221791760000000, 0⟩, ⟨16939500809176159680000000, 0⟩)
  | .score .third => (⟨0, 6407624968546248739164342⟩, ⟨0, 6407619941999729307162576⟩)
  | .residual .third => (⟨6407619941999729307162576, 0⟩, ⟨6407624968546248739164342, 0⟩)
  | .score .fourth => (⟨7292913422511131031663350, 0⟩, ⟨7292919120118820568168744, 0⟩)
  | .residual .fourth => (⟨9646574200710660728336650, 0⟩, ⟨9646581689057339111831256, 0⟩)
  | .score .fifth => (⟨6687822396693316587769040, 0⟩, ⟨6687827672300561788477994, 0⟩)
  | .residual .fifth => (⟨340363253142436136, 0⟩, ⟨340363505488340648, 0⟩)

theorem w150D6ChargePage015_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page015.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage015 b := by
  have h1 := w150D6Charge0225_price hb
  have h2 := w150D6Charge0226_price hb
  have h3 := w150D6Charge0227_price hb
  have h4 := w150D6Charge0228_price hb
  have h5 := w150D6Charge0229_price hb
  have h6 := w150D6Charge0230_price hb
  have h7 := w150D6Charge0231_price hb
  have h8 := w150D6Charge0232_price hb
  have h9 := w150D6Charge0233_price hb
  have h10 := w150D6Charge0234_price hb
  have h11 := w150D6Charge0235_price hb
  have h12 := w150D6Charge0236_price hb
  have h13 := w150D6Charge0237_price hb
  have h14 := w150D6Charge0238_price hb
  have h15 := w150D6Charge0239_price hb
  have h16 := w150D6Charge0240_price hb
  simp only [w150D6Page015, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage015_peak :
    packetPeaks (w150D6Page015.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page015, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0225_peak, w150D6Charge0226_peak, w150D6Charge0227_peak, w150D6Charge0228_peak, w150D6Charge0229_peak, w150D6Charge0230_peak, w150D6Charge0231_peak, w150D6Charge0232_peak, w150D6Charge0233_peak, w150D6Charge0234_peak, w150D6Charge0235_peak, w150D6Charge0236_peak, w150D6Charge0237_peak, w150D6Charge0238_peak, w150D6Charge0239_peak, w150D6Charge0240_peak]


end Goldbach.DS7.Finite
