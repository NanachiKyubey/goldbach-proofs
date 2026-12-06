import Goldbach.DoubleSieve7Data150DegreeD6Page029
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0105
import Goldbach.DoubleSieve7Data150SamplesD6Part0106
import Goldbach.DoubleSieve7Data150SamplesD6Part0107
import Goldbach.DoubleSieve7Data150SamplesD6Part0108
import Goldbach.DoubleSieve7Data150SamplesD6Part0109
import Goldbach.DoubleSieve7Data150SamplesD6Part0110

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0449 : Component → Lanes × Lanes
  | .rough => (⟨3835613445845400000000, 0⟩, ⟨3835615844714480000000, 0⟩)
  | .score .first => (⟨0, 33546904122984229325080⟩, ⟨0, 33546883142095034895900⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 46027390136573760000000⟩, ⟨0, 46027361350144800000000⟩)
  | .residual .second => (⟨46027361350144800000000, 0⟩, ⟨46027390136573760000000, 0⟩)
  | .score .third => (⟨0, 16316137145969782048136⟩, ⟨0, 16316126941538866881780⟩)
  | .residual .third => (⟨16316126941538866881780, 0⟩, ⟨16316137145969782048136, 0⟩)
  | .score .fourth => (⟨20456627930335693544220, 0⟩, ⟨20456640724318433463064, 0⟩)
  | .residual .fourth => (⟨25570733419809106455780, 0⟩, ⟨25570749412255326536936, 0⟩)
  | .score .fifth => (⟨17390481884158818837240, 0⟩, ⟨17390492760512723424688, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0449_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0449 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0449_first hr
  · exact w150D6Samples0449_second hr
  · exact w150D6Samples0449_third hr
  · exact w150D6Samples0449_fourth hr
  · exact w150D6Samples0449_fifth hr

theorem w150D6Charge0449_checked :
    blockCheck w150D6Packet0449 w150D6Samples0449 MeshSide.shared 20000000 w150D6Charge0449 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0449_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0449 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0449 b :=
  blockPrices_sound w150D6Charge0449_checked w150D6Charge0449_columns hb

theorem w150D6Charge0449_peak :
    packetPeaks w150D6Packet0449 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0449_checked w150D6Charge0449_columns (by decide)

def w150D6Charge0450 : Component → Lanes × Lanes
  | .rough => (⟨9780328148380000000, 0⟩, ⟨9780328189240000000, 0⟩)
  | .score .first => (⟨0, 85465202282728385652⟩, ⟨0, 85465201926188198666⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 117363938270880000000⟩, ⟨0, 117363937780560000000⟩)
  | .residual .second => (⟨117363937780560000000, 0⟩, ⟨117363938270880000000, 0⟩)
  | .score .third => (⟨0, 37003990511451903096⟩, ⟨0, 37003990358000794000⟩)
  | .residual .third => (⟨37003990358000794000, 0⟩, ⟨37003990511451903096, 0⟩)
  | .score .fourth => (⟨41556306968614768838, 0⟩, ⟨41556307144851012708, 0⟩)
  | .residual .fourth => (⟨75807630811945231162, 0⟩, ⟨75807631126028987292, 0⟩)
  | .score .fifth => (⟨40653463588247405712, 0⟩, ⟨40653463756944138864, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0450_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0450 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0450_first hr
  · exact w150D6Samples0450_second hr
  · exact w150D6Samples0450_third hr
  · exact w150D6Samples0450_fourth hr
  · exact w150D6Samples0450_fifth hr

theorem w150D6Charge0450_checked :
    blockCheck w150D6Packet0450 w150D6Samples0450 MeshSide.shared 20000000 w150D6Charge0450 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0450_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0450 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0450 b :=
  blockPrices_sound w150D6Charge0450_checked w150D6Charge0450_columns hb

theorem w150D6Charge0450_peak :
    packetPeaks w150D6Packet0450 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0450_checked w150D6Charge0450_columns (by decide)

def w150D6Charge0451 : Component → Lanes × Lanes
  | .rough => (⟨2495417942880000000, 0⟩, ⟨2495419596000000000, 0⟩)
  | .score .first => (⟨0, 22420396561071560400⟩, ⟨0, 22420381708416711312⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 29945035152000000000⟩, ⟨0, 29945015314560000000⟩)
  | .residual .second => (⟨29945015314560000000, 0⟩, ⟨29945035152000000000, 0⟩)
  | .score .third => (⟨0, 9636170072996628000⟩, ⟨0, 9636163689402663840⟩)
  | .residual .third => (⟨9636163689402663840, 0⟩, ⟨9636170072996628000, 0⟩)
  | .score .fourth => (⟨9648964434824255376, 0⟩, ⟨9648970826898229200, 0⟩)
  | .residual .fourth => (⟨20296050879735744624, 0⟩, ⟨20296064325101770800, 0⟩)
  | .score .fifth => (⟨10568569117505947200, 0⟩, ⟨10568576118783240000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0451_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0451 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0451_first hr
  · exact w150D6Samples0451_second hr
  · exact w150D6Samples0451_third hr
  · exact w150D6Samples0451_fourth hr
  · exact w150D6Samples0451_fifth hr

theorem w150D6Charge0451_checked :
    blockCheck w150D6Packet0451 w150D6Samples0451 MeshSide.shared 20000000 w150D6Charge0451 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0451_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0451 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0451 b :=
  blockPrices_sound w150D6Charge0451_checked w150D6Charge0451_columns hb

theorem w150D6Charge0451_peak :
    packetPeaks w150D6Packet0451 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0451_checked w150D6Charge0451_columns (by decide)

def w150D6Charge0452 : Component → Lanes × Lanes
  | .rough => (⟨19411003166570220000000, 0⟩, ⟨19411006297709760000000, 0⟩)
  | .score .first => (⟨0, 174848461253760682251744⟩, ⟨0, 174848433049404754326318⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 232932075572517120000000⟩, ⟨0, 232932037998842640000000⟩)
  | .residual .second => (⟨232932037998842640000000, 0⟩, ⟨232932075572517120000000, 0⟩)
  | .score .third => (⟨0, 91530447516251957267616⟩, ⟨0, 91530432751710699772602⟩)
  | .residual .third => (⟨91530432751710699772602, 0⟩, ⟨91530447516251957267616, 0⟩)
  | .score .fourth => (⟨81957686901282396821226, 0⟩, ⟨81957700121668373858208, 0⟩)
  | .residual .fourth => (⟨150974351097560243178774, 0⟩, ⟨150974375450848746141792, 0⟩)
  | .score .fifth => (⟨96977822155458283549104, 0⟩, ⟨96977837798704067826432, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0452_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0452 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0452_first hr
  · exact w150D6Samples0452_second hr
  · exact w150D6Samples0452_third hr
  · exact w150D6Samples0452_fourth hr
  · exact w150D6Samples0452_fifth hr

theorem w150D6Charge0452_checked :
    blockCheck w150D6Packet0452 w150D6Samples0452 MeshSide.shared 20000000 w150D6Charge0452 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0452_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0452 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0452 b :=
  blockPrices_sound w150D6Charge0452_checked w150D6Charge0452_columns hb

theorem w150D6Charge0452_peak :
    packetPeaks w150D6Packet0452 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0452_checked w150D6Charge0452_columns (by decide)

def w150D6Charge0453 : Component → Lanes × Lanes
  | .rough => (⟨173427419626872560000000, 0⟩, ⟨173427528000991160000000, 0⟩)
  | .score .first => (⟨0, 1562182606349191268859404⟩, ⟨0, 1562181630147979115407064⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2081130336011893920000000⟩, ⟨0, 2081129035522470720000000⟩)
  | .residual .second => (⟨2081129035522470720000000, 0⟩, ⟨2081130336011893920000000, 0⟩)
  | .score .third => (⟨0, 847794574096893251960560⟩, ⟨0, 847794044313699195892960⟩)
  | .residual .third => (⟨847794044313699195892960, 0⟩, ⟨847794574096893251960560, 0⟩)
  | .score .fourth => (⟨676367994452062707922616, 0⟩, ⟨676368417111786330046076, 0⟩)
  | .residual .fourth => (⟨1404761041070408012077384, 0⟩, ⟨1404761918900107589953924, 0⟩)
  | .score .fifth => (⟨896463692136008912583256, 0⟩, ⟨896464252332676205255116, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0453_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0453 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0453_first hr
  · exact w150D6Samples0453_second hr
  · exact w150D6Samples0453_third hr
  · exact w150D6Samples0453_fourth hr
  · exact w150D6Samples0453_fifth hr

theorem w150D6Charge0453_checked :
    blockCheck w150D6Packet0453 w150D6Samples0453 MeshSide.shared 20000000 w150D6Charge0453 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0453_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0453 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0453 b :=
  blockPrices_sound w150D6Charge0453_checked w150D6Charge0453_columns hb

theorem w150D6Charge0453_peak :
    packetPeaks w150D6Packet0453 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0453_checked w150D6Charge0453_columns (by decide)

def w150D6Charge0454 : Component → Lanes × Lanes
  | .rough => (⟨3455179608421840000000, 0⟩, ⟨3455180639027920000000, 0⟩)
  | .score .first => (⟨0, 31123219931111813997448⟩, ⟨0, 31123210647724622060296⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 41462167668335040000000⟩, ⟨0, 41462155301062080000000⟩)
  | .residual .second => (⟨41462155301062080000000, 0⟩, ⟨41462167668335040000000, 0⟩)
  | .score .third => (⟨0, 15694509169860317156624⟩, ⟨0, 15694504488525746578448⟩)
  | .residual .third => (⟨15694504488525746578448, 0⟩, ⟨15694509169860317156624, 0⟩)
  | .score .fourth => (⟨15701892699082434998920, 0⟩, ⟨15701897382620750557960, 0⟩)
  | .residual .fourth => (⟨25760262601979645001080, 0⟩, ⟨25760270285714289442040, 0⟩)
  | .score .fifth => (⟨16664145708273562067192, 0⟩, ⟨16664150678831342360696, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0454_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0454 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0454_first hr
  · exact w150D6Samples0454_second hr
  · exact w150D6Samples0454_third hr
  · exact w150D6Samples0454_fourth hr
  · exact w150D6Samples0454_fifth hr

theorem w150D6Charge0454_checked :
    blockCheck w150D6Packet0454 w150D6Samples0454 MeshSide.shared 20000000 w150D6Charge0454 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0454_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0454 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0454 b :=
  blockPrices_sound w150D6Charge0454_checked w150D6Charge0454_columns hb

theorem w150D6Charge0454_peak :
    packetPeaks w150D6Packet0454 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0454_checked w150D6Charge0454_columns (by decide)

def w150D6Charge0455 : Component → Lanes × Lanes
  | .rough => (⟨149374479821640000000, 0⟩, ⟨149374485756200000000, 0⟩)
  | .score .first => (⟨0, 1345520092285216895780⟩, ⟨0, 1345520038828499180916⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1792493829074400000000⟩, ⟨0, 1792493757859680000000⟩)
  | .residual .second => (⟨1792493757859680000000, 0⟩, ⟨1792493829074400000000, 0⟩)
  | .score .third => (⟨0, 652652276085336233860⟩, ⟨0, 652652250155847191892⟩)
  | .residual .third => (⟨652652250155847191892, 0⟩, ⟨652652276085336233860, 0⟩)
  | .score .fourth => (⟨726956703024676257228, 0⟩, ⟨726956731906237395740, 0⟩)
  | .residual .fourth => (⟨1065537054835003742772, 0⟩, ⟨1065537097168162604260, 0⟩)
  | .score .fifth => (⟨694571822863561293816, 0⟩, ⟨694571850458490240280, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0455_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0455 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0455_first hr
  · exact w150D6Samples0455_second hr
  · exact w150D6Samples0455_third hr
  · exact w150D6Samples0455_fourth hr
  · exact w150D6Samples0455_fifth hr

theorem w150D6Charge0455_checked :
    blockCheck w150D6Packet0455 w150D6Samples0455 MeshSide.shared 20000000 w150D6Charge0455 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0455_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0455 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0455 b :=
  blockPrices_sound w150D6Charge0455_checked w150D6Charge0455_columns hb

theorem w150D6Charge0455_peak :
    packetPeaks w150D6Packet0455 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0455_checked w150D6Charge0455_columns (by decide)

def w150D6Charge0456 : Component → Lanes × Lanes
  | .rough => (⟨532502035668718900000000, 0⟩, ⟨532502214163854440000000, 0⟩)
  | .score .first => (⟨0, 2758773359831421740609340⟩, ⟨0, 2758772435088553656069150⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3834015941979751968000000⟩, ⟨0, 3834014656814776080000000⟩)
  | .residual .second => (⟨3834014656814776080000000, 0⟩, ⟨3834015941979751968000000, 0⟩)
  | .score .third => (⟨0, 1120987504357404641371524⟩, ⟨0, 1120987128601565122266690⟩)
  | .residual .third => (⟨1120987128601565122266690, 0⟩, ⟨1120987504357404641371524, 0⟩)
  | .score .fourth => (⟨3976018305921642520860250, 0⟩, ⟨3976019638686362441150900, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2289416035065334882515960, 0⟩, ⟨2289416802479538235282416, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0456_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0456 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0456_first hr
  · exact w150D6Samples0456_second hr
  · exact w150D6Samples0456_third hr
  · exact w150D6Samples0456_fourth hr
  · exact w150D6Samples0456_fifth hr

theorem w150D6Charge0456_checked :
    blockCheck w150D6Packet0456 w150D6Samples0456 MeshSide.shared 20000000 w150D6Charge0456 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0456_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0456 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0456 b :=
  blockPrices_sound w150D6Charge0456_checked w150D6Charge0456_columns hb

theorem w150D6Charge0456_peak :
    packetPeaks w150D6Packet0456 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0456_checked w150D6Charge0456_columns (by decide)

def w150D6Charge0457 : Component → Lanes × Lanes
  | .rough => (⟨1550988986909426020000000, 0⟩, ⟨1550991467925923220000000, 0⟩)
  | .score .first => (⟨0, 8035335495756722981210670⟩, ⟨0, 8035322642172201224626470⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 11167138569066647184000000⟩, ⟨0, 11167120705747867344000000⟩)
  | .residual .second => (⟨11167120705747867344000000, 0⟩, ⟨11167138569066647184000000, 0⟩)
  | .score .third => (⟨0, 3265041925956981392557362⟩, ⟨0, 3265036703089512507277242⟩)
  | .residual .third => (⟨3265036703089512507277242, 0⟩, ⟨3265041925956981392557362, 0⟩)
  | .score .fourth => (⟨11580726816359471254318450, 0⟩, ⟨11580745341297122943885450, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨6668254427198556979413528, 0⟩, ⟨6668265093972712721815608, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0457_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0457 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0457_first hr
  · exact w150D6Samples0457_second hr
  · exact w150D6Samples0457_third hr
  · exact w150D6Samples0457_fourth hr
  · exact w150D6Samples0457_fifth hr

theorem w150D6Charge0457_checked :
    blockCheck w150D6Packet0457 w150D6Samples0457 MeshSide.shared 20000000 w150D6Charge0457 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0457_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0457 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0457 b :=
  blockPrices_sound w150D6Charge0457_checked w150D6Charge0457_columns hb

theorem w150D6Charge0457_peak :
    packetPeaks w150D6Packet0457 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0457_checked w150D6Charge0457_columns (by decide)

def w150D6Charge0458 : Component → Lanes × Lanes
  | .rough => (⟨926021437168428720000000, 0⟩, ⟨926022994433465260000000, 0⟩)
  | .score .first => (⟨0, 6763534159120458559409312⟩, ⟨0, 6763522785088352708686464⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 8889820746561266496000000⟩, ⟨0, 8889805796816915712000000⟩)
  | .residual .second => (⟨8889805796816915712000000, 0⟩, ⟨8889820746561266496000000, 0⟩)
  | .score .third => (⟨0, 4235966156306344437248114⟩, ⟨0, 4235959032809378556491208⟩)
  | .residual .third => (⟨4235959032809378556491208, 0⟩, ⟨4235966156306344437248114, 0⟩)
  | .score .fourth => (⟨7593380414888301346143600, 0⟩, ⟨7593393184469387299326300, 0⟩)
  | .residual .fourth => (⟨1296425381928614365856400, 0⟩, ⟨1296427562091879196673700, 0⟩)
  | .score .fifth => (⟨4235951902444312359590064, 0⟩, ⟨4235959025929287299565612, 0⟩)
  | .residual .fifth => (⟨7130365066196901144, 0⟩, ⟨7130377057137682502, 0⟩)

private theorem w150D6Charge0458_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0458 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0458_first hr
  · exact w150D6Samples0458_second hr
  · exact w150D6Samples0458_third hr
  · exact w150D6Samples0458_fourth hr
  · exact w150D6Samples0458_fifth hr

theorem w150D6Charge0458_checked :
    blockCheck w150D6Packet0458 w150D6Samples0458 MeshSide.shared 20000000 w150D6Charge0458 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0458_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0458 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0458 b :=
  blockPrices_sound w150D6Charge0458_checked w150D6Charge0458_columns hb

theorem w150D6Charge0458_peak :
    packetPeaks w150D6Packet0458 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0458_checked w150D6Charge0458_columns (by decide)

def w150D6Charge0459 : Component → Lanes × Lanes
  | .rough => (⟨202498196580333140000000, 0⟩, ⟨202498280744048220000000, 0⟩)
  | .score .first => (⟨0, 1434884419584184179425340⟩, ⟨0, 1434883813013800237613546⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1894094158100320224000000⟩, ⟨0, 1894093359340415280000000⟩)
  | .residual .second => (⟨1894093359340415280000000, 0⟩, ⟨1894094158100320224000000, 0⟩)
  | .score .third => (⟨0, 882167936100192389120346⟩, ⟨0, 882167559253599495163710⟩)
  | .residual .third => (⟨882167559253599495163710, 0⟩, ⟨882167936100192389120346, 0⟩)
  | .score .fourth => (⟨1627226672562526073665700, 0⟩, ⟨1627227356564237332241100, 0⟩)
  | .residual .fourth => (⟨266866686777889206334300, 0⟩, ⟨266866801536082891758900, 0⟩)
  | .score .fifth => (⟨926298881016065697024468, 0⟩, ⟨926299266010877588255964, 0⟩)
  | .residual .fifth => (⟨1399174520211470156, 0⟩, ⟨1399175138717680170, 0⟩)

private theorem w150D6Charge0459_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0459 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0459_first hr
  · exact w150D6Samples0459_second hr
  · exact w150D6Samples0459_third hr
  · exact w150D6Samples0459_fourth hr
  · exact w150D6Samples0459_fifth hr

theorem w150D6Charge0459_checked :
    blockCheck w150D6Packet0459 w150D6Samples0459 MeshSide.shared 20000000 w150D6Charge0459 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0459_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0459 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0459 b :=
  blockPrices_sound w150D6Charge0459_checked w150D6Charge0459_columns hb

theorem w150D6Charge0459_peak :
    packetPeaks w150D6Packet0459 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0459_checked w150D6Charge0459_columns (by decide)

def w150D6Charge0460 : Component → Lanes × Lanes
  | .rough => (⟨28286214116107360000000, 0⟩, ⟨28286245851185880000000, 0⟩)
  | .score .first => (⟨0, 180425058079962352972590⟩, ⟨0, 180424881465204785925078⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 242416948196342976000000⟩, ⟨0, 242416705745276064000000⟩)
  | .residual .second => (⟨242416705745276064000000, 0⟩, ⟨242416948196342976000000, 0⟩)
  | .score .third => (⟨14533446977608623753114, 49545603999962539499854⟩, ⟨14533452212032462449430, 49545533336591763617686⟩)
  | .residual .third => (⟨49545533336591763617686, 0⟩, ⟨49545603999962539499854, 0⟩)
  | .score .fourth => (⟨133399663576291485346100, 21531097580864450423450⟩, ⟨133399853835014196632900, 21531089826141841760310⟩)
  | .residual .fourth => (⟨130548131995126420414210, 0⟩, ⟨130548191942193229790550, 0⟩)
  | .score .fifth => (⟨132362109827376580413702, 0⟩, ⟨132362256064937605695106, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0460_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0460 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0460_first hr
  · exact w150D6Samples0460_second hr
  · exact w150D6Samples0460_third hr
  · exact w150D6Samples0460_fourth hr
  · exact w150D6Samples0460_fifth hr

theorem w150D6Charge0460_checked :
    blockCheck w150D6Packet0460 w150D6Samples0460 MeshSide.shared 20000000 w150D6Charge0460 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0460_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0460 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0460 b :=
  blockPrices_sound w150D6Charge0460_checked w150D6Charge0460_columns hb

theorem w150D6Charge0460_peak :
    packetPeaks w150D6Packet0460 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0460_checked w150D6Charge0460_columns (by decide)

def w150D6Charge0461 : Component → Lanes × Lanes
  | .rough => (⟨3508687919743120000000, 0⟩, ⟨3508689149264340000000, 0⟩)
  | .score .first => (⟨0, 33359551193179628066376⟩, ⟨0, 33359539503265150948768⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 42104269791172080000000⟩, ⟨0, 42104255036917440000000⟩)
  | .residual .second => (⟨42104255036917440000000, 0⟩, ⟨42104269791172080000000, 0⟩)
  | .score .third => (⟨3319740864839449296256, 0⟩, ⟨3319742028149476173792, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 14034756246188445073566⟩, ⟨0, 14034751328103688025688⟩)
  | .residual .fourth => (⟨56139006365021128025688, 0⟩, ⟨56139026037360525073566, 0⟩)
  | .score .fifth => (⟨20638278129193810970312, 0⟩, ⟨20638285361299226023434, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0461_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0461 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0461_first hr
  · exact w150D6Samples0461_second hr
  · exact w150D6Samples0461_third hr
  · exact w150D6Samples0461_fourth hr
  · exact w150D6Samples0461_fifth hr

theorem w150D6Charge0461_checked :
    blockCheck w150D6Packet0461 w150D6Samples0461 MeshSide.shared 20000000 w150D6Charge0461 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0461_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0461 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0461 b :=
  blockPrices_sound w150D6Charge0461_checked w150D6Charge0461_columns hb

theorem w150D6Charge0461_peak :
    packetPeaks w150D6Packet0461 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0461_checked w150D6Charge0461_columns (by decide)

def w150D6Charge0462 : Component → Lanes × Lanes
  | .rough => (⟨2283768627899020000000, 0⟩, ⟨2283770352560360000000, 0⟩)
  | .score .first => (⟨0, 21713395159464865554704⟩, ⟨0, 21713378761908452017528⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 27405244230724320000000⟩, ⟨0, 27405223534788240000000⟩)
  | .residual .second => (⟨27405223534788240000000, 0⟩, ⟨27405244230724320000000, 0⟩)
  | .score .third => (⟨2945069083773910196122, 0⟩, ⟨2945071302184806507776, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 9135081181864404743964⟩, ⟨0, 9135074283219217210098⟩)
  | .residual .fourth => (⟨36540297818007457210098, 0⟩, ⟨36540325412588724743964, 0⟩)
  | .score .fifth => (⟨12559309699285685719874, 0⟩, ⟨12559319190151286154292, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0462_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0462 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0462_first hr
  · exact w150D6Samples0462_second hr
  · exact w150D6Samples0462_third hr
  · exact w150D6Samples0462_fourth hr
  · exact w150D6Samples0462_fifth hr

theorem w150D6Charge0462_checked :
    blockCheck w150D6Packet0462 w150D6Samples0462 MeshSide.shared 20000000 w150D6Charge0462 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0462_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0462 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0462 b :=
  blockPrices_sound w150D6Charge0462_checked w150D6Charge0462_columns hb

theorem w150D6Charge0462_peak :
    packetPeaks w150D6Packet0462 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0462_checked w150D6Charge0462_columns (by decide)

def w150D6Charge0463 : Component → Lanes × Lanes
  | .rough => (⟨5270834704425160000000, 0⟩, ⟨5270836639652280000000, 0⟩)
  | .score .first => (⟨0, 50113514543810079807792⟩, ⟨0, 50113496144258157801424⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 63250039675827360000000⟩, ⟨0, 63250016453101920000000⟩)
  | .residual .second => (⟨63250016453101920000000, 0⟩, ⟨63250039675827360000000, 0⟩)
  | .score .third => (⟨8636034436057923050572, 0⟩, ⟨8636037606843763836276, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 21083346031525456034772⟩, ⟨0, 21083338290617169557484⟩)
  | .residual .fourth => (⟨84333354743719089557484, 0⟩, ⟨84333385707352816034772, 0⟩)
  | .score .fifth => (⟨26937169480029387654764, 0⟩, ⟨26937179370216395421012, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0463_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0463 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0463_first hr
  · exact w150D6Samples0463_second hr
  · exact w150D6Samples0463_third hr
  · exact w150D6Samples0463_fourth hr
  · exact w150D6Samples0463_fifth hr

theorem w150D6Charge0463_checked :
    blockCheck w150D6Packet0463 w150D6Samples0463 MeshSide.shared 20000000 w150D6Charge0463 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0463_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0463 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0463 b :=
  blockPrices_sound w150D6Charge0463_checked w150D6Charge0463_columns hb

theorem w150D6Charge0463_peak :
    packetPeaks w150D6Packet0463 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0463_checked w150D6Charge0463_columns (by decide)

def w150D6Charge0464 : Component → Lanes × Lanes
  | .rough => (⟨378096658328940000000, 0⟩, ⟨378096927040100000000, 0⟩)
  | .score .first => (⟨0, 3644274224741713670560⟩, ⟨0, 3644271634778441674464⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4537163124481200000000⟩, ⟨0, 4537159899947280000000⟩)
  | .residual .second => (⟨4537159899947280000000, 0⟩, ⟨4537163124481200000000, 0⟩)
  | .score .third => (⟨328419378817946479002, 0⟩, ⟨328419613508613598962, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 2016516931610635765330⟩, ⟨0, 2016515498484458055702⟩)
  | .residual .fourth => (⟨6553675398431738055702, 0⟩, ⟨6553680056091835765330, 0⟩)
  | .score .fifth => (⟨2252226378457190438154, 0⟩, ⟨2252227977670023310534, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0464_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0464 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0464_first hr
  · exact w150D6Samples0464_second hr
  · exact w150D6Samples0464_third hr
  · exact w150D6Samples0464_fourth hr
  · exact w150D6Samples0464_fifth hr

theorem w150D6Charge0464_checked :
    blockCheck w150D6Packet0464 w150D6Samples0464 MeshSide.shared 20000000 w150D6Charge0464 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0464_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0464 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0464 b :=
  blockPrices_sound w150D6Charge0464_checked w150D6Charge0464_columns hb

theorem w150D6Charge0464_peak :
    packetPeaks w150D6Packet0464 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0464_checked w150D6Charge0464_columns (by decide)

def w150D6ChargePage029 : Component → Lanes × Lanes
  | .rough => (⟨3452029124427033300000000, 0⟩, ⟨3452033577202978860000000, 0⟩)
  | .score .first => (⟨0, 21084937824842123112002192⟩, ⟨0, 21084910805481989446143364⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 28568274852918350928000000⟩, ⟨0, 28568238272273480400000000⟩)
  | .residual .second => (⟨28568238272273480400000000, 0⟩, ⟨28568274852918350928000000, 0⟩)
  | .score .third => (⟨29762710741097852775066, 10525744087086530492995092⟩, ⟨29762722762719122566236, 10525730357990325204592058⟩)
  | .residual .third => (⟨10525730357990325204592058, 0⟩, ⟨10525744087086530492995092, 0⟩)
  | .score .fourth => (⟨25706014237265424028902524, 67800797972053392041082⟩, ⟨25706048192202396087799606, 67800769226566374609282⟩)
  | .residual .fourth => (⟨3485634563953093096885458, 0⟩, ⟨3485637927625094465277826, 0⟩)
  | .score .fifth => (⟨15342912274978081465424346, 0⟩, ⟨15342931983817748938010054, 0⟩)
  | .residual .fifth => (⟨8529539586408371300, 0⟩, ⟨8529552195855362672, 0⟩)

theorem w150D6ChargePage029_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page029.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage029 b := by
  have h1 := w150D6Charge0449_price hb
  have h2 := w150D6Charge0450_price hb
  have h3 := w150D6Charge0451_price hb
  have h4 := w150D6Charge0452_price hb
  have h5 := w150D6Charge0453_price hb
  have h6 := w150D6Charge0454_price hb
  have h7 := w150D6Charge0455_price hb
  have h8 := w150D6Charge0456_price hb
  have h9 := w150D6Charge0457_price hb
  have h10 := w150D6Charge0458_price hb
  have h11 := w150D6Charge0459_price hb
  have h12 := w150D6Charge0460_price hb
  have h13 := w150D6Charge0461_price hb
  have h14 := w150D6Charge0462_price hb
  have h15 := w150D6Charge0463_price hb
  have h16 := w150D6Charge0464_price hb
  simp only [w150D6Page029, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage029_peak :
    packetPeaks (w150D6Page029.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page029, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0449_peak, w150D6Charge0450_peak, w150D6Charge0451_peak, w150D6Charge0452_peak, w150D6Charge0453_peak, w150D6Charge0454_peak, w150D6Charge0455_peak, w150D6Charge0456_peak, w150D6Charge0457_peak, w150D6Charge0458_peak, w150D6Charge0459_peak, w150D6Charge0460_peak, w150D6Charge0461_peak, w150D6Charge0462_peak, w150D6Charge0463_peak, w150D6Charge0464_peak]


end Goldbach.DS7.Finite
