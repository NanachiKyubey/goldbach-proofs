import Goldbach.DoubleSieve7Data150DegreeD6Page036
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0130
import Goldbach.DoubleSieve7Data150SamplesD6Part0131

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0561 : Component → Lanes × Lanes
  | .rough => (⟨29620809879300000000, 0⟩, ⟨29620810147060000000, 0⟩)
  | .score .first => (⟨0, 289372643368689640276⟩, ⟨0, 289372640752879383780⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 355449721764720000000⟩, ⟨0, 355449718551600000000⟩)
  | .residual .second => (⟨355449718551600000000, 0⟩, ⟨355449721764720000000, 0⟩)
  | .score .third => (⟨17658419150815803630, 0⟩, ⟨17658419310440686646, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨646391942323335587340, 0⟩, ⟨646391948166454232028, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1109339155158667718850, 0⟩, ⟨1109339165186639722170, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0561_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0561 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0561_first hr
  · exact w150D6Samples0561_second hr
  · exact w150D6Samples0561_third hr
  · exact w150D6Samples0561_fourth hr
  · exact w150D6Samples0561_fifth hr

theorem w150D6Charge0561_checked :
    blockCheck w150D6Packet0561 w150D6Samples0561 MeshSide.shared 20000000 w150D6Charge0561 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0561_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0561 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0561 b :=
  blockPrices_sound w150D6Charge0561_checked w150D6Charge0561_columns hb

theorem w150D6Charge0561_peak :
    packetPeaks w150D6Packet0561 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0561_checked w150D6Charge0561_columns (by decide)

def w150D6Charge0562 : Component → Lanes × Lanes
  | .rough => (⟨13821884006260000000, 0⟩, ⟨13821884123700000000, 0⟩)
  | .score .first => (⟨0, 135029228618440720020⟩, ⟨0, 135029227471141808596⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 165862609484400000000⟩, ⟨0, 165862608075120000000⟩)
  | .residual .second => (⟨165862608075120000000, 0⟩, ⟨165862609484400000000, 0⟩)
  | .score .third => (⟨0, 459843511054144369500⟩, ⟨0, 459843507147005411100⟩)
  | .residual .third => (⟨459843507147005411100, 0⟩, ⟨459843511054144369500, 0⟩)
  | .score .fourth => (⟨221764478467644235090, 0⟩, ⟨221764480351904032050, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨510120842427427466268, 0⟩, ⟨510120846761756397660, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0562_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0562 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0562_first hr
  · exact w150D6Samples0562_second hr
  · exact w150D6Samples0562_third hr
  · exact w150D6Samples0562_fourth hr
  · exact w150D6Samples0562_fifth hr

theorem w150D6Charge0562_checked :
    blockCheck w150D6Packet0562 w150D6Samples0562 MeshSide.shared 20000000 w150D6Charge0562 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0562_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0562 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0562 b :=
  blockPrices_sound w150D6Charge0562_checked w150D6Charge0562_columns hb

theorem w150D6Charge0562_peak :
    packetPeaks w150D6Packet0562 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0562_checked w150D6Charge0562_columns (by decide)

def w150D6Charge0563 : Component → Lanes × Lanes
  | .rough => (⟨6430764010440000000, 0⟩, ⟨6430766067980000000, 0⟩)
  | .score .first => (⟨0, 51047355984901629544⟩, ⟨0, 51047349203650931232⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨23108197807104000000, 55505232869040000000⟩, ⟨23108223943168000000, 55505232681120000000⟩)
  | .residual .second => (⟨55505232681120000000, 0⟩, ⟨55505232869040000000, 0⟩)
  | .score .third => (⟨33967930570447621560, 153884719670817998700⟩, ⟨33967968989194715020, 153884719149821778600⟩)
  | .residual .third => (⟨153884719149821778600, 0⟩, ⟨153884719670817998700, 0⟩)
  | .score .fourth => (⟨105384561022898289156, 0⟩, ⟨105384596530619806502, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨266762363613749853480, 0⟩, ⟨266762472830013394860, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0563_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0563 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0563_first hr
  · exact w150D6Samples0563_second hr
  · exact w150D6Samples0563_third hr
  · exact w150D6Samples0563_fourth hr
  · exact w150D6Samples0563_fifth hr

theorem w150D6Charge0563_checked :
    blockCheck w150D6Packet0563 w150D6Samples0563 MeshSide.shared 20000000 w150D6Charge0563 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0563_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0563 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0563 b :=
  blockPrices_sound w150D6Charge0563_checked w150D6Charge0563_columns hb

theorem w150D6Charge0563_peak :
    packetPeaks w150D6Packet0563 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0563_checked w150D6Charge0563_columns (by decide)

def w150D6Charge0564 : Component → Lanes × Lanes
  | .rough => (⟨1120974582700000000, 0⟩, ⟨1120975906940000000, 0⟩)
  | .score .first => (⟨0, 3638864571827764438⟩, ⟨0, 3638860273135891790⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨433911385600000000, 209937530568000000⟩, ⟨433911912392000000, 209937488460000000⟩)
  | .residual .second => (⟨209937488460000000, 0⟩, ⟨209937530568000000, 0⟩)
  | .score .third => (⟨0, 8824716688619468394⟩, ⟨0, 8824706973316503360⟩)
  | .residual .third => (⟨8824706973316503360, 0⟩, ⟨8824716688619468394, 0⟩)
  | .score .fourth => (⟨33351203003696121600, 0⟩, ⟨33351242406390247410, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨59596515967724475600, 0⟩, ⟨59596586386472653152, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0564_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0564 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0564_first hr
  · exact w150D6Samples0564_second hr
  · exact w150D6Samples0564_third hr
  · exact w150D6Samples0564_fourth hr
  · exact w150D6Samples0564_fifth hr

theorem w150D6Charge0564_checked :
    blockCheck w150D6Packet0564 w150D6Samples0564 MeshSide.shared 20000000 w150D6Charge0564 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0564_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0564 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0564 b :=
  blockPrices_sound w150D6Charge0564_checked w150D6Charge0564_columns hb

theorem w150D6Charge0564_peak :
    packetPeaks w150D6Packet0564 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0564_checked w150D6Charge0564_columns (by decide)

def w150D6ChargePage036 : Component → Lanes × Lanes
  | .rough => (⟨50994432478700000000, 0⟩, ⟨50994436245680000000, 0⟩)
  | .score .first => (⟨0, 479088092543859754278⟩, ⟨0, 479088077700808015398⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨23542109192704000000, 577027501648728000000⟩, ⟨23542135855560000000, 577027496796300000000⟩)
  | .residual .second => (⟨577027496796300000000, 0⟩, ⟨577027501648728000000, 0⟩)
  | .score .third => (⟨51626349721263425190, 622552947413581836594⟩, ⟨51626388299635401666, 622552933270143693060⟩)
  | .residual .third => (⟨622552933270143693060, 0⟩, ⟨622552947413581836594, 0⟩)
  | .score .fourth => (⟨1006892184817574233186, 0⟩, ⟨1006892267455368317990, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1945818877167569514198, 0⟩, ⟨1945819071164882167842, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage036_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page036.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage036 b := by
  have h1 := w150D6Charge0561_price hb
  have h2 := w150D6Charge0562_price hb
  have h3 := w150D6Charge0563_price hb
  have h4 := w150D6Charge0564_price hb
  simp only [w150D6Page036, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage036_peak :
    packetPeaks (w150D6Page036.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page036, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0561_peak, w150D6Charge0562_peak, w150D6Charge0563_peak, w150D6Charge0564_peak]


end Goldbach.DS7.Finite
