import Goldbach.DoubleSieve7Data150DegreeD6Page032
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0116
import Goldbach.DoubleSieve7Data150SamplesD6Part0117
import Goldbach.DoubleSieve7Data150SamplesD6Part0118

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0497 : Component → Lanes × Lanes
  | .rough => (⟨532217782134600000000, 0⟩, ⟨532218112340460000000, 0⟩)
  | .score .first => (⟨0, 5060168230714187116344⟩, ⟨0, 5060165091217120735440⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3086865051574668000000⟩, ⟨0, 3086863136380680000000⟩)
  | .residual .second => (⟨3086863136380680000000, 0⟩, ⟨3086865051574668000000, 0⟩)
  | .score .third => (⟨626376740936067376260, 0⟩, ⟨626377129561320736326, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨5499585380858731879440, 0⟩, ⟨5499588792986964510744, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨11173972795855977490560, 0⟩, ⟨11173979728565519576256, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0497_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0497 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0497_first hr
  · exact w150D6Samples0497_second hr
  · exact w150D6Samples0497_third hr
  · exact w150D6Samples0497_fourth hr
  · exact w150D6Samples0497_fifth hr

theorem w150D6Charge0497_checked :
    blockCheck w150D6Packet0497 w150D6Samples0497 MeshSide.shared 20000000 w150D6Charge0497 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0497_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0497 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0497 b :=
  blockPrices_sound w150D6Charge0497_checked w150D6Charge0497_columns hb

theorem w150D6Charge0497_peak :
    packetPeaks w150D6Packet0497 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0497_checked w150D6Charge0497_columns (by decide)

def w150D6Charge0498 : Component → Lanes × Lanes
  | .rough => (⟨161455776867340000000, 0⟩, ⟨161455880425360000000, 0⟩)
  | .score .first => (⟨0, 1535073493079025740704⟩, ⟨0, 1535072508480811795576⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 936444106467088000000⟩, ⟨0, 936443505830572000000⟩)
  | .residual .second => (⟨936443505830572000000, 0⟩, ⟨936444106467088000000, 0⟩)
  | .score .third => (⟨227279262753365989516, 0⟩, ⟨227279408530685912464, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨570477573395650393176, 0⟩, ⟨570477939300971971104, 0⟩)
  | .residual .fourth => (⟨365965932434921606824, 0⟩, ⟨365966167166116028896, 0⟩)
  | .score .fifth => (⟨2107935623270832510720, 0⟩, ⟨2107936975304458490880, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0498_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0498 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0498_first hr
  · exact w150D6Samples0498_second hr
  · exact w150D6Samples0498_third hr
  · exact w150D6Samples0498_fourth hr
  · exact w150D6Samples0498_fifth hr

theorem w150D6Charge0498_checked :
    blockCheck w150D6Packet0498 w150D6Samples0498 MeshSide.shared 20000000 w150D6Charge0498 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0498_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0498 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0498 b :=
  blockPrices_sound w150D6Charge0498_checked w150D6Charge0498_columns hb

theorem w150D6Charge0498_peak :
    packetPeaks w150D6Packet0498 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0498_checked w150D6Charge0498_columns (by decide)

def w150D6Charge0499 : Component → Lanes × Lanes
  | .rough => (⟨1310960105234300000000, 0⟩, ⟨1310961076267200000000, 0⟩)
  | .score .first => (⟨0, 12464219905365782878080⟩, ⟨0, 12464210673079775266520⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7603574242349760000000⟩, ⟨0, 7603568610358940000000⟩)
  | .residual .second => (⟨7603568610358940000000, 0⟩, ⟨7603574242349760000000, 0⟩)
  | .score .third => (⟨2147951367853843904810, 0⟩, ⟨2147952958849204830240, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 4282468828858886113920⟩, ⟨0, 4282465656821057281480⟩)
  | .residual .fourth => (⟨11886034267179997281480, 0⟩, ⟨11886043071208646113920, 0⟩)
  | .score .fifth => (⟨6707530524735548512320, 0⟩, ⟨6707535493027711841280, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0499_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0499 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0499_first hr
  · exact w150D6Samples0499_second hr
  · exact w150D6Samples0499_third hr
  · exact w150D6Samples0499_fourth hr
  · exact w150D6Samples0499_fifth hr

theorem w150D6Charge0499_checked :
    blockCheck w150D6Packet0499 w150D6Samples0499 MeshSide.shared 20000000 w150D6Charge0499 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0499_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0499 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0499 b :=
  blockPrices_sound w150D6Charge0499_checked w150D6Charge0499_columns hb

theorem w150D6Charge0499_peak :
    packetPeaks w150D6Packet0499 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0499_checked w150D6Charge0499_columns (by decide)

def w150D6Charge0500 : Component → Lanes × Lanes
  | .rough => (⟨18728238757840000000, 0⟩, ⟨18728238883420000000, 0⟩)
  | .score .first => (⟨0, 180511486226426080352⟩, ⟨0, 180511485016027570304⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 108623785523836000000⟩, ⟨0, 108623784795472000000⟩)
  | .residual .second => (⟨108623784795472000000, 0⟩, ⟨108623785523836000000, 0⟩)
  | .score .third => (⟨19016273451463951848, 0⟩, ⟨19016273578975334574, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨168554205005276273520, 0⟩, ⟨168554206135496650260, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨396529965245067549920, 0⟩, ⟨396529967903952545960, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0500_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0500 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0500_first hr
  · exact w150D6Samples0500_second hr
  · exact w150D6Samples0500_third hr
  · exact w150D6Samples0500_fourth hr
  · exact w150D6Samples0500_fifth hr

theorem w150D6Charge0500_checked :
    blockCheck w150D6Packet0500 w150D6Samples0500 MeshSide.shared 20000000 w150D6Charge0500 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0500_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0500 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0500 b :=
  blockPrices_sound w150D6Charge0500_checked w150D6Charge0500_columns hb

theorem w150D6Charge0500_peak :
    packetPeaks w150D6Packet0500 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0500_checked w150D6Charge0500_columns (by decide)

def w150D6Charge0501 : Component → Lanes × Lanes
  | .rough => (⟨8864881532440000000, 0⟩, ⟨8864881612440000000, 0⟩)
  | .score .first => (⟨0, 85443856469575472064⟩, ⟨0, 85443855698498224064⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 51416313352152000000⟩, ⟨0, 51416312888152000000⟩)
  | .residual .second => (⟨51416312888152000000, 0⟩, ⟨51416313352152000000, 0⟩)
  | .score .third => (⟨11046963256768573560, 0⟩, ⟨11046963356460493560, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨19502765966012597320, 0⟩, ⟨19502766142012837320, 0⟩)
  | .residual .fourth => (⟨31913546922139402680, 0⟩, ⟨31913547210139162680, 0⟩)
  | .score .fifth => (⟨117313696981706391056, 0⟩, ⟨117313698040388983056, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0501_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0501 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0501_first hr
  · exact w150D6Samples0501_second hr
  · exact w150D6Samples0501_third hr
  · exact w150D6Samples0501_fourth hr
  · exact w150D6Samples0501_fifth hr

theorem w150D6Charge0501_checked :
    blockCheck w150D6Packet0501 w150D6Samples0501 MeshSide.shared 20000000 w150D6Charge0501 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0501_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0501 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0501 b :=
  blockPrices_sound w150D6Charge0501_checked w150D6Charge0501_columns hb

theorem w150D6Charge0501_peak :
    packetPeaks w150D6Packet0501 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0501_checked w150D6Charge0501_columns (by decide)

def w150D6Charge0502 : Component → Lanes × Lanes
  | .rough => (⟨56997820953860000000, 0⟩, ⟨56997823860560000000, 0⟩)
  | .score .first => (⟨0, 549371564554866756736⟩, ⟨0, 549371536538738797216⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 330587378391248000000⟩, ⟨0, 330587361532388000000⟩)
  | .residual .second => (⟨330587361532388000000, 0⟩, ⟨330587378391248000000, 0⟩)
  | .score .third => (⟨84181124826879289638, 0⟩, ⟨84181129119837712248, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 262189818765104418320⟩, ⟨0, 262189805394293138420⟩)
  | .residual .fourth => (⟨592777166926681138420, 0⟩, ⟨592777197156352418320, 0⟩)
  | .score .fifth => (⟨301759391235527175448, 0⟩, ⟨301759406624256215008, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0502_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0502 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0502_first hr
  · exact w150D6Samples0502_second hr
  · exact w150D6Samples0502_third hr
  · exact w150D6Samples0502_fourth hr
  · exact w150D6Samples0502_fifth hr

theorem w150D6Charge0502_checked :
    blockCheck w150D6Packet0502 w150D6Samples0502 MeshSide.shared 20000000 w150D6Charge0502 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0502_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0502 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0502 b :=
  blockPrices_sound w150D6Charge0502_checked w150D6Charge0502_columns hb

theorem w150D6Charge0502_peak :
    packetPeaks w150D6Packet0502 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0502_checked w150D6Charge0502_columns (by decide)

def w150D6Charge0503 : Component → Lanes × Lanes
  | .rough => (⟨71490062340000000, 0⟩, ⟨71490089320000000, 0⟩)
  | .score .first => (⟨0, 689054766651747392⟩, ⟨0, 689054506605945504⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 414642518056000000⟩, ⟨0, 414642361572000000⟩)
  | .residual .second => (⟨414642361572000000, 0⟩, ⟨414642518056000000, 0⟩)
  | .score .third => (⟨72589558051770498, 0⟩, ⟨72589585446714804, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨643410775530187020, 0⟩, ⟨643411018350267960, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1513647508534720920, 0⟩, ⟨1513648079777890160, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0503_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0503 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0503_first hr
  · exact w150D6Samples0503_second hr
  · exact w150D6Samples0503_third hr
  · exact w150D6Samples0503_fourth hr
  · exact w150D6Samples0503_fifth hr

theorem w150D6Charge0503_checked :
    blockCheck w150D6Packet0503 w150D6Samples0503 MeshSide.shared 20000000 w150D6Charge0503 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0503_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0503 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0503 b :=
  blockPrices_sound w150D6Charge0503_checked w150D6Charge0503_columns hb

theorem w150D6Charge0503_peak :
    packetPeaks w150D6Packet0503 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0503_checked w150D6Charge0503_columns (by decide)

def w150D6Charge0504 : Component → Lanes × Lanes
  | .rough => (⟨22629964421548760000000, 0⟩, ⟨22629986725061400000000, 0⟩)
  | .score .first => (⟨0, 212721970261521405257880⟩, ⟨0, 212721760608408914504792⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 271559840700736800000000⟩, ⟨0, 271559573058585120000000⟩)
  | .residual .second => (⟨271559573058585120000000, 0⟩, ⟨271559840700736800000000, 0⟩)
  | .score .third => (⟨0, 115935264073408972197960⟩, ⟨0, 115935149810698211549064⟩)
  | .residual .third => (⟨115935149810698211549064, 0⟩, ⟨115935264073408972197960, 0⟩)
  | .score .fourth => (⟨250689808003680381340568, 0⟩, ⟨250690055077126780802520, 0⟩)
  | .residual .fourth => (⟨20869765054904738659432, 0⟩, ⟨20869785623610019197480, 0⟩)
  | .score .fifth => (⟨303904404692582274587672, 0⟩, ⟨303904704212970603541080, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0504_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0504 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0504_first hr
  · exact w150D6Samples0504_second hr
  · exact w150D6Samples0504_third hr
  · exact w150D6Samples0504_fourth hr
  · exact w150D6Samples0504_fifth hr

theorem w150D6Charge0504_checked :
    blockCheck w150D6Packet0504 w150D6Samples0504 MeshSide.shared 20000000 w150D6Charge0504 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0504_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0504 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0504 b :=
  blockPrices_sound w150D6Charge0504_checked w150D6Charge0504_columns hb

theorem w150D6Charge0504_peak :
    packetPeaks w150D6Packet0504 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0504_checked w150D6Charge0504_columns (by decide)

def w150D6Charge0505 : Component → Lanes × Lanes
  | .rough => (⟨138670679840257100000000, 0⟩, ⟨138670733422999540000000, 0⟩)
  | .score .first => (⟨0, 1303505476593276052598068⟩, ⟨0, 1303504972915272069079820⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1664048801075994480000000⟩, ⟨0, 1664048158083085200000000⟩)
  | .residual .second => (⟨1664048158083085200000000, 0⟩, ⟨1664048801075994480000000, 0⟩)
  | .score .third => (⟨0, 684287346829655305474892⟩, ⟨0, 684287082419193522750580⟩)
  | .residual .third => (⟨684287082419193522750580, 0⟩, ⟨684287346829655305474892, 0⟩)
  | .score .fourth => (⟨637885681947902021028400, 0⟩, ⟨637885928428731575998160, 0⟩)
  | .residual .fourth => (⟨1026162476135183178971600, 0⟩, ⟨1026162872647262904001840, 0⟩)
  | .score .fifth => (⟨777214714707768725636360, 0⟩, ⟨777215015025730148614264, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0505_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0505 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0505_first hr
  · exact w150D6Samples0505_second hr
  · exact w150D6Samples0505_third hr
  · exact w150D6Samples0505_fourth hr
  · exact w150D6Samples0505_fifth hr

theorem w150D6Charge0505_checked :
    blockCheck w150D6Packet0505 w150D6Samples0505 MeshSide.shared 20000000 w150D6Charge0505 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0505_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0505 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0505 b :=
  blockPrices_sound w150D6Charge0505_checked w150D6Charge0505_columns hb

theorem w150D6Charge0505_peak :
    packetPeaks w150D6Packet0505 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0505_checked w150D6Charge0505_columns (by decide)

def w150D6Charge0506 : Component → Lanes × Lanes
  | .rough => (⟨1116254569977180000000, 0⟩, ⟨1116255679871640000000, 0⟩)
  | .score .first => (⟨0, 10492808079067271460888⟩, ⟨0, 10492797646054685904156⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 13395068158459680000000⟩, ⟨0, 13395054839726160000000⟩)
  | .residual .second => (⟨13395054839726160000000, 0⟩, ⟨13395068158459680000000, 0⟩)
  | .score .third => (⟨0, 5929040042632450340520⟩, ⟨0, 5929034147380300588740⟩)
  | .residual .third => (⟨5929034147380300588740, 0⟩, ⟨5929040042632450340520, 0⟩)
  | .score .fourth => (⟨19596473632006754129928, 0⟩, ⟨19596493116825096369744, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨23724687992530883535504, 0⟩, ⟨23724711582042162021792, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0506_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0506 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0506_first hr
  · exact w150D6Samples0506_second hr
  · exact w150D6Samples0506_third hr
  · exact w150D6Samples0506_fourth hr
  · exact w150D6Samples0506_fifth hr

theorem w150D6Charge0506_checked :
    blockCheck w150D6Packet0506 w150D6Samples0506 MeshSide.shared 20000000 w150D6Charge0506 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0506_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0506 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0506 b :=
  blockPrices_sound w150D6Charge0506_checked w150D6Charge0506_columns hb

theorem w150D6Charge0506_peak :
    packetPeaks w150D6Packet0506 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0506_checked w150D6Charge0506_columns (by decide)

def w150D6Charge0507 : Component → Lanes × Lanes
  | .rough => (⟨1064938576294120000000, 0⟩, ⟨1064939182678420000000, 0⟩)
  | .score .first => (⟨0, 9985857188403045351024⟩, ⟨0, 9985851502381609028064⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 12779270192141040000000⟩, ⟨0, 12779262915529440000000⟩)
  | .residual .second => (⟨12779262915529440000000, 0⟩, ⟨12779270192141040000000, 0⟩)
  | .score .third => (⟨0, 4915108695896888473222⟩, ⟨0, 4915105897197399842092⟩)
  | .residual .third => (⟨4915105897197399842092, 0⟩, ⟨4915108695896888473222, 0⟩)
  | .score .fourth => (⟨11158194032812441983016, 0⟩, ⟨11158200386374824328756, 0⟩)
  | .residual .fourth => (⟨1621068882716998016984, 0⟩, ⟨1621069805766215671244, 0⟩)
  | .score .fifth => (⟨13826756945993001279104, 0⟩, ⟨13826764819055841337664, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0507_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0507 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0507_first hr
  · exact w150D6Samples0507_second hr
  · exact w150D6Samples0507_third hr
  · exact w150D6Samples0507_fourth hr
  · exact w150D6Samples0507_fifth hr

theorem w150D6Charge0507_checked :
    blockCheck w150D6Packet0507 w150D6Samples0507 MeshSide.shared 20000000 w150D6Charge0507 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0507_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0507 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0507 b :=
  blockPrices_sound w150D6Charge0507_checked w150D6Charge0507_columns hb

theorem w150D6Charge0507_peak :
    packetPeaks w150D6Packet0507 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0507_checked w150D6Charge0507_columns (by decide)

def w150D6Charge0508 : Component → Lanes × Lanes
  | .rough => (⟨27536486141967940000000, 0⟩, ⟨27536503370981100000000, 0⟩)
  | .score .first => (⟨0, 258207787452244367275920⟩, ⟨0, 258207625897042238113968⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 330438040451773200000000⟩, ⟨0, 330437833703615280000000⟩)
  | .residual .second => (⟨330437833703615280000000, 0⟩, ⟨330438040451773200000000, 0⟩)
  | .score .third => (⟨0, 121902104026838933570250⟩, ⟨0, 121902027755246777704350⟩)
  | .residual .third => (⟨121902027755246777704350, 0⟩, ⟨121902104026838933570250, 0⟩)
  | .score .fourth => (⟨110146054713816327871760, 0⟩, ⟨110146123629937883924400, 0⟩)
  | .residual .fourth => (⟨220291778989798952128240, 0⟩, ⟨220291916821835316075600, 0⟩)
  | .score .fifth => (⟨142062896374223361140084, 0⟩, ⟨142062985260056454014460, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0508_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0508 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0508_first hr
  · exact w150D6Samples0508_second hr
  · exact w150D6Samples0508_third hr
  · exact w150D6Samples0508_fourth hr
  · exact w150D6Samples0508_fifth hr

theorem w150D6Charge0508_checked :
    blockCheck w150D6Packet0508 w150D6Samples0508 MeshSide.shared 20000000 w150D6Charge0508 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0508_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0508 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0508 b :=
  blockPrices_sound w150D6Charge0508_checked w150D6Charge0508_columns hb

theorem w150D6Charge0508_peak :
    packetPeaks w150D6Packet0508 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0508_checked w150D6Charge0508_columns (by decide)

def w150D6Charge0509 : Component → Lanes × Lanes
  | .rough => (⟨30381039338700000000, 0⟩, ⟨30381039894740000000, 0⟩)
  | .score .first => (⟨0, 284880799353272642928⟩, ⟨0, 284880794139326042640⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 364572478736880000000⟩, ⟨0, 364572472064400000000⟩)
  | .residual .second => (⟨364572472064400000000, 0⟩, ⟨364572478736880000000, 0⟩)
  | .score .third => (⟨0, 145945979765074675318⟩, ⟨0, 145945977093941532090⟩)
  | .residual .third => (⟨145945977093941532090, 0⟩, ⟨145945979765074675318, 0⟩)
  | .score .fourth => (⟨515127523217272436520, 0⟩, ⟨515127532645241796504, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨632173521449755924260, 0⟩, ⟨632173533019925099452, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0509_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0509 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0509_first hr
  · exact w150D6Samples0509_second hr
  · exact w150D6Samples0509_third hr
  · exact w150D6Samples0509_fourth hr
  · exact w150D6Samples0509_fifth hr

theorem w150D6Charge0509_checked :
    blockCheck w150D6Packet0509 w150D6Samples0509 MeshSide.shared 20000000 w150D6Charge0509 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0509_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0509 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0509 b :=
  blockPrices_sound w150D6Charge0509_checked w150D6Charge0509_columns hb

theorem w150D6Charge0509_peak :
    packetPeaks w150D6Packet0509 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0509_checked w150D6Charge0509_columns (by decide)

def w150D6Charge0510 : Component → Lanes × Lanes
  | .rough => (⟨529123510010700000000, 0⟩, ⟨529123539875200000000, 0⟩)
  | .score .first => (⟨0, 5030745975226695489280⟩, ⟨0, 5030745691284096351480⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6349482478502400000000⟩, ⟨0, 6349482120128400000000⟩)
  | .residual .second => (⟨6349482120128400000000, 0⟩, ⟨6349482478502400000000, 0⟩)
  | .score .third => (⟨0, 6251800505594853440320⟩, ⟨0, 6251800152734165663370⟩)
  | .residual .third => (⟨6251800152734165663370, 0⟩, ⟨6251800505594853440320, 0⟩)
  | .score .fourth => (⟨8701144257597839597880, 0⟩, ⟨8701144748703068839680, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨11095871281335891059130, 0⟩, ⟨11095871907602994319680, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0510_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0510 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0510_first hr
  · exact w150D6Samples0510_second hr
  · exact w150D6Samples0510_third hr
  · exact w150D6Samples0510_fourth hr
  · exact w150D6Samples0510_fifth hr

theorem w150D6Charge0510_checked :
    blockCheck w150D6Packet0510 w150D6Samples0510 MeshSide.shared 20000000 w150D6Charge0510 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0510_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0510 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0510 b :=
  blockPrices_sound w150D6Charge0510_checked w150D6Charge0510_columns hb

theorem w150D6Charge0510_peak :
    packetPeaks w150D6Packet0510 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0510_checked w150D6Charge0510_columns (by decide)

def w150D6Charge0511 : Component → Lanes × Lanes
  | .rough => (⟨3104387317948780000000, 0⟩, ⟨3104388571309720000000, 0⟩)
  | .score .first => (⟨0, 29515584043642568129008⟩, ⟨0, 29515572127067270990392⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 37252662855716640000000⟩, ⟨0, 37252647815385360000000⟩)
  | .residual .second => (⟨37252647815385360000000, 0⟩, ⟨37252662855716640000000, 0⟩)
  | .score .third => (⟨0, 14423480727015797448676⟩, ⟨0, 14423474903702463171874⟩)
  | .residual .third => (⟨14423474903702463171874, 0⟩, ⟨14423480727015797448676, 0⟩)
  | .score .fourth => (⟨29526185095991142484578, 0⟩, ⟨29526197016851304668772, 0⟩)
  | .residual .fourth => (⟨7726462719394217515422, 0⟩, ⟨7726465838865335331228, 0⟩)
  | .score .fifth => (⟨40614399396908974887852, 0⟩, ⟨40614415794509078241048, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0511_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0511 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0511_first hr
  · exact w150D6Samples0511_second hr
  · exact w150D6Samples0511_third hr
  · exact w150D6Samples0511_fourth hr
  · exact w150D6Samples0511_fifth hr

theorem w150D6Charge0511_checked :
    blockCheck w150D6Packet0511 w150D6Samples0511 MeshSide.shared 20000000 w150D6Charge0511 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0511_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0511 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0511 b :=
  blockPrices_sound w150D6Charge0511_checked w150D6Charge0511_columns hb

theorem w150D6Charge0511_peak :
    packetPeaks w150D6Packet0511 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0511_checked w150D6Charge0511_columns (by decide)

def w150D6Charge0512 : Component → Lanes × Lanes
  | .rough => (⟨2255176722338660000000, 0⟩, ⟨2255177649405040000000, 0⟩)
  | .score .first => (⟨0, 21441544418608760949856⟩, ⟨0, 21441535604343077262824⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 27062131792860480000000⟩, ⟨0, 27062120668063920000000⟩)
  | .residual .second => (⟨27062120668063920000000, 0⟩, ⟨27062131792860480000000, 0⟩)
  | .score .third => (⟨0, 10052897965666603771368⟩, ⟨0, 10052893833085860964422⟩)
  | .residual .third => (⟨10052893833085860964422, 0⟩, ⟨10052897965666603771368, 0⟩)
  | .score .fourth => (⟨6840711669961600610018, 0⟩, ⟨6840714482066630639992, 0⟩)
  | .residual .fourth => (⟨20221408998102319389982, 0⟩, ⟨20221417310793849360008, 0⟩)
  | .score .fifth => (⟨11858537384171538745848, 0⟩, ⟨11858542259022904468512, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0512_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0512 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0512_first hr
  · exact w150D6Samples0512_second hr
  · exact w150D6Samples0512_third hr
  · exact w150D6Samples0512_fourth hr
  · exact w150D6Samples0512_fifth hr

theorem w150D6Charge0512_checked :
    blockCheck w150D6Packet0512 w150D6Samples0512 MeshSide.shared 20000000 w150D6Charge0512 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0512_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0512 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0512 b :=
  blockPrices_sound w150D6Charge0512_checked w150D6Charge0512_columns hb

theorem w150D6Charge0512_peak :
    packetPeaks w150D6Packet0512 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0512_checked w150D6Charge0512_columns (by decide)

def w150D6ChargePage032 : Component → Lanes × Lanes
  | .rough => (⟨199026688235224660000000, 0⟩, ⟨199026786685555560000000, 0⟩)
  | .score .first => (⟨0, 1871062132402519954946524⟩, ⟨0, 1871061206990530865612760⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2375367795705098408000000⟩, ⟨0, 2375366623030331056000000⟩)
  | .residual .second => (⟨2375366623030331056000000, 0⟩, ⟨2375367795705098408000000, 0⟩)
  | .score .third => (⟨3115924322636440856130, 963842988846474879392526⟩, ⟨3115926452581931734216, 963842514896332643766582⟩)
  | .residual .third => (⟨963842514896332643766582, 0⟩, ⟨963842988846474879392526, 0⟩)
  | .score .fourth => (⟨1081318144212986982813144, 4544658647623990532240⟩, ⟨1081318751534846203605916, 4544655462215350419900⟩)
  | .residual .fourth => (⟨1309769651693564144111064, 0⟩, ⟨1309770228030874893361216, 0⟩)
  | .score .fifth => (⟨1345740997941797601146758, 0⟩, ⟨1345741753311556177200552, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage032_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page032.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage032 b := by
  have h1 := w150D6Charge0497_price hb
  have h2 := w150D6Charge0498_price hb
  have h3 := w150D6Charge0499_price hb
  have h4 := w150D6Charge0500_price hb
  have h5 := w150D6Charge0501_price hb
  have h6 := w150D6Charge0502_price hb
  have h7 := w150D6Charge0503_price hb
  have h8 := w150D6Charge0504_price hb
  have h9 := w150D6Charge0505_price hb
  have h10 := w150D6Charge0506_price hb
  have h11 := w150D6Charge0507_price hb
  have h12 := w150D6Charge0508_price hb
  have h13 := w150D6Charge0509_price hb
  have h14 := w150D6Charge0510_price hb
  have h15 := w150D6Charge0511_price hb
  have h16 := w150D6Charge0512_price hb
  simp only [w150D6Page032, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage032_peak :
    packetPeaks (w150D6Page032.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page032, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0497_peak, w150D6Charge0498_peak, w150D6Charge0499_peak, w150D6Charge0500_peak, w150D6Charge0501_peak, w150D6Charge0502_peak, w150D6Charge0503_peak, w150D6Charge0504_peak, w150D6Charge0505_peak, w150D6Charge0506_peak, w150D6Charge0507_peak, w150D6Charge0508_peak, w150D6Charge0509_peak, w150D6Charge0510_peak, w150D6Charge0511_peak, w150D6Charge0512_peak]


end Goldbach.DS7.Finite
