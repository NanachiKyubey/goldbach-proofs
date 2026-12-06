import Goldbach.DoubleSieve7Data150DegreeD6Page033
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0119
import Goldbach.DoubleSieve7Data150SamplesD6Part0120
import Goldbach.DoubleSieve7Data150SamplesD6Part0121
import Goldbach.DoubleSieve7Data150SamplesD6Part0122

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0513 : Component → Lanes × Lanes
  | .rough => (⟨41884628787000000000, 0⟩, ⟨41884629064600000000, 0⟩)
  | .score .first => (⟨0, 399725947405823498464⟩, ⟨0, 399725944763576055432⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 502615548775200000000⟩, ⟨0, 502615545444000000000⟩)
  | .residual .second => (⟨502615545444000000000, 0⟩, ⟨502615548775200000000, 0⟩)
  | .score .third => (⟨0, 282901862314924967588⟩, ⟨0, 282901860816757638564⟩)
  | .residual .third => (⟨282901860816757638564, 0⟩, ⟨282901862314924967588, 0⟩)
  | .score .fourth => (⟨663827618967865968348, 0⟩, ⟨663827623395005302076, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨877559730013699686906, 0⟩, ⟨877559735821215068292, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0513_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0513 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0513_first hr
  · exact w150D6Samples0513_second hr
  · exact w150D6Samples0513_third hr
  · exact w150D6Samples0513_fourth hr
  · exact w150D6Samples0513_fifth hr

theorem w150D6Charge0513_checked :
    blockCheck w150D6Packet0513 w150D6Samples0513 MeshSide.shared 20000000 w150D6Charge0513 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0513_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0513 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0513 b :=
  blockPrices_sound w150D6Charge0513_checked w150D6Charge0513_columns hb

theorem w150D6Charge0513_peak :
    packetPeaks w150D6Packet0513 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0513_checked w150D6Charge0513_columns (by decide)

def w150D6Charge0514 : Component → Lanes × Lanes
  | .rough => (⟨51651468218080000000, 0⟩, ⟨51651468562040000000, 0⟩)
  | .score .first => (⟨0, 497840902924704005824⟩, ⟨0, 497840899609457378048⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 619817622744480000000⟩, ⟨0, 619817618616960000000⟩)
  | .residual .second => (⟨619817618616960000000, 0⟩, ⟨619817622744480000000, 0⟩)
  | .score .third => (⟨0, 241570173733190332100⟩, ⟨0, 241570172124514349200⟩)
  | .residual .third => (⟨241570172124514349200, 0⟩, ⟨241570173733190332100, 0⟩)
  | .score .fourth => (⟨441333304973624507072, 0⟩, ⟨441333307912572978736, 0⟩)
  | .residual .fourth => (⟨178484313643335492928, 0⟩, ⟨178484314831907021264, 0⟩)
  | .score .fifth => (⟨680879343866168271808, 0⟩, ⟨680879348400313518704, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0514_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0514 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0514_first hr
  · exact w150D6Samples0514_second hr
  · exact w150D6Samples0514_third hr
  · exact w150D6Samples0514_fourth hr
  · exact w150D6Samples0514_fifth hr

theorem w150D6Charge0514_checked :
    blockCheck w150D6Packet0514 w150D6Samples0514 MeshSide.shared 20000000 w150D6Charge0514 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0514_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0514 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0514 b :=
  blockPrices_sound w150D6Charge0514_checked w150D6Charge0514_columns hb

theorem w150D6Charge0514_peak :
    packetPeaks w150D6Packet0514 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0514_checked w150D6Charge0514_columns (by decide)

def w150D6Charge0515 : Component → Lanes × Lanes
  | .rough => (⟨55111828264920000000, 0⟩, ⟨55111829772860000000, 0⟩)
  | .score .first => (⟨0, 531193475418766923616⟩, ⟨0, 531193460884539106752⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 661341957274320000000⟩, ⟨0, 661341939179040000000⟩)
  | .residual .second => (⟨661341939179040000000, 0⟩, ⟨661341957274320000000, 0⟩)
  | .score .third => (⟨0, 247367568622086855474⟩, ⟨0, 247367561853749586228⟩)
  | .residual .third => (⟨247367561853749586228, 0⟩, ⟨247367568622086855474, 0⟩)
  | .score .fourth => (⟨113897995187359175352, 0⟩, ⟨113897998303774439916, 0⟩)
  | .residual .fourth => (⟨547443943991680824648, 0⟩, ⟨547443958970545560084, 0⟩)
  | .score .fifth => (⟨295269721368063843240, 0⟩, ⟨295269729447074060420, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0515_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0515 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0515_first hr
  · exact w150D6Samples0515_second hr
  · exact w150D6Samples0515_third hr
  · exact w150D6Samples0515_fourth hr
  · exact w150D6Samples0515_fifth hr

theorem w150D6Charge0515_checked :
    blockCheck w150D6Packet0515 w150D6Samples0515 MeshSide.shared 20000000 w150D6Charge0515 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0515_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0515 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0515 b :=
  blockPrices_sound w150D6Charge0515_checked w150D6Charge0515_columns hb

theorem w150D6Charge0515_peak :
    packetPeaks w150D6Packet0515 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0515_checked w150D6Charge0515_columns (by decide)

def w150D6Charge0516 : Component → Lanes × Lanes
  | .rough => (⟨30295565127860000000, 0⟩, ⟨30295565524860000000, 0⟩)
  | .score .first => (⟨0, 292002766143909054816⟩, ⟨0, 292002762317438211616⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 363546786298320000000⟩, ⟨0, 363546781534320000000⟩)
  | .residual .second => (⟨363546781534320000000, 0⟩, ⟨363546786298320000000, 0⟩)
  | .score .third => (⟨0, 147399714282989623026⟩, ⟨0, 147399712351430150326⟩)
  | .residual .third => (⟨147399712351430150326, 0⟩, ⟨147399714282989623026, 0⟩)
  | .score .fourth => (⟨455106832207544841932, 0⟩, ⟨455106838171368643332, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨636410702306353267652, 0⟩, ⟨636410710646024363052, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0516_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0516 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0516_first hr
  · exact w150D6Samples0516_second hr
  · exact w150D6Samples0516_third hr
  · exact w150D6Samples0516_fourth hr
  · exact w150D6Samples0516_fifth hr

theorem w150D6Charge0516_checked :
    blockCheck w150D6Packet0516 w150D6Samples0516 MeshSide.shared 20000000 w150D6Charge0516 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0516_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0516 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0516 b :=
  blockPrices_sound w150D6Charge0516_checked w150D6Charge0516_columns hb

theorem w150D6Charge0516_peak :
    packetPeaks w150D6Packet0516 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0516_checked w150D6Charge0516_columns (by decide)

def w150D6Charge0517 : Component → Lanes × Lanes
  | .rough => (⟨7557436411739400000000, 0⟩, ⟨7557439867846380000000, 0⟩)
  | .score .first => (⟨0, 71039966499003416954796⟩, ⟨0, 71039934011583289305480⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 90689278414156560000000⟩, ⟨0, 90689236940872800000000⟩)
  | .residual .second => (⟨90689236940872800000000, 0⟩, ⟨90689278414156560000000, 0⟩)
  | .score .third => (⟨0, 38717383397302181358522⟩, ⟨0, 38717365691383067656860⟩)
  | .residual .third => (⟨38717365691383067656860, 0⟩, ⟨38717383397302181358522, 0⟩)
  | .score .fourth => (⟨80864591522177174044260, 0⟩, ⟨80864628502531882754502, 0⟩)
  | .residual .fourth => (⟨9824645418695625955740, 0⟩, ⟨9824649911624677245498, 0⟩)
  | .score .fifth => (⟨97471204802403620166000, 0⟩, ⟨97471249377163222948200, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0517_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0517 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0517_first hr
  · exact w150D6Samples0517_second hr
  · exact w150D6Samples0517_third hr
  · exact w150D6Samples0517_fourth hr
  · exact w150D6Samples0517_fifth hr

theorem w150D6Charge0517_checked :
    blockCheck w150D6Packet0517 w150D6Samples0517 MeshSide.shared 20000000 w150D6Charge0517 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0517_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0517 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0517 b :=
  blockPrices_sound w150D6Charge0517_checked w150D6Charge0517_columns hb

theorem w150D6Charge0517_peak :
    packetPeaks w150D6Packet0517 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0517_checked w150D6Charge0517_columns (by decide)

def w150D6Charge0518 : Component → Lanes × Lanes
  | .rough => (⟨19328450047737180000000, 0⟩, ⟨19328451675411400000000, 0⟩)
  | .score .first => (⟨0, 181687526928364196727880⟩, ⟨0, 181687511628219692496156⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 231941420104936800000000⟩, ⟨0, 231941400572846160000000⟩)
  | .residual .second => (⟨231941400572846160000000, 0⟩, ⟨231941420104936800000000, 0⟩)
  | .score .third => (⟨0, 98723878502834116628080⟩, ⟨0, 98723870189167060621896⟩)
  | .residual .third => (⟨98723870189167060621896, 0⟩, ⟨98723878502834116628080, 0⟩)
  | .score .fourth => (⟨75381011238680140437822, 0⟩, ⟨75381017586614318693060, 0⟩)
  | .residual .fourth => (⟨156560389334166019562178, 0⟩, ⟨156560402518322481306940, 0⟩)
  | .score .fifth => (⟨101395624443660728049834, 0⟩, ⟨101395632982319726579820, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0518_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0518 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0518_first hr
  · exact w150D6Samples0518_second hr
  · exact w150D6Samples0518_third hr
  · exact w150D6Samples0518_fourth hr
  · exact w150D6Samples0518_fifth hr

theorem w150D6Charge0518_checked :
    blockCheck w150D6Packet0518 w150D6Samples0518 MeshSide.shared 20000000 w150D6Charge0518 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0518_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0518 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0518 b :=
  blockPrices_sound w150D6Charge0518_checked w150D6Charge0518_columns hb

theorem w150D6Charge0518_peak :
    packetPeaks w150D6Packet0518 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0518_checked w150D6Charge0518_columns (by decide)

def w150D6Charge0519 : Component → Lanes × Lanes
  | .rough => (⟨1173225251021160000000, 0⟩, ⟨1173225670368720000000, 0⟩)
  | .score .first => (⟨0, 11028326229013783548624⟩, ⟨0, 11028322287144958288872⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 14078708044424640000000⟩, ⟨0, 14078703012253920000000⟩)
  | .residual .second => (⟨14078703012253920000000, 0⟩, ⟨14078708044424640000000, 0⟩)
  | .score .third => (⟨0, 6028580921452277404752⟩, ⟨0, 6028578766648846553256⟩)
  | .residual .third => (⟨6028578766648846553256, 0⟩, ⟨6028580921452277404752, 0⟩)
  | .score .fourth => (⟨20531445295223527961364, 0⟩, ⟨20531452633807044069288, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨24108434040379592444292, 0⟩, ⟨24108442657491252336264, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0519_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0519 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0519_first hr
  · exact w150D6Samples0519_second hr
  · exact w150D6Samples0519_third hr
  · exact w150D6Samples0519_fourth hr
  · exact w150D6Samples0519_fifth hr

theorem w150D6Charge0519_checked :
    blockCheck w150D6Packet0519 w150D6Samples0519 MeshSide.shared 20000000 w150D6Charge0519 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0519_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0519 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0519 b :=
  blockPrices_sound w150D6Charge0519_checked w150D6Charge0519_columns hb

theorem w150D6Charge0519_peak :
    packetPeaks w150D6Packet0519 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0519_checked w150D6Charge0519_columns (by decide)

def w150D6Charge0520 : Component → Lanes × Lanes
  | .rough => (⟨33752903382440000000, 0⟩, ⟨33752904605980000000, 0⟩)
  | .score .first => (⟨0, 317277445058411345116⟩, ⟨0, 317277433557130206248⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 405034855271760000000⟩, ⟨0, 405034840589280000000⟩)
  | .residual .second => (⟨405034840589280000000, 0⟩, ⟨405034855271760000000, 0⟩)
  | .score .third => (⟨0, 173957451282306010774⟩, ⟨0, 173957444976362791172⟩)
  | .residual .third => (⟨173957444976362791172, 0⟩, ⟨173957451282306010774, 0⟩)
  | .score .fourth => (⟨820195650076711809076, 0⟩, ⟨820195679808737357342, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨951842588556341586456, 0⟩, ⟨951842623060557938052, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0520_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0520 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0520_first hr
  · exact w150D6Samples0520_second hr
  · exact w150D6Samples0520_third hr
  · exact w150D6Samples0520_fourth hr
  · exact w150D6Samples0520_fifth hr

theorem w150D6Charge0520_checked :
    blockCheck w150D6Packet0520 w150D6Samples0520 MeshSide.shared 20000000 w150D6Charge0520 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0520_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0520 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0520 b :=
  blockPrices_sound w150D6Charge0520_checked w150D6Charge0520_columns hb

theorem w150D6Charge0520_peak :
    packetPeaks w150D6Packet0520 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0520_checked w150D6Charge0520_columns (by decide)

def w150D6Charge0521 : Component → Lanes × Lanes
  | .rough => (⟨10221794695502280000000, 0⟩, ⟨10221806065062180000000, 0⟩)
  | .score .first => (⟨0, 96085019943169965261156⟩, ⟨0, 96084913069259153109576⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 122661672780746160000000⟩, ⟨0, 122661536346027360000000⟩)
  | .residual .second => (⟨122661536346027360000000, 0⟩, ⟨122661672780746160000000, 0⟩)
  | .score .third => (⟨0, 125059906786647409634292⟩, ⟨0, 125059767684409287632232⟩)
  | .residual .third => (⟨125059767684409287632232, 0⟩, ⟨125059906786647409634292, 0⟩)
  | .score .fourth => (⟨114597721970742861143568, 0⟩, ⟨114597849436193221168008, 0⟩)
  | .residual .fourth => (⟨8063814375284498856432, 0⟩, ⟨8063823344552938831992, 0⟩)
  | .score .fifth => (⟨134711009398854308218788, 0⟩, ⟨134711159236034194414578, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0521_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0521 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0521_first hr
  · exact w150D6Samples0521_second hr
  · exact w150D6Samples0521_third hr
  · exact w150D6Samples0521_fourth hr
  · exact w150D6Samples0521_fifth hr

theorem w150D6Charge0521_checked :
    blockCheck w150D6Packet0521 w150D6Samples0521 MeshSide.shared 20000000 w150D6Charge0521 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0521_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0521 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0521 b :=
  blockPrices_sound w150D6Charge0521_checked w150D6Charge0521_columns hb

theorem w150D6Charge0521_peak :
    packetPeaks w150D6Packet0521 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0521_checked w150D6Charge0521_columns (by decide)

def w150D6Charge0522 : Component → Lanes × Lanes
  | .rough => (⟨1285109464753133160000000, 0⟩, ⟨1285113225344512060000000, 0⟩)
  | .score .first => (⟨0, 12080069715713959810950652⟩, ⟨0, 12080034366139203667159272⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 15421358704134144720000000⟩, ⟨0, 15421313577037597920000000⟩)
  | .residual .second => (⟨15421313577037597920000000, 0⟩, ⟨15421358704134144720000000, 0⟩)
  | .score .third => (⟨0, 6563968066173230474167378⟩, ⟨0, 6563948858214558654739308⟩)
  | .residual .third => (⟨6563948858214558654739308, 0⟩, ⟨6563968066173230474167378, 0⟩)
  | .score .fourth => (⟨5911509320857003925099220, 0⟩, ⟨5911526619594269526304270, 0⟩)
  | .residual .fourth => (⟨9509804256180593994900780, 0⟩, ⟨9509832084539875193695730, 0⟩)
  | .score .fifth => (⟨6947538997662631291341336, 0⟩, ⟨6947559328113830793286276, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0522_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0522 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0522_first hr
  · exact w150D6Samples0522_second hr
  · exact w150D6Samples0522_third hr
  · exact w150D6Samples0522_fourth hr
  · exact w150D6Samples0522_fifth hr

theorem w150D6Charge0522_checked :
    blockCheck w150D6Packet0522 w150D6Samples0522 MeshSide.shared 20000000 w150D6Charge0522 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0522_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0522 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0522 b :=
  blockPrices_sound w150D6Charge0522_checked w150D6Charge0522_columns hb

theorem w150D6Charge0522_peak :
    packetPeaks w150D6Packet0522 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0522_checked w150D6Charge0522_columns (by decide)

def w150D6Charge0523 : Component → Lanes × Lanes
  | .rough => (⟨556437051749100000000, 0⟩, ⟨556437431849940000000, 0⟩)
  | .score .first => (⟨0, 5224226843167751894208⟩, ⟨0, 5224223270756588649720⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6677249182199280000000⟩, ⟨0, 6677244620989200000000⟩)
  | .residual .second => (⟨6677244620989200000000, 0⟩, ⟨6677249182199280000000, 0⟩)
  | .score .third => (⟨0, 8693427878206874757342⟩, ⟨0, 8693420696964950247450⟩)
  | .residual .third => (⟨8693420696964950247450, 0⟩, ⟨8693427878206874757342, 0⟩)
  | .score .fourth => (⟨6135932243663507430870, 0⟩, ⟨6135938694172707586242, 0⟩)
  | .residual .fourth => (⟨2194743299573824834950, 0⟩, ⟨2194743487489854231222, 0⟩)
  | .score .fifth => (⟨9423779834250294059760, 0⟩, ⟨9423787606593892925568, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0523_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0523 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0523_first hr
  · exact w150D6Samples0523_second hr
  · exact w150D6Samples0523_third hr
  · exact w150D6Samples0523_fourth hr
  · exact w150D6Samples0523_fifth hr

theorem w150D6Charge0523_checked :
    blockCheck w150D6Packet0523 w150D6Samples0523 MeshSide.shared 20000000 w150D6Charge0523 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0523_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0523 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0523 b :=
  blockPrices_sound w150D6Charge0523_checked w150D6Charge0523_columns hb

theorem w150D6Charge0523_peak :
    packetPeaks w150D6Packet0523 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0523_checked w150D6Charge0523_columns (by decide)

def w150D6Charge0524 : Component → Lanes × Lanes
  | .rough => (⟨17323223675288100000000, 0⟩, ⟨17323237669186700000000, 0⟩)
  | .score .first => (⟨0, 162438738492261369108240⟩, ⟨0, 162438607272492952726320⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 207878852030240400000000⟩, ⟨0, 207878684103457200000000⟩)
  | .residual .second => (⟨207878684103457200000000, 0⟩, ⟨207878852030240400000000, 0⟩)
  | .score .third => (⟨0, 79686962571209496746800⟩, ⟨0, 79686898199219961152400⟩)
  | .residual .third => (⟨79686898199219961152400, 0⟩, ⟨79686962571209496746800, 0⟩)
  | .score .fourth => (⟨0, 46195223074036277632740⟩, ⟨0, 46195185757035850379820⟩)
  | .residual .fourth => (⟨254073869860493050379820, 0⟩, ⟨254074075104276677632740, 0⟩)
  | .score .fifth => (⟨86231877149066037240330, 0⟩, ⟨86231946808164570563310, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0524_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0524 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0524_first hr
  · exact w150D6Samples0524_second hr
  · exact w150D6Samples0524_third hr
  · exact w150D6Samples0524_fourth hr
  · exact w150D6Samples0524_fifth hr

theorem w150D6Charge0524_checked :
    blockCheck w150D6Packet0524 w150D6Samples0524 MeshSide.shared 20000000 w150D6Charge0524 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0524_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0524 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0524 b :=
  blockPrices_sound w150D6Charge0524_checked w150D6Charge0524_columns hb

theorem w150D6Charge0524_peak :
    packetPeaks w150D6Packet0524 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0524_checked w150D6Charge0524_columns (by decide)

def w150D6Charge0525 : Component → Lanes × Lanes
  | .rough => (⟨276492401263740000000, 0⟩, ⟨276492428001240000000, 0⟩)
  | .score .first => (⟨0, 2628202071857700491008⟩, ⟨0, 2628201817647877995488⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3317909136014880000000⟩, ⟨0, 3317908815164880000000⟩)
  | .residual .second => (⟨3317908815164880000000, 0⟩, ⟨3317909136014880000000, 0⟩)
  | .score .third => (⟨0, 5185759451348824374248⟩, ⟨0, 5185758949916064651748⟩)
  | .residual .third => (⟨5185758949916064651748, 0⟩, ⟨5185759451348824374248, 0⟩)
  | .score .fourth => (⟨2755407941390803394400, 0⟩, ⟨2755408207587728894400, 0⟩)
  | .residual .fourth => (⟨562500873774076605600, 0⟩, ⟨562500928427151105600, 0⟩)
  | .score .fifth => (⟨5680135499023048344282, 0⟩, ⟨5680136048315176876932, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0525_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0525 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0525_first hr
  · exact w150D6Samples0525_second hr
  · exact w150D6Samples0525_third hr
  · exact w150D6Samples0525_fourth hr
  · exact w150D6Samples0525_fifth hr

theorem w150D6Charge0525_checked :
    blockCheck w150D6Packet0525 w150D6Samples0525 MeshSide.shared 20000000 w150D6Charge0525 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0525_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0525 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0525 b :=
  blockPrices_sound w150D6Charge0525_checked w150D6Charge0525_columns hb

theorem w150D6Charge0525_peak :
    packetPeaks w150D6Packet0525 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0525_checked w150D6Charge0525_columns (by decide)

def w150D6Charge0526 : Component → Lanes × Lanes
  | .rough => (⟨828130731192140000000, 0⟩, ⟨828130810269960000000, 0⟩)
  | .score .first => (⟨0, 7873616323532781720144⟩, ⟨0, 7873615571684877186296⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 9937569723239520000000⟩, ⟨0, 9937568774305680000000⟩)
  | .residual .second => (⟨9937568774305680000000, 0⟩, ⟨9937569723239520000000, 0⟩)
  | .score .third => (⟨0, 9628616560272756239916⟩, ⟨0, 9628615640840707872994⟩)
  | .residual .third => (⟨9628615640840707872994, 0⟩, ⟨9628616560272756239916, 0⟩)
  | .score .fourth => (⟨2769640912991748311646, 0⟩, ⟨2769641177463476425044, 0⟩)
  | .residual .fourth => (⟨7167927861313931688354, 0⟩, ⟨7167928545776043574956, 0⟩)
  | .score .fifth => (⟨10576290107164138692912, 0⟩, ⟨10576291117089182964768, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0526_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0526 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0526_first hr
  · exact w150D6Samples0526_second hr
  · exact w150D6Samples0526_third hr
  · exact w150D6Samples0526_fourth hr
  · exact w150D6Samples0526_fifth hr

theorem w150D6Charge0526_checked :
    blockCheck w150D6Packet0526 w150D6Samples0526 MeshSide.shared 20000000 w150D6Charge0526 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0526_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0526 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0526 b :=
  blockPrices_sound w150D6Charge0526_checked w150D6Charge0526_columns hb

theorem w150D6Charge0526_peak :
    packetPeaks w150D6Packet0526 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0526_checked w150D6Charge0526_columns (by decide)

def w150D6Charge0527 : Component → Lanes × Lanes
  | .rough => (⟨1080865708614600000000, 0⟩, ⟨1080865903590340000000, 0⟩)
  | .score .first => (⟨0, 10276544860448622692776⟩, ⟨0, 10276543006678481407440⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 12970390843084080000000⟩, ⟨0, 12970388503375200000000⟩)
  | .residual .second => (⟨12970388503375200000000, 0⟩, ⟨12970390843084080000000, 0⟩)
  | .score .third => (⟨0, 4863900889620144361360⟩, ⟨0, 4863900012228534458400⟩)
  | .residual .third => (⟨4863900012228534458400, 0⟩, ⟨4863900889620144361360, 0⟩)
  | .score .fourth => (⟨0, 3530823790527407963148⟩, ⟨0, 3530823153607528188120⟩)
  | .residual .fourth => (⟨16501211656982728188120, 0⟩, ⟨16501214633611487963148, 0⟩)
  | .score .fifth => (⟨5402883749880294864180, 0⟩, ⟨5402884724498370792522, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0527_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0527 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0527_first hr
  · exact w150D6Samples0527_second hr
  · exact w150D6Samples0527_third hr
  · exact w150D6Samples0527_fourth hr
  · exact w150D6Samples0527_fifth hr

theorem w150D6Charge0527_checked :
    blockCheck w150D6Packet0527 w150D6Samples0527 MeshSide.shared 20000000 w150D6Charge0527 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0527_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0527 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0527 b :=
  blockPrices_sound w150D6Charge0527_checked w150D6Charge0527_columns hb

theorem w150D6Charge0527_peak :
    packetPeaks w150D6Packet0527 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0527_checked w150D6Charge0527_columns (by decide)

def w150D6Charge0528 : Component → Lanes × Lanes
  | .rough => (⟨18436387994560000000, 0⟩, ⟨18436388108340000000, 0⟩)
  | .score .first => (⟨0, 177094030810547877640⟩, ⟨0, 177094029714803876840⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 221236657300080000000⟩, ⟨0, 221236655934720000000⟩)
  | .residual .second => (⟨221236655934720000000, 0⟩, ⟨221236657300080000000, 0⟩)
  | .score .third => (⟨0, 278707706657470476032⟩, ⟨0, 278707705041483248072⟩)
  | .residual .third => (⟨278707705041483248072, 0⟩, ⟨278707706657470476032, 0⟩)
  | .score .fourth => (⟨114344448638453023560, 0⟩, ⟨114344449236705974484, 0⟩)
  | .residual .fourth => (⟨106892207296266976440, 0⟩, ⟨106892208063374025516, 0⟩)
  | .score .fifth => (⟨307429941759359994168, 0⟩, ⟨307429943545970170002, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0528_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0528 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0528_first hr
  · exact w150D6Samples0528_second hr
  · exact w150D6Samples0528_third hr
  · exact w150D6Samples0528_fourth hr
  · exact w150D6Samples0528_fifth hr

theorem w150D6Charge0528_checked :
    blockCheck w150D6Packet0528 w150D6Samples0528 MeshSide.shared 20000000 w150D6Charge0528 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0528_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0528 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0528 b :=
  blockPrices_sound w150D6Charge0528_checked w150D6Charge0528_columns hb

theorem w150D6Charge0528_peak :
    packetPeaks w150D6Packet0528 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0528_checked w150D6Charge0528_columns (by decide)

def w150D6ChargePage033 : Component → Lanes × Lanes
  | .rough => (⟨1343686653509015720000000, 0⟩, ⟨1343690445651737600000000, 0⟩)
  | .score .first => (⟨0, 12630567018472541562054960⟩, ⟨0, 12630531372605518483159556⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 16124285347820851200000000⟩, ⟨0, 16124239842108188640000000⟩)
  | .residual .second => (⟨16124239842108188640000000, 0⟩, ⟨16124285347820851200000000, 0⟩)
  | .score .third => (⟨0, 6941928387609017523937684⟩, ⟨0, 6941908938502501433350106⟩)
  | .residual .third => (⟨6941908938502501433350106, 0⟩, ⟨6941928387609017523937684, 0⟩)
  | .score .fourth => (⟨6217153777831925247148490, 49726046864563685595888⟩, ⟨6217171261729468070590700, 49726008910643378567940⟩)
  | .residual .fourth => (⟨9965586179325809034265990, 0⟩, ⟨9965614243495822332194690, 0⟩)
  | .score .fifth => (⟨7426289628715183340071944, 0⟩, ⟨7426310250762421538806760, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage033_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page033.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage033 b := by
  have h1 := w150D6Charge0513_price hb
  have h2 := w150D6Charge0514_price hb
  have h3 := w150D6Charge0515_price hb
  have h4 := w150D6Charge0516_price hb
  have h5 := w150D6Charge0517_price hb
  have h6 := w150D6Charge0518_price hb
  have h7 := w150D6Charge0519_price hb
  have h8 := w150D6Charge0520_price hb
  have h9 := w150D6Charge0521_price hb
  have h10 := w150D6Charge0522_price hb
  have h11 := w150D6Charge0523_price hb
  have h12 := w150D6Charge0524_price hb
  have h13 := w150D6Charge0525_price hb
  have h14 := w150D6Charge0526_price hb
  have h15 := w150D6Charge0527_price hb
  have h16 := w150D6Charge0528_price hb
  simp only [w150D6Page033, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage033_peak :
    packetPeaks (w150D6Page033.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page033, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0513_peak, w150D6Charge0514_peak, w150D6Charge0515_peak, w150D6Charge0516_peak, w150D6Charge0517_peak, w150D6Charge0518_peak, w150D6Charge0519_peak, w150D6Charge0520_peak, w150D6Charge0521_peak, w150D6Charge0522_peak, w150D6Charge0523_peak, w150D6Charge0524_peak, w150D6Charge0525_peak, w150D6Charge0526_peak, w150D6Charge0527_peak, w150D6Charge0528_peak]


end Goldbach.DS7.Finite
