import Goldbach.DoubleSieve7Data150DegreeD6Page028
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0101
import Goldbach.DoubleSieve7Data150SamplesD6Part0102
import Goldbach.DoubleSieve7Data150SamplesD6Part0103
import Goldbach.DoubleSieve7Data150SamplesD6Part0104
import Goldbach.DoubleSieve7Data150SamplesD6Part0105

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0433 : Component → Lanes × Lanes
  | .rough => (⟨617501783663084360000000, 0⟩, ⟨617501940318846920000000, 0⟩)
  | .score .first => (⟨0, 5090490600148437606247464⟩, ⟨0, 5090489308461037077281832⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7410023283826163040000000⟩, ⟨0, 7410021403957012320000000⟩)
  | .residual .second => (⟨7410021403957012320000000, 0⟩, ⟨7410023283826163040000000, 0⟩)
  | .score .third => (⟨0, 2787062864810040379807326⟩, ⟨0, 2787062155884364807094718⟩)
  | .residual .third => (⟨2787062155884364807094718, 0⟩, ⟨2787062864810040379807326, 0⟩)
  | .score .fourth => (⟨4378271146708854545679180, 0⟩, ⟨4378272276461270769096972, 0⟩)
  | .residual .fourth => (⟨3031750257248157774320820, 0⟩, ⟨3031751007364892270903028, 0⟩)
  | .score .fifth => (⟨2908089247564668165998784, 0⟩, ⟨2908089986118436924844736, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0433_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0433 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0433_first hr
  · exact w150D6Samples0433_second hr
  · exact w150D6Samples0433_third hr
  · exact w150D6Samples0433_fourth hr
  · exact w150D6Samples0433_fifth hr

theorem w150D6Charge0433_checked :
    blockCheck w150D6Packet0433 w150D6Samples0433 MeshSide.shared 20000000 w150D6Charge0433 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0433_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0433 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0433 b :=
  blockPrices_sound w150D6Charge0433_checked w150D6Charge0433_columns hb

theorem w150D6Charge0433_peak :
    packetPeaks w150D6Packet0433 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0433_checked w150D6Charge0433_columns (by decide)

def w150D6Charge0434 : Component → Lanes × Lanes
  | .rough => (⟨133051995729249900000000, 0⟩, ⟨133052038737014440000000, 0⟩)
  | .score .first => (⟨0, 1094097784886034554199748⟩, ⟨0, 1094097431229673007416830⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1596624464844173280000000⟩, ⟨0, 1596623948750998800000000⟩)
  | .residual .second => (⟨1596623948750998800000000, 0⟩, ⟨1596624464844173280000000, 0⟩)
  | .score .third => (⟨0, 581612004833607313874312⟩, ⟨0, 581611811292089618117340⟩)
  | .residual .third => (⟨581611811292089618117340, 0⟩, ⟨581612004833607313874312, 0⟩)
  | .score .fourth => (⟨747534208742714846909130, 0⟩, ⟨747534440059761872583724, 0⟩)
  | .residual .fourth => (⟨849089740008283953090870, 0⟩, ⟨849090024784411407416276, 0⟩)
  | .score .fifth => (⟨618737509238415811589190, 0⟩, ⟨618737714780454558589172, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0434_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0434 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0434_first hr
  · exact w150D6Samples0434_second hr
  · exact w150D6Samples0434_third hr
  · exact w150D6Samples0434_fourth hr
  · exact w150D6Samples0434_fifth hr

theorem w150D6Charge0434_checked :
    blockCheck w150D6Packet0434 w150D6Samples0434 MeshSide.shared 20000000 w150D6Charge0434 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0434_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0434 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0434 b :=
  blockPrices_sound w150D6Charge0434_checked w150D6Charge0434_columns hb

theorem w150D6Charge0434_peak :
    packetPeaks w150D6Packet0434 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0434_checked w150D6Charge0434_columns (by decide)

def w150D6Charge0435 : Component → Lanes × Lanes
  | .rough => (⟨293205176888478680000000, 0⟩, ⟨293205251404004700000000, 0⟩)
  | .score .first => (⟨0, 2411050737164170355283990⟩, ⟨0, 2411050124416911974348156⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3518463016848056400000000⟩, ⟨0, 3518462122661744160000000⟩)
  | .residual .second => (⟨3518462122661744160000000, 0⟩, ⟨3518463016848056400000000, 0⟩)
  | .score .third => (⟨0, 1179588622626300334483050⟩, ⟨0, 1179588322844266140652420⟩)
  | .residual .third => (⟨1179588322844266140652420, 0⟩, ⟨1179588622626300334483050, 0⟩)
  | .score .fourth => (⟨1837420818864664910792300, 0⟩, ⟨1837421285829062643360750, 0⟩)
  | .residual .fourth => (⟨1681041303797079249207700, 0⟩, ⟨1681041731018993756639250, 0⟩)
  | .score .fifth => (⟨1261401803159223679450840, 0⟩, ⟨1261402123733436871931100, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0435_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0435 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0435_first hr
  · exact w150D6Samples0435_second hr
  · exact w150D6Samples0435_third hr
  · exact w150D6Samples0435_fourth hr
  · exact w150D6Samples0435_fifth hr

theorem w150D6Charge0435_checked :
    blockCheck w150D6Packet0435 w150D6Samples0435 MeshSide.shared 20000000 w150D6Charge0435 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0435_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0435 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0435 b :=
  blockPrices_sound w150D6Charge0435_checked w150D6Charge0435_columns hb

theorem w150D6Charge0435_peak :
    packetPeaks w150D6Packet0435 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0435_checked w150D6Charge0435_columns (by decide)

def w150D6Charge0436 : Component → Lanes × Lanes
  | .rough => (⟨43050117929003420000000, 0⟩, ⟨43050188264189260000000, 0⟩)
  | .score .first => (⟨0, 332573658778775371867602⟩, ⟨0, 332573120385857364275274⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 461866759530636432000000⟩, ⟨0, 461866018229923920000000⟩)
  | .residual .second => (⟨461866018229923920000000, 0⟩, ⟨461866759530636432000000, 0⟩)
  | .score .third => (⟨0, 179436891054235790073336⟩, ⟨0, 179436591066112697529624⟩)
  | .residual .third => (⟨179436591066112697529624, 0⟩, ⟨179436891054235790073336, 0⟩)
  | .score .fourth => (⟨291349050656088556689870, 0⟩, ⟨291349542356938695982758, 0⟩)
  | .residual .fourth => (⟨170516967573835363310130, 0⟩, ⟨170517217173697736017242, 0⟩)
  | .score .fifth => (⟨188590748427084463463712, 0⟩, ⟨188591061704407747105056, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0436_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0436 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0436_first hr
  · exact w150D6Samples0436_second hr
  · exact w150D6Samples0436_third hr
  · exact w150D6Samples0436_fourth hr
  · exact w150D6Samples0436_fifth hr

theorem w150D6Charge0436_checked :
    blockCheck w150D6Packet0436 w150D6Samples0436 MeshSide.shared 20000000 w150D6Charge0436 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0436_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0436 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0436 b :=
  blockPrices_sound w150D6Charge0436_checked w150D6Charge0436_columns hb

theorem w150D6Charge0436_peak :
    packetPeaks w150D6Packet0436 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0436_checked w150D6Charge0436_columns (by decide)

def w150D6Charge0437 : Component → Lanes × Lanes
  | .rough => (⟨1672826013304419900000000, 0⟩, ⟨1672826616078765300000000, 0⟩)
  | .score .first => (⟨0, 12218076687238829230923360⟩, ⟨0, 12218072284664703251918880⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 16059135514356146880000000⟩, ⟨0, 16059129727722431040000000⟩)
  | .residual .second => (⟨16059129727722431040000000, 0⟩, ⟨16059135514356146880000000, 0⟩)
  | .score .third => (⟨0, 7567609846173178061618538⟩, ⟨0, 7567607126115259756043454⟩)
  | .residual .third => (⟨7567607126115259756043454, 0⟩, ⟨7567609846173178061618538, 0⟩)
  | .score .fourth => (⟨14246251591148985170458638, 0⟩, ⟨14246256737203349558593386, 0⟩)
  | .residual .fourth => (⟨1812878136573445869541362, 0⟩, ⟨1812878777152797321406614, 0⟩)
  | .score .fifth => (⟨7686623176636025327342784, 0⟩, ⟨7686625939579349152788048, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0437_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0437 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0437_first hr
  · exact w150D6Samples0437_second hr
  · exact w150D6Samples0437_third hr
  · exact w150D6Samples0437_fourth hr
  · exact w150D6Samples0437_fifth hr

theorem w150D6Charge0437_checked :
    blockCheck w150D6Packet0437 w150D6Samples0437 MeshSide.shared 20000000 w150D6Charge0437 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0437_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0437 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0437 b :=
  blockPrices_sound w150D6Charge0437_checked w150D6Charge0437_columns hb

theorem w150D6Charge0437_peak :
    packetPeaks w150D6Packet0437 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0437_checked w150D6Charge0437_columns (by decide)

def w150D6Charge0438 : Component → Lanes × Lanes
  | .rough => (⟨2354942016765730100000000, 0⟩, ⟨2354942927535122080000000, 0⟩)
  | .score .first => (⟨0, 17200152727208914446154496⟩, ⟨0, 17200146075084797909761120⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 22607452104337171968000000⟩, ⟨0, 22607443360951008960000000⟩)
  | .residual .second => (⟨22607443360951008960000000, 0⟩, ⟨22607452104337171968000000, 0⟩)
  | .score .third => (⟨0, 9957192529150400269340176⟩, ⟨0, 9957188678226422636401970⟩)
  | .residual .third => (⟨9957188678226422636401970, 0⟩, ⟨9957192529150400269340176, 0⟩)
  | .score .fourth => (⟨21351488022504384040092250, 0⟩, ⟨21351496280152184146878800, 0⟩)
  | .residual .fourth => (⟨1255955338446624919907750, 0⟩, ⟨1255955824184987821121200, 0⟩)
  | .score .fifth => (⟨10124735031410649006107640, 0⟩, ⟨10124738947132863339429312, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0438_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0438 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0438_first hr
  · exact w150D6Samples0438_second hr
  · exact w150D6Samples0438_third hr
  · exact w150D6Samples0438_fourth hr
  · exact w150D6Samples0438_fifth hr

theorem w150D6Charge0438_checked :
    blockCheck w150D6Packet0438 w150D6Samples0438 MeshSide.shared 20000000 w150D6Charge0438 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0438_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0438 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0438 b :=
  blockPrices_sound w150D6Charge0438_checked w150D6Charge0438_columns hb

theorem w150D6Charge0438_peak :
    packetPeaks w150D6Packet0438 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0438_checked w150D6Charge0438_columns (by decide)

def w150D6Charge0439 : Component → Lanes × Lanes
  | .rough => (⟨540808720933702740000000, 0⟩, ⟨540809067806387240000000, 0⟩)
  | .score .first => (⟨0, 4601039737830104083225004⟩, ⟨0, 4601036786742372093360054⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6489708813676646880000000⟩, ⟨0, 6489704651204432880000000⟩)
  | .residual .second => (⟨6489704651204432880000000, 0⟩, ⟨6489708813676646880000000, 0⟩)
  | .score .third => (⟨0, 2747086436731264827107818⟩, ⟨0, 2747084649717455386617870⟩)
  | .residual .third => (⟨2747084649717455386617870, 0⟩, ⟨2747086436731264827107818, 0⟩)
  | .score .fourth => (⟨3241110223571285137821714, 0⟩, ⟨3241112255782051798108640, 0⟩)
  | .residual .fourth => (⟨3248594427633147742178286, 0⟩, ⟨3248596557894595081891360, 0⟩)
  | .score .fifth => (⟨2847974030872056247132542, 0⟩, ⟨2847975882595936224614090, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0439_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0439 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0439_first hr
  · exact w150D6Samples0439_second hr
  · exact w150D6Samples0439_third hr
  · exact w150D6Samples0439_fourth hr
  · exact w150D6Samples0439_fifth hr

theorem w150D6Charge0439_checked :
    blockCheck w150D6Packet0439 w150D6Samples0439 MeshSide.shared 20000000 w150D6Charge0439 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0439_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0439 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0439 b :=
  blockPrices_sound w150D6Charge0439_checked w150D6Charge0439_columns hb

theorem w150D6Charge0439_peak :
    packetPeaks w150D6Packet0439 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0439_checked w150D6Charge0439_columns (by decide)

def w150D6Charge0440 : Component → Lanes × Lanes
  | .rough => (⟨1916232493052532360000000, 0⟩, ⟨1916234040445838240000000, 0⟩)
  | .score .first => (⟨0, 16302738788822340701517104⟩, ⟨0, 16302725624068799706828156⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 22994808485350058880000000⟩, ⟨0, 22994789916630388320000000⟩)
  | .residual .second => (⟨22994789916630388320000000, 0⟩, ⟨22994808485350058880000000, 0⟩)
  | .score .third => (⟨0, 9234782730778211384297872⟩, ⟨0, 9234775273525768703704308⟩)
  | .residual .third => (⟨9234775273525768703704308, 0⟩, ⟨9234782730778211384297872, 0⟩)
  | .score .fourth => (⟨12412939608906057365330532, 0⟩, ⟨12412949632585191683908688, 0⟩)
  | .residual .fourth => (⟨10581850307724330954669468, 0⟩, ⟨10581858852764867196091312, 0⟩)
  | .score .fifth => (⟨9592253810555699162552916, 0⟩, ⟨9592261556478695756316944, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0440_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0440 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0440_first hr
  · exact w150D6Samples0440_second hr
  · exact w150D6Samples0440_third hr
  · exact w150D6Samples0440_fourth hr
  · exact w150D6Samples0440_fifth hr

theorem w150D6Charge0440_checked :
    blockCheck w150D6Packet0440 w150D6Samples0440 MeshSide.shared 20000000 w150D6Charge0440 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0440_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0440 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0440 b :=
  blockPrices_sound w150D6Charge0440_checked w150D6Charge0440_columns hb

theorem w150D6Charge0440_peak :
    packetPeaks w150D6Packet0440 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0440_checked w150D6Charge0440_columns (by decide)

def w150D6Charge0441 : Component → Lanes × Lanes
  | .rough => (⟨180491020534998940000000, 0⟩, ⟨180491049117695100000000, 0⟩)
  | .score .first => (⟨0, 1532498497242778381658750⟩, ⟨0, 1532498254311614771209354⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2165892589412341200000000⟩, ⟨0, 2165892246419987280000000⟩)
  | .residual .second => (⟨2165892246419987280000000, 0⟩, ⟨2165892589412341200000000, 0⟩)
  | .score .third => (⟨0, 817137325001568640856110⟩, ⟨0, 817137193894132885506236⟩)
  | .residual .third => (⟨817137193894132885506236, 0⟩, ⟨817137325001568640856110, 0⟩)
  | .score .fourth => (⟨1008954077755276128080962, 0⟩, ⟨1008954254890367611149578, 0⟩)
  | .residual .fourth => (⟨1156938168664711151919038, 0⟩, ⟨1156938334521973588850422, 0⟩)
  | .score .fifth => (⟨863160622140447738429712, 0⟩, ⟨863160759554480597696032, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0441_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0441 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0441_first hr
  · exact w150D6Samples0441_second hr
  · exact w150D6Samples0441_third hr
  · exact w150D6Samples0441_fourth hr
  · exact w150D6Samples0441_fifth hr

theorem w150D6Charge0441_checked :
    blockCheck w150D6Packet0441 w150D6Samples0441 MeshSide.shared 20000000 w150D6Charge0441 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0441_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0441 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0441 b :=
  blockPrices_sound w150D6Charge0441_checked w150D6Charge0441_columns hb

theorem w150D6Charge0441_peak :
    packetPeaks w150D6Packet0441 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0441_checked w150D6Charge0441_columns (by decide)

def w150D6Charge0442 : Component → Lanes × Lanes
  | .rough => (⟨135055429298710360000000, 0⟩, ⟨135055534370501540000000, 0⟩)
  | .score .first => (⟨0, 1145894901536198213364954⟩, ⟨0, 1145894010041966824534236⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1620666412446018480000000⟩, ⟨0, 1620665151584524320000000⟩)
  | .residual .second => (⟨1620665151584524320000000, 0⟩, ⟨1620666412446018480000000, 0⟩)
  | .score .third => (⟨0, 629047730259775037253072⟩, ⟨0, 629047240867229487898848⟩)
  | .residual .third => (⟨629047240867229487898848, 0⟩, ⟨629047730259775037253072, 0⟩)
  | .score .fourth => (⟨652768714107828222305148, 0⟩, ⟨652769221955445853992522, 0⟩)
  | .residual .fourth => (⟨967896437476696097694852, 0⟩, ⟨967897190490572626007478, 0⟩)
  | .score .fifth => (⟨666804106497923958789500, 0⟩, ⟨666804625264938359634250, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0442_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0442 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0442_first hr
  · exact w150D6Samples0442_second hr
  · exact w150D6Samples0442_third hr
  · exact w150D6Samples0442_fourth hr
  · exact w150D6Samples0442_fifth hr

theorem w150D6Charge0442_checked :
    blockCheck w150D6Packet0442 w150D6Samples0442 MeshSide.shared 20000000 w150D6Charge0442 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0442_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0442 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0442 b :=
  blockPrices_sound w150D6Charge0442_checked w150D6Charge0442_columns hb

theorem w150D6Charge0442_peak :
    packetPeaks w150D6Packet0442 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0442_checked w150D6Charge0442_columns (by decide)

def w150D6Charge0443 : Component → Lanes × Lanes
  | .rough => (⟨286642315382278840000000, 0⟩, ⟨286642440125681200000000, 0⟩)
  | .score .first => (⟨0, 2432052209003401235712120⟩, ⟨0, 2432051150603022229668684⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3439709281508174400000000⟩, ⟨0, 3439707784587346080000000⟩)
  | .residual .second => (⟨3439707784587346080000000, 0⟩, ⟨3439709281508174400000000, 0⟩)
  | .score .third => (⟨0, 1235871206226799898091600⟩, ⟨0, 1235870668390256656650120⟩)
  | .residual .third => (⟨1235870668390256656650120, 0⟩, ⟨1235871206226799898091600, 0⟩)
  | .score .fourth => (⟨1570164602931306298606908, 0⟩, ⟨1570165286248682428756440, 0⟩)
  | .residual .fourth => (⟨1869543181656039781393092, 0⟩, ⟨1869543995259491971243560, 0⟩)
  | .score .fifth => (⟨1316006027939724208149908, 0⟩, ⟨1316006600650244050746440, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0443_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0443 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0443_first hr
  · exact w150D6Samples0443_second hr
  · exact w150D6Samples0443_third hr
  · exact w150D6Samples0443_fourth hr
  · exact w150D6Samples0443_fifth hr

theorem w150D6Charge0443_checked :
    blockCheck w150D6Packet0443 w150D6Samples0443 MeshSide.shared 20000000 w150D6Charge0443 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0443_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0443 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0443 b :=
  blockPrices_sound w150D6Charge0443_checked w150D6Charge0443_columns hb

theorem w150D6Charge0443_peak :
    packetPeaks w150D6Packet0443 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0443_checked w150D6Charge0443_columns (by decide)

def w150D6Charge0444 : Component → Lanes × Lanes
  | .rough => (⟨25753539693176340000000, 0⟩, ⟨25753549560682200000000, 0⟩)
  | .score .first => (⟨0, 218509084248910363832220⟩, ⟨0, 218509000526871807208434⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 309042594728186400000000⟩, ⟨0, 309042476318116080000000⟩)
  | .residual .second => (⟨309042476318116080000000, 0⟩, ⟨309042594728186400000000, 0⟩)
  | .score .third => (⟨0, 106580191811553177573420⟩, ⟨0, 106580150975214684412074⟩)
  | .residual .third => (⟨106580150975214684412074, 0⟩, ⟨106580191811553177573420, 0⟩)
  | .score .fourth => (⟨149370682166306961740406, 0⟩, ⟨149370739397899168024980, 0⟩)
  | .residual .fourth => (⟨159671794151809118259594, 0⟩, ⟨159671855330287231975020, 0⟩)
  | .score .fifth => (⟨113779957327015313127612, 0⟩, ⟨113780000921969989293960, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0444_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0444 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0444_first hr
  · exact w150D6Samples0444_second hr
  · exact w150D6Samples0444_third hr
  · exact w150D6Samples0444_fourth hr
  · exact w150D6Samples0444_fifth hr

theorem w150D6Charge0444_checked :
    blockCheck w150D6Packet0444 w150D6Samples0444 MeshSide.shared 20000000 w150D6Charge0444 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0444_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0444 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0444 b :=
  blockPrices_sound w150D6Charge0444_checked w150D6Charge0444_columns hb

theorem w150D6Charge0444_peak :
    packetPeaks w150D6Packet0444 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0444_checked w150D6Charge0444_columns (by decide)

def w150D6Charge0445 : Component → Lanes × Lanes
  | .rough => (⟨33901451463520000000, 0⟩, ⟨33901452650780000000, 0⟩)
  | .score .first => (⟨0, 286858602757184218618⟩, ⟨0, 286858592711132557712⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 406817431809360000000⟩, ⟨0, 406817417562240000000⟩)
  | .residual .second => (⟨406817417562240000000, 0⟩, ⟨406817431809360000000, 0⟩)
  | .score .third => (⟨0, 128956064396686358546⟩, ⟨0, 128956059880526576464⟩)
  | .residual .third => (⟨128956059880526576464, 0⟩, ⟨128956064396686358546, 0⟩)
  | .score .fourth => (⟨151803366769691000624, 0⟩, ⟨151803372085984476286, 0⟩)
  | .residual .fourth => (⟨255014050792548999376, 0⟩, ⟨255014059723375523714, 0⟩)
  | .score .fifth => (⟨141587015204772809136, 0⟩, ⟨141587020163280259854, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0445_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0445 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0445_first hr
  · exact w150D6Samples0445_second hr
  · exact w150D6Samples0445_third hr
  · exact w150D6Samples0445_fourth hr
  · exact w150D6Samples0445_fifth hr

theorem w150D6Charge0445_checked :
    blockCheck w150D6Packet0445 w150D6Samples0445 MeshSide.shared 20000000 w150D6Charge0445 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0445_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0445 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0445 b :=
  blockPrices_sound w150D6Charge0445_checked w150D6Charge0445_columns hb

theorem w150D6Charge0445_peak :
    packetPeaks w150D6Packet0445 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0445_checked w150D6Charge0445_columns (by decide)

def w150D6Charge0446 : Component → Lanes × Lanes
  | .rough => (⟨234919802873460000000, 0⟩, ⟨234919812266580000000, 0⟩)
  | .score .first => (⟨0, 1987784116537575359598⟩, ⟨0, 1987784037057285636126⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2819037747198960000000⟩, ⟨0, 2819037634481520000000⟩)
  | .residual .second => (⟨2819037634481520000000, 0⟩, ⟨2819037747198960000000, 0⟩)
  | .score .third => (⟨0, 852940699478417279604⟩, ⟨0, 852940665374123283348⟩)
  | .residual .third => (⟨852940665374123283348, 0⟩, ⟨852940699478417279604, 0⟩)
  | .score .fourth => (⟨1127616439819444953414, 0⟩, ⟨1127616484906476372822, 0⟩)
  | .residual .fourth => (⟨1691421194662075046586, 0⟩, ⟨1691421262292483627178, 0⟩)
  | .score .fifth => (⟨940466756640992987304, 0⟩, ⟨940466794244962482792, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0446_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0446 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0446_first hr
  · exact w150D6Samples0446_second hr
  · exact w150D6Samples0446_third hr
  · exact w150D6Samples0446_fourth hr
  · exact w150D6Samples0446_fifth hr

theorem w150D6Charge0446_checked :
    blockCheck w150D6Packet0446 w150D6Samples0446 MeshSide.shared 20000000 w150D6Charge0446 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0446_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0446 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0446 b :=
  blockPrices_sound w150D6Charge0446_checked w150D6Charge0446_columns hb

theorem w150D6Charge0446_peak :
    packetPeaks w150D6Packet0446 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0446_checked w150D6Charge0446_columns (by decide)

def w150D6Charge0447 : Component → Lanes × Lanes
  | .rough => (⟨536033014736944720000000, 0⟩, ⟨536033266860469940000000, 0⟩)
  | .score .first => (⟨0, 4688231913234467479725490⟩, ⟨0, 4688229708122154326858120⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6432399202325639280000000⟩, ⟨0, 6432396176843336640000000⟩)
  | .residual .second => (⟨6432396176843336640000000, 0⟩, ⟨6432399202325639280000000, 0⟩)
  | .score .third => (⟨0, 2500888837347467564829992⟩, ⟨0, 2500887655909680161476414⟩)
  | .residual .third => (⟨2500887655909680161476414, 0⟩, ⟨2500888837347467564829992, 0⟩)
  | .score .fourth => (⟨2447993661161559391195316, 0⟩, ⟨2447994803001524235395350, 0⟩)
  | .residual .fourth => (⟨3984402515681777248804684, 0⟩, ⟨3984404399324115044604650, 0⟩)
  | .score .fifth => (⟨2651030449734196903853942, 0⟩, ⟨2651031701791758508976998, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0447_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0447 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0447_first hr
  · exact w150D6Samples0447_second hr
  · exact w150D6Samples0447_third hr
  · exact w150D6Samples0447_fourth hr
  · exact w150D6Samples0447_fifth hr

theorem w150D6Charge0447_checked :
    blockCheck w150D6Packet0447 w150D6Samples0447 MeshSide.shared 20000000 w150D6Charge0447 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0447_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0447 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0447 b :=
  blockPrices_sound w150D6Charge0447_checked w150D6Charge0447_columns hb

theorem w150D6Charge0447_peak :
    packetPeaks w150D6Packet0447 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0447_checked w150D6Charge0447_columns (by decide)

def w150D6Charge0448 : Component → Lanes × Lanes
  | .rough => (⟨45322902244693020000000, 0⟩, ⟨45322946490810440000000, 0⟩)
  | .score .first => (⟨0, 396401673695646901694740⟩, ⟨0, 396401286712090936763670⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 543875357889725280000000⟩, ⟨0, 543874826936316240000000⟩)
  | .residual .second => (⟨543874826936316240000000, 0⟩, ⟨543875357889725280000000, 0⟩)
  | .score .third => (⟨0, 200641402733491883204144⟩, ⟨0, 200641206859133483765352⟩)
  | .residual .third => (⟨200641206859133483765352, 0⟩, ⟨200641402733491883204144, 0⟩)
  | .score .fourth => (⟨227118370460009576772642, 0⟩, ⟨227118592182485188742524, 0⟩)
  | .residual .fourth => (⟨316756456476306663227358, 0⟩, ⟨316756765707240091257476, 0⟩)
  | .score .fifth => (⟨213336147245581774198050, 0⟩, ⟨213336355513273238367100, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0448_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0448 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0448_first hr
  · exact w150D6Samples0448_second hr
  · exact w150D6Samples0448_third hr
  · exact w150D6Samples0448_fourth hr
  · exact w150D6Samples0448_fifth hr

theorem w150D6Charge0448_checked :
    blockCheck w150D6Packet0448 w150D6Samples0448 MeshSide.shared 20000000 w150D6Charge0448 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0448_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0448 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0448 b :=
  blockPrices_sound w150D6Charge0448_checked w150D6Charge0448_columns hb

theorem w150D6Charge0448_peak :
    packetPeaks w150D6Packet0448 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0448_checked w150D6Charge0448_columns (by decide)

def w150D6ChargePage028 : Component → Lanes × Lanes
  | .rough => (⟨8781185361411340660000000, 0⟩, ⟨8781189678380925960000000, 0⟩)
  | .score .first => (⟨0, 69666083643758303684985258⟩, ⟨0, 69666048808001641699626638⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 95652893736258147120000000⟩, ⟨0, 95652845667849610800000000⟩)
  | .residual .second => (⟨95652845667849610800000000, 0⟩, ⟨95652893736258147120000000, 0⟩)
  | .score .third => (⟨0, 39725520516301769666048916⟩, ⟨0, 39725500622292641755730560⟩)
  | .residual .third => (⟨39725500622292641755730560, 0⟩, ⟨39725520516301769666048916, 0⟩)
  | .score .fourth => (⟨64564014199491910288429034, 0⟩, ⟨64564044767963208115424220, 0⟩)
  | .residual .fourth => (⟨31088831468357700511570966, 0⟩, ⟨31088848968294939004575780, 0⟩)
  | .score .fifth => (⟨41053604722520557525983572, 0⟩, ⟨41053625309634653563075884, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage028_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page028.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage028 b := by
  have h1 := w150D6Charge0433_price hb
  have h2 := w150D6Charge0434_price hb
  have h3 := w150D6Charge0435_price hb
  have h4 := w150D6Charge0436_price hb
  have h5 := w150D6Charge0437_price hb
  have h6 := w150D6Charge0438_price hb
  have h7 := w150D6Charge0439_price hb
  have h8 := w150D6Charge0440_price hb
  have h9 := w150D6Charge0441_price hb
  have h10 := w150D6Charge0442_price hb
  have h11 := w150D6Charge0443_price hb
  have h12 := w150D6Charge0444_price hb
  have h13 := w150D6Charge0445_price hb
  have h14 := w150D6Charge0446_price hb
  have h15 := w150D6Charge0447_price hb
  have h16 := w150D6Charge0448_price hb
  simp only [w150D6Page028, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage028_peak :
    packetPeaks (w150D6Page028.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page028, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0433_peak, w150D6Charge0434_peak, w150D6Charge0435_peak, w150D6Charge0436_peak, w150D6Charge0437_peak, w150D6Charge0438_peak, w150D6Charge0439_peak, w150D6Charge0440_peak, w150D6Charge0441_peak, w150D6Charge0442_peak, w150D6Charge0443_peak, w150D6Charge0444_peak, w150D6Charge0445_peak, w150D6Charge0446_peak, w150D6Charge0447_peak, w150D6Charge0448_peak]


end Goldbach.DS7.Finite
