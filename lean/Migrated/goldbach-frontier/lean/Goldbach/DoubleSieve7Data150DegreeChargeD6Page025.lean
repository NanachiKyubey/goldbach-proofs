import Goldbach.DoubleSieve7Data150DegreeD6Page025
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0088
import Goldbach.DoubleSieve7Data150SamplesD6Part0089
import Goldbach.DoubleSieve7Data150SamplesD6Part0090
import Goldbach.DoubleSieve7Data150SamplesD6Part0091
import Goldbach.DoubleSieve7Data150SamplesD6Part0092

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0385 : Component → Lanes × Lanes
  | .rough => (⟨210673660120692980000000, 0⟩, ⟨210673721199059180000000, 0⟩)
  | .score .first => (⟨0, 1732387221462885600275006⟩, ⟨0, 1732386719210490235156466⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2528084654388710160000000⟩, ⟨0, 2528083921448315760000000⟩)
  | .residual .second => (⟨2528083921448315760000000, 0⟩, ⟨2528084654388710160000000, 0⟩)
  | .score .third => (⟨0, 993408484328994108003266⟩, ⟨0, 993408196320756314061326⟩)
  | .residual .third => (⟨993408196320756314061326, 0⟩, ⟨993408484328994108003266, 0⟩)
  | .score .fourth => (⟨1264043330102948664504370, 0⟩, ⟨1264043696573542873884670, 0⟩)
  | .residual .fourth => (⟨1264040591345367095495630, 0⟩, ⟨1264040957815167286115330, 0⟩)
  | .score .fifth => (⟨996080760238315401067010, 0⟩, ⟨996081049021381132948910, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0385_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0385 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0385_first hr
  · exact w150D6Samples0385_second hr
  · exact w150D6Samples0385_third hr
  · exact w150D6Samples0385_fourth hr
  · exact w150D6Samples0385_fifth hr

theorem w150D6Charge0385_checked :
    blockCheck w150D6Packet0385 w150D6Samples0385 MeshSide.shared 20000000 w150D6Charge0385 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0385_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0385 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0385 b :=
  blockPrices_sound w150D6Charge0385_checked w150D6Charge0385_columns hb

theorem w150D6Charge0385_peak :
    packetPeaks w150D6Packet0385 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0385_checked w150D6Charge0385_columns (by decide)

def w150D6Charge0386 : Component → Lanes × Lanes
  | .rough => (⟨366399960952543080000000, 0⟩, ⟨366400198904561860000000, 0⟩)
  | .score .first => (⟨0, 3012938770488462677483962⟩, ⟨0, 3012936813789571569609636⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4396802386854742320000000⟩, ⟨0, 4396799531430516960000000⟩)
  | .residual .second => (⟨4396799531430516960000000, 0⟩, ⟨4396802386854742320000000, 0⟩)
  | .score .third => (⟨0, 1727719357592323373094982⟩, ⟨0, 1727718235556062875695196⟩)
  | .residual .third => (⟨1727718235556062875695196, 0⟩, ⟨1727719357592323373094982, 0⟩)
  | .score .fourth => (⟨2198402147315004671530020, 0⟩, ⟨2198403575028664039652090, 0⟩)
  | .residual .fourth => (⟨2198397384115512288469980, 0⟩, ⟨2198398811826078280347910, 0⟩)
  | .score .fifth => (⟨1732366312180714646699460, 0⟩, ⟨1732367437235586863938570, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0386_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0386 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0386_first hr
  · exact w150D6Samples0386_second hr
  · exact w150D6Samples0386_third hr
  · exact w150D6Samples0386_fourth hr
  · exact w150D6Samples0386_fifth hr

theorem w150D6Charge0386_checked :
    blockCheck w150D6Packet0386 w150D6Samples0386 MeshSide.shared 20000000 w150D6Charge0386 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0386_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0386 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0386 b :=
  blockPrices_sound w150D6Charge0386_checked w150D6Charge0386_columns hb

theorem w150D6Charge0386_peak :
    packetPeaks w150D6Packet0386 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0386_checked w150D6Charge0386_columns (by decide)

def w150D6Charge0387 : Component → Lanes × Lanes
  | .rough => (⟨125406316879453500000000, 0⟩, ⟨125406347460802800000000, 0⟩)
  | .score .first => (⟨0, 1030057076678533907704180⟩, ⟨0, 1030056825698234864445950⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1504876169529633600000000⟩, ⟨0, 1504875802553442000000000⟩)
  | .residual .second => (⟨1504875802553442000000000, 0⟩, ⟨1504876169529633600000000, 0⟩)
  | .score .third => (⟨0, 565609347697379957076818⟩, ⟨0, 565609214332359177815950⟩)
  | .residual .third => (⟨565609214332359177815950, 0⟩, ⟨565609347697379957076818, 0⟩)
  | .score .fourth => (⟨715272701646458074696750, 0⟩, ⟨715272869479965900971564, 0⟩)
  | .residual .fourth => (⟨789603100906983925303250, 0⟩, ⟨789603300049667699028436, 0⟩)
  | .score .fifth => (⟨567414514642937350988250, 0⟩, ⟨567414648486223737250890, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0387_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0387 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0387_first hr
  · exact w150D6Samples0387_second hr
  · exact w150D6Samples0387_third hr
  · exact w150D6Samples0387_fourth hr
  · exact w150D6Samples0387_fifth hr

theorem w150D6Charge0387_checked :
    blockCheck w150D6Packet0387 w150D6Samples0387 MeshSide.shared 20000000 w150D6Charge0387 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0387_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0387 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0387 b :=
  blockPrices_sound w150D6Charge0387_checked w150D6Charge0387_columns hb

theorem w150D6Charge0387_peak :
    packetPeaks w150D6Packet0387 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0387_checked w150D6Charge0387_columns (by decide)

def w150D6Charge0388 : Component → Lanes × Lanes
  | .rough => (⟨174022786284928700000000, 0⟩, ⟨174022865910092320000000, 0⟩)
  | .score .first => (⟨0, 1426988318370226801433904⟩, ⟨0, 1426987665443510879164890⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2088274390921107840000000⟩, ⟨0, 2088273435419144400000000⟩)
  | .residual .second => (⟨2088273435419144400000000, 0⟩, ⟨2088274390921107840000000, 0⟩)
  | .score .third => (⟨0, 732235386407578178531648⟩, ⟨0, 732235051369063865246680⟩)
  | .residual .third => (⟨732235051369063865246680, 0⟩, ⟨732235386407578178531648, 0⟩)
  | .score .fourth => (⟨916521127313882919707970, 0⟩, ⟨916521546673590240260592, 0⟩)
  | .residual .fourth => (⟨1171752308105261480292030, 0⟩, ⟨1171752844247517599739408, 0⟩)
  | .score .fifth => (⟨735178925235531490093100, 0⟩, ⟨735179261621032846272160, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0388_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0388 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0388_first hr
  · exact w150D6Samples0388_second hr
  · exact w150D6Samples0388_third hr
  · exact w150D6Samples0388_fourth hr
  · exact w150D6Samples0388_fifth hr

theorem w150D6Charge0388_checked :
    blockCheck w150D6Packet0388 w150D6Samples0388 MeshSide.shared 20000000 w150D6Charge0388 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0388_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0388 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0388 b :=
  blockPrices_sound w150D6Charge0388_checked w150D6Charge0388_columns hb

theorem w150D6Charge0388_peak :
    packetPeaks w150D6Packet0388 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0388_checked w150D6Charge0388_columns (by decide)

def w150D6Charge0389 : Component → Lanes × Lanes
  | .rough => (⟨158790349526540140000000, 0⟩, ⟨158790415937899760000000, 0⟩)
  | .score .first => (⟨0, 1302082157005732940128872⟩, ⟨0, 1302081612432271922738658⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1905484991254797120000000⟩, ⟨0, 1905484194318481680000000⟩)
  | .residual .second => (⟨1905484194318481680000000, 0⟩, ⟨1905484991254797120000000, 0⟩)
  | .score .third => (⟨0, 668141861496403443712864⟩, ⟨0, 668141582057564651533496⟩)
  | .residual .third => (⟨668141582057564651533496, 0⟩, ⟨668141861496403443712864, 0⟩)
  | .score .fourth => (⟨836296862391026691408234, 0⟩, ⟨836297212157947936488456, 0⟩)
  | .residual .fourth => (⟨1069187331927454988591766, 0⟩, ⟨1069187779096849183511544, 0⟩)
  | .score .fifth => (⟨670827774884365320465820, 0⟩, ⟨670828055446658518792880, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0389_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0389 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0389_first hr
  · exact w150D6Samples0389_second hr
  · exact w150D6Samples0389_third hr
  · exact w150D6Samples0389_fourth hr
  · exact w150D6Samples0389_fifth hr

theorem w150D6Charge0389_checked :
    blockCheck w150D6Packet0389 w150D6Samples0389 MeshSide.shared 20000000 w150D6Charge0389 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0389_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0389 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0389 b :=
  blockPrices_sound w150D6Charge0389_checked w150D6Charge0389_columns hb

theorem w150D6Charge0389_peak :
    packetPeaks w150D6Packet0389 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0389_checked w150D6Charge0389_columns (by decide)

def w150D6Charge0390 : Component → Lanes × Lanes
  | .rough => (⟨1841224476356901780000000, 0⟩, ⟨1841228029565338660000000, 0⟩)
  | .score .first => (⟨0, 15664610367571745978199886⟩, ⟨0, 15664580137950631838690838⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 22094736354784063920000000⟩, ⟨0, 22094693716282821360000000⟩)
  | .residual .second => (⟨22094693716282821360000000, 0⟩, ⟨22094736354784063920000000, 0⟩)
  | .score .third => (⟨0, 9616883137890158613611460⟩, ⟨0, 9616864579194682905984180⟩)
  | .residual .third => (⟨9616864579194682905984180, 0⟩, ⟨9616883137890158613611460, 0⟩)
  | .score .fourth => (⟨11538352265292277655448474, 0⟩, ⟨11538374532088718386079778, 0⟩)
  | .residual .fourth => (⟨10556341450990543704551526, 0⟩, ⟨10556361822695345533920222, 0⟩)
  | .score .fifth => (⟨9764229189629279168228616, 0⟩, ⟨9764248032710055971670952, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0390_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0390 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0390_first hr
  · exact w150D6Samples0390_second hr
  · exact w150D6Samples0390_third hr
  · exact w150D6Samples0390_fourth hr
  · exact w150D6Samples0390_fifth hr

theorem w150D6Charge0390_checked :
    blockCheck w150D6Packet0390 w150D6Samples0390 MeshSide.shared 20000000 w150D6Charge0390 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0390_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0390 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0390 b :=
  blockPrices_sound w150D6Charge0390_checked w150D6Charge0390_columns hb

theorem w150D6Charge0390_peak :
    packetPeaks w150D6Packet0390 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0390_checked w150D6Charge0390_columns (by decide)

def w150D6Charge0391 : Component → Lanes × Lanes
  | .rough => (⟨1146171065849826660000000, 0⟩, ⟨1146171764556098820000000, 0⟩)
  | .score .first => (⟨0, 9748917926201386398066642⟩, ⟨0, 9748911982257172012117326⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 13754061174673185840000000⟩, ⟨0, 13754052790197919920000000⟩)
  | .residual .second => (⟨13754052790197919920000000, 0⟩, ⟨13754061174673185840000000, 0⟩)
  | .score .third => (⟨0, 5934534173639629041480498⟩, ⟨0, 5934530533856584614206196⟩)
  | .residual .third => (⟨5934530533856584614206196, 0⟩, ⟨5934534173639629041480498, 0⟩)
  | .score .fourth => (⟨7107548587832528895938466, 0⟩, ⟨7107552952506097316782830, 0⟩)
  | .residual .fourth => (⟨6646504202365391024061534, 0⟩, ⟨6646508222167088523217170, 0⟩)
  | .score .fifth => (⟨6026699161867184051798232, 0⟩, ⟨6026702857652160755222094, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0391_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0391 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0391_first hr
  · exact w150D6Samples0391_second hr
  · exact w150D6Samples0391_third hr
  · exact w150D6Samples0391_fourth hr
  · exact w150D6Samples0391_fifth hr

theorem w150D6Charge0391_checked :
    blockCheck w150D6Packet0391 w150D6Samples0391 MeshSide.shared 20000000 w150D6Charge0391 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0391_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0391 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0391 b :=
  blockPrices_sound w150D6Charge0391_checked w150D6Charge0391_columns hb

theorem w150D6Charge0391_peak :
    packetPeaks w150D6Packet0391 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0391_checked w150D6Charge0391_columns (by decide)

def w150D6Charge0392 : Component → Lanes × Lanes
  | .rough => (⟨695022462201806900000000, 0⟩, ⟨695022768712658500000000, 0⟩)
  | .score .first => (⟨0, 5897004153377073433535850⟩, ⟨0, 5897001552748941080058690⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 8340273224551902000000000⟩, ⟨0, 8340269546421682800000000⟩)
  | .residual .second => (⟨8340269546421682800000000, 0⟩, ⟨8340273224551902000000000, 0⟩)
  | .score .third => (⟨0, 3277302509830383437858950⟩, ⟨0, 3277301064512577375842030⟩)
  | .residual .third => (⟨3277301064512577375842030, 0⟩, ⟨3277302509830383437858950, 0⟩)
  | .score .fourth => (⟨3845795521497499971865310, 0⟩, ⟨3845797217526224913124150, 0⟩)
  | .residual .fourth => (⟨4494474024924182828134690, 0⟩, ⟨4494476007025677086875850, 0⟩)
  | .score .fifth => (⟨3335868522334937037884330, 0⟩, ⟨3335869993481493031678450, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0392_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0392 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0392_first hr
  · exact w150D6Samples0392_second hr
  · exact w150D6Samples0392_third hr
  · exact w150D6Samples0392_fourth hr
  · exact w150D6Samples0392_fifth hr

theorem w150D6Charge0392_checked :
    blockCheck w150D6Packet0392 w150D6Samples0392 MeshSide.shared 20000000 w150D6Charge0392 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0392_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0392 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0392 b :=
  blockPrices_sound w150D6Charge0392_checked w150D6Charge0392_columns hb

theorem w150D6Charge0392_peak :
    packetPeaks w150D6Packet0392 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0392_checked w150D6Charge0392_columns (by decide)

def w150D6Charge0393 : Component → Lanes × Lanes
  | .rough => (⟨841405890440956020000000, 0⟩, ⟨841408507227847220000000, 0⟩)
  | .score .first => (⟨0, 7139031532736387802541122⟩, ⟨0, 7139009330293733310508002⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10096902086734166640000000⟩, ⟨0, 10096870685291472240000000⟩)
  | .residual .second => (⟨10096870685291472240000000, 0⟩, ⟨10096902086734166640000000, 0⟩)
  | .score .third => (⟨0, 3967568167066059106514414⟩, ⟨0, 3967555827898722033904974⟩)
  | .residual .third => (⟨3967555827898722033904974, 0⟩, ⟨3967568167066059106514414, 0⟩)
  | .score .fourth => (⟨4655784785671970539611198, 0⟩, ⟨4655799265243285413530078, 0⟩)
  | .residual .fourth => (⟨5441085899619501700388802, 0⟩, ⟨5441102821490881226469922, 0⟩)
  | .score .fifth => (⟨4038458578068510074842314, 0⟩, ⟨4038471137744628108202154, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0393_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0393 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0393_first hr
  · exact w150D6Samples0393_second hr
  · exact w150D6Samples0393_third hr
  · exact w150D6Samples0393_fourth hr
  · exact w150D6Samples0393_fifth hr

theorem w150D6Charge0393_checked :
    blockCheck w150D6Packet0393 w150D6Samples0393 MeshSide.shared 20000000 w150D6Charge0393 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0393_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0393 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0393 b :=
  blockPrices_sound w150D6Charge0393_checked w150D6Charge0393_columns hb

theorem w150D6Charge0393_peak :
    packetPeaks w150D6Packet0393 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0393_checked w150D6Charge0393_columns (by decide)

def w150D6Charge0394 : Component → Lanes × Lanes
  | .rough => (⟨606361577027040620000000, 0⟩, ⟨606361803084782680000000, 0⟩)
  | .score .first => (⟨0, 5144749542325389130859868⟩, ⟨0, 5144747624311327087968462⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7276341637017392160000000⟩, ⟨0, 7276338924324487440000000⟩)
  | .residual .second => (⟨7276338924324487440000000, 0⟩, ⟨7276341637017392160000000, 0⟩)
  | .score .third => (⟨0, 2859231594377609391227716⟩, ⟨0, 2859230528427486933988994⟩)
  | .residual .third => (⟨2859230528427486933988994, 0⟩, ⟨2859231594377609391227716, 0⟩)
  | .score .fourth => (⟨3355204707990647241566738, 0⟩, ⟨3355205958844971086072932, 0⟩)
  | .residual .fourth => (⟨3921134216333840198433262, 0⟩, ⟨3921135678172421073927068, 0⟩)
  | .score .fifth => (⟨2910326799438824565914534, 0⟩, ⟨2910327884438154773323276, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0394_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0394 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0394_first hr
  · exact w150D6Samples0394_second hr
  · exact w150D6Samples0394_third hr
  · exact w150D6Samples0394_fourth hr
  · exact w150D6Samples0394_fifth hr

theorem w150D6Charge0394_checked :
    blockCheck w150D6Packet0394 w150D6Samples0394 MeshSide.shared 20000000 w150D6Charge0394 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0394_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0394 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0394 b :=
  blockPrices_sound w150D6Charge0394_checked w150D6Charge0394_columns hb

theorem w150D6Charge0394_peak :
    packetPeaks w150D6Packet0394 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0394_checked w150D6Charge0394_columns (by decide)

def w150D6Charge0395 : Component → Lanes × Lanes
  | .rough => (⟨156642135151745200000000, 0⟩, ⟨156642177187173680000000, 0⟩)
  | .score .first => (⟨0, 1325554771679524234640008⟩, ⟨0, 1325554415901001343658680⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1879706126246084160000000⟩, ⟨0, 1879705621820942400000000⟩)
  | .residual .second => (⟨1879705621820942400000000, 0⟩, ⟨1879706126246084160000000, 0⟩)
  | .score .third => (⟨0, 661747955094302154097312⟩, ⟨0, 661747776155460215193224⟩)
  | .residual .third => (⟨661747776155460215193224, 0⟩, ⟨661747955094302154097312, 0⟩)
  | .score .fourth => (⟨755704152180715293898952, 0⟩, ⟨755704356936020107545400, 0⟩)
  | .residual .fourth => (⟨1124001469640227106101048, 0⟩, ⟨1124001769310064052454600, 0⟩)
  | .score .fifth => (⟨675588216776465250497560, 0⟩, ⟨675588399418128999341456, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0395_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0395 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0395_first hr
  · exact w150D6Samples0395_second hr
  · exact w150D6Samples0395_third hr
  · exact w150D6Samples0395_fourth hr
  · exact w150D6Samples0395_fifth hr

theorem w150D6Charge0395_checked :
    blockCheck w150D6Packet0395 w150D6Samples0395 MeshSide.shared 20000000 w150D6Charge0395 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0395_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0395 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0395 b :=
  blockPrices_sound w150D6Charge0395_checked w150D6Charge0395_columns hb

theorem w150D6Charge0395_peak :
    packetPeaks w150D6Packet0395 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0395_checked w150D6Charge0395_columns (by decide)

def w150D6Charge0396 : Component → Lanes × Lanes
  | .rough => (⟨267937653866675240000000, 0⟩, ⟨267937751188115020000000, 0⟩)
  | .score .first => (⟨0, 2267166829795311449487362⟩, ⟨0, 2267166006305754196962844⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3215253014257380240000000⟩, ⟨0, 3215251846400102880000000⟩)
  | .residual .second => (⟨3215251846400102880000000, 0⟩, ⟨3215253014257380240000000, 0⟩)
  | .score .third => (⟨0, 1127400711098327292439928⟩, ⟨0, 1127400301599255487317136⟩)
  | .residual .third => (⟨1127400301599255487317136, 0⟩, ⟨1127400711098327292439928, 0⟩)
  | .score .fourth => (⟨1286102480154791285389060, 0⟩, ⟨1286102947298334818747630, 0⟩)
  | .residual .fourth => (⟨1929149366245311594610940, 0⟩, ⟨1929150066959045421252370, 0⟩)
  | .score .fifth => (⟨1151112194503617739371608, 0⟩, ⟨1151112612615422857856884, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0396_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0396 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0396_first hr
  · exact w150D6Samples0396_second hr
  · exact w150D6Samples0396_third hr
  · exact w150D6Samples0396_fourth hr
  · exact w150D6Samples0396_fifth hr

theorem w150D6Charge0396_checked :
    blockCheck w150D6Packet0396 w150D6Samples0396 MeshSide.shared 20000000 w150D6Charge0396 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0396_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0396 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0396 b :=
  blockPrices_sound w150D6Charge0396_checked w150D6Charge0396_columns hb

theorem w150D6Charge0396_peak :
    packetPeaks w150D6Packet0396 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0396_checked w150D6Charge0396_columns (by decide)

def w150D6Charge0397 : Component → Lanes × Lanes
  | .rough => (⟨434409420499076820000000, 0⟩, ⟨434409574903361420000000, 0⟩)
  | .score .first => (⟨0, 3675775341097470990207202⟩, ⟨0, 3675774034598962022640942⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5212914898840337040000000⟩, ⟨0, 5212913045988921840000000⟩)
  | .residual .second => (⟨5212913045988921840000000, 0⟩, ⟨5212914898840337040000000, 0⟩)
  | .score .third => (⟨0, 1827863604446404194832888⟩, ⟨0, 1827862954760051738837448⟩)
  | .residual .third => (⟨1827862954760051738837448, 0⟩, ⟨1827863604446404194832888, 0⟩)
  | .score .fourth => (⟨2085168042056801979999330, 0⟩, ⟨2085168783198371687849230, 0⟩)
  | .residual .fourth => (⟨3127745003932119860000670, 0⟩, ⟨3127746115641965352150770, 0⟩)
  | .score .fifth => (⟨1866307232773494939438444, 0⟩, ⟨1866307896124286893107764, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0397_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0397 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0397_first hr
  · exact w150D6Samples0397_second hr
  · exact w150D6Samples0397_third hr
  · exact w150D6Samples0397_fourth hr
  · exact w150D6Samples0397_fifth hr

theorem w150D6Charge0397_checked :
    blockCheck w150D6Packet0397 w150D6Samples0397 MeshSide.shared 20000000 w150D6Charge0397 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0397_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0397 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0397 b :=
  blockPrices_sound w150D6Charge0397_checked w150D6Charge0397_columns hb

theorem w150D6Charge0397_peak :
    packetPeaks w150D6Packet0397 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0397_checked w150D6Charge0397_columns (by decide)

def w150D6Charge0398 : Component → Lanes × Lanes
  | .rough => (⟨14653578639039980000000, 0⟩, ⟨14653580704085560000000, 0⟩)
  | .score .first => (⟨0, 123991904696948312027636⟩, ⟨0, 123991887223476133393138⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 175842968449026720000000⟩, ⟨0, 175842943668479760000000⟩)
  | .residual .second => (⟨175842943668479760000000, 0⟩, ⟨175842968449026720000000, 0⟩)
  | .score .third => (⟨0, 61657818775690276103984⟩, ⟨0, 61657810086605423302072⟩)
  | .residual .third => (⟨61657810086605423302072, 0⟩, ⟨61657818775690276103984, 0⟩)
  | .score .fourth => (⟨70337272715653057759870, 0⟩, ⟨70337282627885264556140, 0⟩)
  | .residual .fourth => (⟨105505670952826702240130, 0⟩, ⟨105505685821141455443860, 0⟩)
  | .score .fifth => (⟨62954619558287455644116, 0⟩, ⟨62954628430124299175752, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0398_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0398 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0398_first hr
  · exact w150D6Samples0398_second hr
  · exact w150D6Samples0398_third hr
  · exact w150D6Samples0398_fourth hr
  · exact w150D6Samples0398_fifth hr

theorem w150D6Charge0398_checked :
    blockCheck w150D6Packet0398 w150D6Samples0398 MeshSide.shared 20000000 w150D6Charge0398 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0398_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0398 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0398 b :=
  blockPrices_sound w150D6Charge0398_checked w150D6Charge0398_columns hb

theorem w150D6Charge0398_peak :
    packetPeaks w150D6Packet0398 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0398_checked w150D6Charge0398_columns (by decide)

def w150D6Charge0399 : Component → Lanes × Lanes
  | .rough => (⟨204291499440441760000000, 0⟩, ⟨204291532872860060000000, 0⟩)
  | .score .first => (⟨0, 1786766126713994433079510⟩, ⟨0, 1786765834308764942978960⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2451498394474320720000000⟩, ⟨0, 2451497993285301120000000⟩)
  | .residual .second => (⟨2451497993285301120000000, 0⟩, ⟨2451498394474320720000000, 0⟩)
  | .score .third => (⟨0, 963313985614362863605322⟩, ⟨0, 963313827967515398112112⟩)
  | .residual .third => (⟨963313827967515398112112, 0⟩, ⟨963313985614362863605322, 0⟩)
  | .score .fourth => (⟨1035078285631851205597008, 0⟩, ⟨1035078455022992360638398, 0⟩)
  | .residual .fourth => (⟨1416419707653449914402992, 0⟩, ⟨1416419939451328359361602, 0⟩)
  | .score .fifth => (⟨995152290430609253612944, 0⟩, ⟨995152453287838932808214, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0399_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0399 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0399_first hr
  · exact w150D6Samples0399_second hr
  · exact w150D6Samples0399_third hr
  · exact w150D6Samples0399_fourth hr
  · exact w150D6Samples0399_fifth hr

theorem w150D6Charge0399_checked :
    blockCheck w150D6Packet0399 w150D6Samples0399 MeshSide.shared 20000000 w150D6Charge0399 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0399_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0399 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0399 b :=
  blockPrices_sound w150D6Charge0399_checked w150D6Charge0399_columns hb

theorem w150D6Charge0399_peak :
    packetPeaks w150D6Packet0399 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0399_checked w150D6Charge0399_columns (by decide)

def w150D6Charge0400 : Component → Lanes × Lanes
  | .rough => (⟨2009284857689412160000000, 0⟩, ⟨2009285578694869000000000, 0⟩)
  | .score .first => (⟨0, 17573530143029547410736500⟩, ⟨0, 17573523837001542523187360⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 24111426944338428000000000⟩, ⟨0, 24111418292272945920000000⟩)
  | .residual .second => (⟨24111418292272945920000000, 0⟩, ⟨24111426944338428000000000, 0⟩)
  | .score .third => (⟨0, 9474562512850746030580300⟩, ⟨0, 9474559113029762208906592⟩)
  | .residual .third => (⟨9474559113029762208906592, 0⟩, ⟨9474562512850746030580300, 0⟩)
  | .score .fourth => (⟨10180389940549244283767328, 0⟩, ⟨10180393593648341609297700, 0⟩)
  | .residual .fourth => (⟨13931028351723701636232672, 0⟩, ⟨13931033350690086390702300, 0⟩)
  | .score .fifth => (⟨9787702541387913253100704, 0⟩, ⟨9787706053576299713466100, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0400_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0400 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0400_first hr
  · exact w150D6Samples0400_second hr
  · exact w150D6Samples0400_third hr
  · exact w150D6Samples0400_fourth hr
  · exact w150D6Samples0400_fifth hr

theorem w150D6Charge0400_checked :
    blockCheck w150D6Packet0400 w150D6Samples0400 MeshSide.shared 20000000 w150D6Charge0400 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0400_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0400 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0400 b :=
  blockPrices_sound w150D6Charge0400_checked w150D6Charge0400_columns hb

theorem w150D6Charge0400_peak :
    packetPeaks w150D6Packet0400 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0400_checked w150D6Charge0400_columns (by decide)

def w150D6ChargePage025 : Component → Lanes × Lanes
  | .rough => (⟨9252697690927081540000000, 0⟩, ⟨9252706618109606540000000, 0⟩)
  | .score .first => (⟨0, 78851552183230621500407510⟩, ⟨0, 78851476279475385963280842⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 111032479417315278480000000⟩, ⟨0, 111032372291124978480000000⟩)
  | .residual .second => (⟨111032372291124978480000000, 0⟩, ⟨111032479417315278480000000, 0⟩)
  | .score .third => (⟨0, 44459180608206351462772350⟩, ⟨0, 44459136597124511219947606⟩)
  | .residual .third => (⟨44459136597124511219947606, 0⟩, ⟨44459180608206351462772350, 0⟩)
  | .score .fourth => (⟨51846002210343302432689078, 0⟩, ⟨51846054244854953955481638, 0⟩)
  | .residual .fourth => (⟨59186370080781676047310922, 0⟩, ⟨59186425172460324524518362, 0⟩)
  | .score .fifth => (⟨45316267633950986999647042, 0⟩, ⟨45316312401289477435056506, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage025_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page025.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage025 b := by
  have h1 := w150D6Charge0385_price hb
  have h2 := w150D6Charge0386_price hb
  have h3 := w150D6Charge0387_price hb
  have h4 := w150D6Charge0388_price hb
  have h5 := w150D6Charge0389_price hb
  have h6 := w150D6Charge0390_price hb
  have h7 := w150D6Charge0391_price hb
  have h8 := w150D6Charge0392_price hb
  have h9 := w150D6Charge0393_price hb
  have h10 := w150D6Charge0394_price hb
  have h11 := w150D6Charge0395_price hb
  have h12 := w150D6Charge0396_price hb
  have h13 := w150D6Charge0397_price hb
  have h14 := w150D6Charge0398_price hb
  have h15 := w150D6Charge0399_price hb
  have h16 := w150D6Charge0400_price hb
  simp only [w150D6Page025, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage025_peak :
    packetPeaks (w150D6Page025.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page025, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0385_peak, w150D6Charge0386_peak, w150D6Charge0387_peak, w150D6Charge0388_peak, w150D6Charge0389_peak, w150D6Charge0390_peak, w150D6Charge0391_peak, w150D6Charge0392_peak, w150D6Charge0393_peak, w150D6Charge0394_peak, w150D6Charge0395_peak, w150D6Charge0396_peak, w150D6Charge0397_peak, w150D6Charge0398_peak, w150D6Charge0399_peak, w150D6Charge0400_peak]


end Goldbach.DS7.Finite
