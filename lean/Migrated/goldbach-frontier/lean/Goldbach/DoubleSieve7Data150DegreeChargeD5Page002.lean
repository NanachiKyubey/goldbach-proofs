import Goldbach.DoubleSieve7Data150DegreeD5Page002
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0005
import Goldbach.DoubleSieve7Data150SamplesD5Part0006
import Goldbach.DoubleSieve7Data150SamplesD5Part0007

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0017 : Component → Lanes × Lanes
  | .rough => (⟨16532474727904411960000000, 0⟩, ⟨16532480032193006220000000, 0⟩)
  | .score .first => (⟨6496967980968044277969388, 0⟩, ⟨6496970045232539258616414, 0⟩)
  | .residual .first => (⟨6496967980968044277969388, 0⟩, ⟨6496970045232539258616414, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨6496966327720571487528192, 0⟩, ⟨6496968391984536039315792, 0⟩)
  | .residual .third => (⟨1653247472790441196, 0⟩, ⟨1653248003219300622, 0⟩)
  | .score .fourth => (⟨15075512603254192330039424, 0⟩, ⟨15075517378221205472539968, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨21447692987020583546603844, 0⟩, ⟨21447699885250214655723210, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0017_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0017 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0017_first hr
  · exact w150D5Samples0017_second hr
  · exact w150D5Samples0017_third hr
  · exact w150D5Samples0017_fourth hr
  · exact w150D5Samples0017_fifth hr

theorem w150D5Charge0017_checked :
    blockCheck w150D5Packet0017 w150D5Samples0017 MeshSide.shared 20000000 w150D5Charge0017 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0017_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0017 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0017 b :=
  blockPrices_sound w150D5Charge0017_checked w150D5Charge0017_columns hb

theorem w150D5Charge0017_peak :
    packetPeaks w150D5Packet0017 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0017_checked w150D5Charge0017_columns (by decide)

def w150D5Charge0018 : Component → Lanes × Lanes
  | .rough => (⟨10176627267875729940000000, 0⟩, ⟨10176633482096190840000000, 0⟩)
  | .score .first => (⟨6787267489033598409249866, 0⟩, ⟨6787271702813195567729020, 0⟩)
  | .residual .first => (⟨6787267489033598409249866, 0⟩, ⟨6787271702813195567729020, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨5847885414515979105094334, 0⟩, ⟨5847889054674556802908468, 0⟩)
  | .residual .third => (⟨939382074517619304155532, 0⟩, ⟨939382648138638764820552, 0⟩)
  | .score .fourth => (⟨12624191080227960546111936, 0⟩, ⟨12624199106645861059936896, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨15726024801378353177003592, 0⟩, ⟨15726034346286895957259568, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0018_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0018 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0018_first hr
  · exact w150D5Samples0018_second hr
  · exact w150D5Samples0018_third hr
  · exact w150D5Samples0018_fourth hr
  · exact w150D5Samples0018_fifth hr

theorem w150D5Charge0018_checked :
    blockCheck w150D5Packet0018 w150D5Samples0018 MeshSide.shared 20000000 w150D5Charge0018 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0018_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0018 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0018 b :=
  blockPrices_sound w150D5Charge0018_checked w150D5Charge0018_columns hb

theorem w150D5Charge0018_peak :
    packetPeaks w150D5Packet0018 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0018_checked w150D5Charge0018_columns (by decide)

def w150D5Charge0019 : Component → Lanes × Lanes
  | .rough => (⟨8355435752092013780000000, 0⟩, ⟨8355440546223664160000000, 0⟩)
  | .score .first => (⟨578440968312303649579754, 0⟩, ⟨578441300206681913231888, 0⟩)
  | .residual .first => (⟨578440968312303649579754, 0⟩, ⟨578441300206681913231888, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1349711189542112420778482, 0⟩, ⟨1349711963971277415047504, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨2785154163162140158148032, 0⟩, ⟨2785155761211137358575104, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨9115808814013944146826852, 0⟩, ⟨9115814044427874759018144, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0019_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0019 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0019_first hr
  · exact w150D5Samples0019_second hr
  · exact w150D5Samples0019_third hr
  · exact w150D5Samples0019_fourth hr
  · exact w150D5Samples0019_fifth hr

theorem w150D5Charge0019_checked :
    blockCheck w150D5Packet0019 w150D5Samples0019 MeshSide.shared 20000000 w150D5Charge0019 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0019_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0019 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0019 b :=
  blockPrices_sound w150D5Charge0019_checked w150D5Charge0019_columns hb

theorem w150D5Charge0019_peak :
    packetPeaks w150D5Packet0019 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0019_checked w150D5Charge0019_columns (by decide)

def w150D5Charge0020 : Component → Lanes × Lanes
  | .rough => (⟨7448589837530708500000000, 0⟩, ⟨7448593179863942260000000, 0⟩)
  | .score .first => (⟨2005378627945506377959050, 0⟩, ⟨2005379527799543269900218, 0⟩)
  | .residual .first => (⟨2005378627945506377959050, 0⟩, ⟨2005379527799543269900218, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2005377883086522624888200, 0⟩, ⟨2005378782940225283505992, 0⟩)
  | .residual .third => (⟨744858983753070850, 0⟩, ⟨744859317986394226, 0⟩)
  | .score .fourth => (⟨2482871224339396199422400, 0⟩, ⟨2482872338454039274871744, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨10435101188029662320004150, 0⟩, ⟨10435105870471071922752774, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0020_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0020 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0020_first hr
  · exact w150D5Samples0020_second hr
  · exact w150D5Samples0020_third hr
  · exact w150D5Samples0020_fourth hr
  · exact w150D5Samples0020_fifth hr

theorem w150D5Charge0020_checked :
    blockCheck w150D5Packet0020 w150D5Samples0020 MeshSide.shared 20000000 w150D5Charge0020 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0020_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0020 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0020 b :=
  blockPrices_sound w150D5Charge0020_checked w150D5Charge0020_columns hb

theorem w150D5Charge0020_peak :
    packetPeaks w150D5Packet0020 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0020_checked w150D5Charge0020_columns (by decide)

def w150D5Charge0021 : Component → Lanes × Lanes
  | .rough => (⟨1186408400154915120000000, 0⟩, ⟨1186408975034460020000000, 0⟩)
  | .score .first => (⟨450043017605858245411112, 59447356679978344462594⟩, ⟨450043221733327423417428, 59447320102988106584272⟩)
  | .residual .first => (⟨450043017605858245411112, 0⟩, ⟨450043221733327423417428, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨361509584462279952781560, 17484766697795105666276⟩, ⟨361509748433353101406140, 17484755939702962736288⟩)
  | .residual .third => (⟨106018189083281255365840, 0⟩, ⟨106018239997769427677564, 0⟩)
  | .score .fourth => (⟨319704714193760267568896, 60612415304435129068736⟩, ⟨319704859203263003159424, 60612378010603296992768⟩)
  | .residual .fourth => (⟨60612378010603296992768, 0⟩, ⟨60612415304435129068736, 0⟩)
  | .score .fifth => (⟨1843365249503215590623184, 0⟩, ⟨1843366118338773061133310, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0021_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0021 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0021_first hr
  · exact w150D5Samples0021_second hr
  · exact w150D5Samples0021_third hr
  · exact w150D5Samples0021_fourth hr
  · exact w150D5Samples0021_fifth hr

theorem w150D5Charge0021_checked :
    blockCheck w150D5Packet0021 w150D5Samples0021 MeshSide.shared 20000000 w150D5Charge0021 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0021_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0021 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0021 b :=
  blockPrices_sound w150D5Charge0021_checked w150D5Charge0021_columns hb

theorem w150D5Charge0021_peak :
    packetPeaks w150D5Packet0021 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0021_checked w150D5Charge0021_columns (by decide)

def w150D5Charge0022 : Component → Lanes × Lanes
  | .rough => (⟨1120218822738815400000000, 0⟩, ⟨1120219023826249380000000, 0⟩)
  | .score .first => (⟨55961118379162960087804, 44065707421835893860468⟩, ⟨55961143900216101640206, 44065706390008577922264⟩)
  | .residual .first => (⟨55961118379162960087804, 0⟩, ⟨55961143900216101640206, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨77992320042654011866472, 0⟩, ⟨77992346079564654020364, 0⟩)
  | .residual .third => (⟨40416783159309404, 0⟩, ⟨40416801591372606, 0⟩)
  | .score .fourth => (⟨0, 298723878120041086667328⟩, ⟨0, 298723824496939851930240⟩)
  | .residual .fourth => (⟨298723824496939851930240, 0⟩, ⟨298723878120041086667328, 0⟩)
  | .score .fifth => (⟨1470118418458210706796900, 0⟩, ⟨1470118716997754548181778, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0022_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0022 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0022_first hr
  · exact w150D5Samples0022_second hr
  · exact w150D5Samples0022_third hr
  · exact w150D5Samples0022_fourth hr
  · exact w150D5Samples0022_fifth hr

theorem w150D5Charge0022_checked :
    blockCheck w150D5Packet0022 w150D5Samples0022 MeshSide.shared 20000000 w150D5Charge0022 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0022_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0022 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0022 b :=
  blockPrices_sound w150D5Charge0022_checked w150D5Charge0022_columns hb

theorem w150D5Charge0022_peak :
    packetPeaks w150D5Packet0022 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0022_checked w150D5Charge0022_columns (by decide)

def w150D5Charge0023 : Component → Lanes × Lanes
  | .rough => (⟨3806501871963258260000000, 0⟩, ⟨3806503744587752960000000, 0⟩)
  | .score .first => (⟨10688668537881225724184, 2983727942535499734995300⟩, ⟨10688669097810119862424, 2983726468977431749126524⟩)
  | .residual .first => (⟨10688668537881225724184, 0⟩, ⟨10688669097810119862424, 0⟩)
  | .score .second => (⟨0, 9059816284016238528000000⟩, ⟨0, 9059811793687873008000000⟩)
  | .residual .second => (⟨9059811793687873008000000, 0⟩, ⟨9059816284016238528000000, 0⟩)
  | .score .third => (⟨7773561328313443265032, 3032272636260556346204902⟩, ⟨7773561735533630012552, 3032271134010271190106558⟩)
  | .residual .third => (⟨3035186241219838972565710, 0⟩, ⟨3035187743622832836054774, 0⟩)
  | .score .fourth => (⟨7925580717544716280744230, 8421377758172955391744⟩, ⟨7925584636022570585302586, 8421377317016746690304⟩)
  | .residual .fourth => (⟨1142653932319635903034880, 0⟩, ⟨1142654504612013456242752, 0⟩)
  | .score .fifth => (⟨5974695641212401557257812, 0⟩, ⟨5974698572567701604857556, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0023_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0023 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0023_first hr
  · exact w150D5Samples0023_second hr
  · exact w150D5Samples0023_third hr
  · exact w150D5Samples0023_fourth hr
  · exact w150D5Samples0023_fifth hr

theorem w150D5Charge0023_checked :
    blockCheck w150D5Packet0023 w150D5Samples0023 MeshSide.shared 20000000 w150D5Charge0023 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0023_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0023 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0023 b :=
  blockPrices_sound w150D5Charge0023_checked w150D5Charge0023_columns hb

theorem w150D5Charge0023_peak :
    packetPeaks w150D5Packet0023 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0023_checked w150D5Charge0023_columns (by decide)

def w150D5Charge0024 : Component → Lanes × Lanes
  | .rough => (⟨15952130357852053000000000, 0⟩, ⟨15952152602178371560000000, 0⟩)
  | .score .first => (⟨0, 15154798586906347694241736⟩, ⟨0, 15154777383712014166905244⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 38285166245228091744000000⟩, ⟨0, 38285112858844927200000000⟩)
  | .residual .second => (⟨38285112858844927200000000, 0⟩, ⟨38285166245228091744000000, 0⟩)
  | .score .third => (⟨0, 13182450277990243580054780⟩, ⟨0, 13182431957286820704728142⟩)
  | .residual .third => (⟨13182431957286820704728142, 0⟩, ⟨13182450277990243580054780, 0⟩)
  | .score .fourth => (⟨37734052876074918127911986, 0⟩, ⟨37734106136065246733083164, 0⟩)
  | .residual .fourth => (⟨551076969421762980917952, 0⟩, ⟨551077095838937555982336, 0⟩)
  | .score .fifth => (⟨27135510545509959549871652, 0⟩, ⟨27135548443538391794103720, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0024_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0024 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0024_first hr
  · exact w150D5Samples0024_second hr
  · exact w150D5Samples0024_third hr
  · exact w150D5Samples0024_fourth hr
  · exact w150D5Samples0024_fifth hr

theorem w150D5Charge0024_checked :
    blockCheck w150D5Packet0024 w150D5Samples0024 MeshSide.shared 20000000 w150D5Charge0024 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0024_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0024 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0024 b :=
  blockPrices_sound w150D5Charge0024_checked w150D5Charge0024_columns hb

theorem w150D5Charge0024_peak :
    packetPeaks w150D5Packet0024 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0024_checked w150D5Charge0024_columns (by decide)

def w150D5Charge0025 : Component → Lanes × Lanes
  | .rough => (⟨2319390130802268260000000, 0⟩, ⟨2319391751135208060000000, 0⟩)
  | .score .first => (⟨0, 535247657983697758651842⟩, ⟨0, 535247284058331007947982⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨35679410321144372870406, 0⟩, ⟨35679435246888019107786, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨4174902235444082868, 0⟩, ⟨4174905152043374508, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1070485058617125726596098, 0⟩, ⟨1070485806461215862950638, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0025_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0025 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0025_first hr
  · exact w150D5Samples0025_second hr
  · exact w150D5Samples0025_third hr
  · exact w150D5Samples0025_fourth hr
  · exact w150D5Samples0025_fifth hr

theorem w150D5Charge0025_checked :
    blockCheck w150D5Packet0025 w150D5Samples0025 MeshSide.shared 20000000 w150D5Charge0025 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0025_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0025 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0025 b :=
  blockPrices_sound w150D5Charge0025_checked w150D5Charge0025_columns hb

theorem w150D5Charge0025_peak :
    packetPeaks w150D5Packet0025 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0025_checked w150D5Charge0025_columns (by decide)

def w150D5Charge0026 : Component → Lanes × Lanes
  | .rough => (⟨745703781999053100000000, 0⟩, ⟨745703877256043100000000, 0⟩)
  | .score .first => (⟨79537100478678934284160, 86236544266718159328378⟩, ⟨79537105230772121867880, 86236531118719199178506⟩)
  | .residual .first => (⟨79537100478678934284160, 0⟩, ⟨79537105230772121867880, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨121936277931471041121184, 0⟩, ⟨121936289134866274551936, 0⟩)
  | .residual .third => (⟨19884349685981056, 0⟩, ⟨19884350874008808, 0⟩)
  | .score .fourth => (⟨278074145383148464198318, 0⟩, ⟨278074163226126022161826, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨543481444234909491729810, 0⟩, ⟨543481503156228996388574, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0026_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0026 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0026_first hr
  · exact w150D5Samples0026_second hr
  · exact w150D5Samples0026_third hr
  · exact w150D5Samples0026_fourth hr
  · exact w150D5Samples0026_fifth hr

theorem w150D5Charge0026_checked :
    blockCheck w150D5Packet0026 w150D5Samples0026 MeshSide.shared 20000000 w150D5Charge0026 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0026_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0026 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0026 b :=
  blockPrices_sound w150D5Charge0026_checked w150D5Charge0026_columns hb

theorem w150D5Charge0026_peak :
    packetPeaks w150D5Packet0026 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0026_checked w150D5Charge0026_columns (by decide)

def w150D5Charge0027 : Component → Lanes × Lanes
  | .rough => (⟨1799836327438375740000000, 0⟩, ⟨1799836509111649500000000, 0⟩)
  | .score .first => (⟨171665544913397185617182, 0⟩, ⟨171665563430101900730350, 0⟩)
  | .residual .first => (⟨171665544913397185617182, 0⟩, ⟨171665563430101900730350, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨316082206027919046910666, 0⟩, ⟨316082238573097659737366, 0⟩)
  | .residual .third => (⟨23532067925133820, 0⟩, ⟨23532070894929392, 0⟩)
  | .score .fourth => (⟨1319883153165654017130474, 0⟩, ⟨1319883286393042397247450, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1971911072647396088536398, 0⟩, ⟨1971911273884877592588990, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0027_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0027 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0027_first hr
  · exact w150D5Samples0027_second hr
  · exact w150D5Samples0027_third hr
  · exact w150D5Samples0027_fourth hr
  · exact w150D5Samples0027_fifth hr

theorem w150D5Charge0027_checked :
    blockCheck w150D5Packet0027 w150D5Samples0027 MeshSide.shared 20000000 w150D5Charge0027 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0027_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0027 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0027 b :=
  blockPrices_sound w150D5Charge0027_checked w150D5Charge0027_columns hb

theorem w150D5Charge0027_peak :
    packetPeaks w150D5Packet0027 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0027_checked w150D5Charge0027_columns (by decide)

def w150D5Charge0028 : Component → Lanes × Lanes
  | .rough => (⟨2373262555325966720000000, 0⟩, ⟨2373263657501413900000000, 0⟩)
  | .score .first => (⟨0, 620703139656554041264610⟩, ⟨0, 620702851393697803352128⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 182562357547833263691940⟩, ⟨0, 182562272763427859549312⟩)
  | .residual .third => (⟨182562272763427859549312, 0⟩, ⟨182562357547833263691940, 0⟩)
  | .score .fourth => (⟨316439200140643305207872, 0⟩, ⟨316439347099316772497890, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1880351348791373051039680, 0⟩, ⟨1880352222052143992160350, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0028_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0028 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0028_first hr
  · exact w150D5Samples0028_second hr
  · exact w150D5Samples0028_third hr
  · exact w150D5Samples0028_fourth hr
  · exact w150D5Samples0028_fifth hr

theorem w150D5Charge0028_checked :
    blockCheck w150D5Packet0028 w150D5Samples0028 MeshSide.shared 20000000 w150D5Charge0028 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0028_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0028 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0028 b :=
  blockPrices_sound w150D5Charge0028_checked w150D5Charge0028_columns hb

theorem w150D5Charge0028_peak :
    packetPeaks w150D5Packet0028 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0028_checked w150D5Charge0028_columns (by decide)

def w150D5Charge0029 : Component → Lanes × Lanes
  | .rough => (⟨676585345301523160000000, 0⟩, ⟨676585516766342340000000, 0⟩)
  | .score .first => (⟨0, 41637005043249030969366⟩, ⟨0, 41636994491321205114084⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨20816974928633674129932, 0⟩, ⟨20816980204211791214418, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨90212574674313120690916, 0⟩, ⟨90212597536591932538134, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨785893458810419289444860, 0⟩, ⟨785893657976837458936890, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0029_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0029 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0029_first hr
  · exact w150D5Samples0029_second hr
  · exact w150D5Samples0029_third hr
  · exact w150D5Samples0029_fourth hr
  · exact w150D5Samples0029_fifth hr

theorem w150D5Charge0029_checked :
    blockCheck w150D5Packet0029 w150D5Samples0029 MeshSide.shared 20000000 w150D5Charge0029 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0029_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0029 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0029 b :=
  blockPrices_sound w150D5Charge0029_checked w150D5Charge0029_columns hb

theorem w150D5Charge0029_peak :
    packetPeaks w150D5Packet0029 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0029_checked w150D5Charge0029_columns (by decide)

def w150D5Charge0030 : Component → Lanes × Lanes
  | .rough => (⟨6061248229020712400000000, 0⟩, ⟨6061250292170205320000000, 0⟩)
  | .score .first => (⟨2411336513868377942255176, 0⟩, ⟨2411337335475865680347060, 0⟩)
  | .residual .first => (⟨2411336513868377942255176, 0⟩, ⟨2411337335475865680347060, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2411335907743555040183936, 0⟩, ⟨2411336729350836463326528, 0⟩)
  | .residual .third => (⟨606124822902071240, 0⟩, ⟨606125029217020532, 0⟩)
  | .score .fourth => (⟨5616940908660660421925240, 0⟩, ⟨5616942823108192279362732, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨7905350100969049951080136, 0⟩, ⟨7905352791097220574931188, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0030_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0030 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0030_first hr
  · exact w150D5Samples0030_second hr
  · exact w150D5Samples0030_third hr
  · exact w150D5Samples0030_fourth hr
  · exact w150D5Samples0030_fifth hr

theorem w150D5Charge0030_checked :
    blockCheck w150D5Packet0030 w150D5Samples0030 MeshSide.shared 20000000 w150D5Charge0030 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0030_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0030 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0030 b :=
  blockPrices_sound w150D5Charge0030_checked w150D5Charge0030_columns hb

theorem w150D5Charge0030_peak :
    packetPeaks w150D5Packet0030 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0030_checked w150D5Charge0030_columns (by decide)

def w150D5Charge0031 : Component → Lanes × Lanes
  | .rough => (⟨3271180771985329720000000, 0⟩, ⟨3271183893839894400000000, 0⟩)
  | .score .first => (⟨2255281922949273778315948, 0⟩, ⟨2255284133995117223369016, 0⟩)
  | .residual .first => (⟨2255281922949273778315948, 0⟩, ⟨2255284133995117223369016, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1953326422485006359588132, 0⟩, ⟨1953328345359323019072696, 0⟩)
  | .residual .third => (⟨301955500464267418727816, 0⟩, ⟨301955788635794204296320, 0⟩)
  | .score .fourth => (⟨4395526536406949616749172, 0⟩, ⟨4395531000681840211813440, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨5212532785126528450259276, 0⟩, ⟨5212537708422682808055576, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0031_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0031 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0031_first hr
  · exact w150D5Samples0031_second hr
  · exact w150D5Samples0031_third hr
  · exact w150D5Samples0031_fourth hr
  · exact w150D5Samples0031_fifth hr

theorem w150D5Charge0031_checked :
    blockCheck w150D5Packet0031 w150D5Samples0031 MeshSide.shared 20000000 w150D5Charge0031 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0031_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0031 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0031 b :=
  blockPrices_sound w150D5Charge0031_checked w150D5Charge0031_columns hb

theorem w150D5Charge0031_peak :
    packetPeaks w150D5Packet0031 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0031_checked w150D5Charge0031_columns (by decide)

def w150D5Charge0032 : Component → Lanes × Lanes
  | .rough => (⟨3455325559375494020000000, 0⟩, ⟨3455328742417581880000000, 0⟩)
  | .score .first => (⟨239209769747673888158786, 0⟩, ⟨239209990107449501245084, 0⟩)
  | .residual .first => (⟨239209769747673888158786, 0⟩, ⟨239209990107449501245084, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨558162579352283239959338, 0⟩, ⟨558163093531034682391372, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨1151781290866986236706102, 0⟩, ⟨1151782351886638897727988, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3618858170851949588330354, 0⟩, ⟨3618861504540098469942076, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0032_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0032 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0032_first hr
  · exact w150D5Samples0032_second hr
  · exact w150D5Samples0032_third hr
  · exact w150D5Samples0032_fourth hr
  · exact w150D5Samples0032_fifth hr

theorem w150D5Charge0032_checked :
    blockCheck w150D5Packet0032 w150D5Samples0032 MeshSide.shared 20000000 w150D5Charge0032 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0032_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0032 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0032 b :=
  blockPrices_sound w150D5Charge0032_checked w150D5Charge0032_columns hb

theorem w150D5Charge0032_peak :
    packetPeaks w150D5Packet0032 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0032_checked w150D5Charge0032_columns (by decide)

def w150D5ChargePage002 : Component → Lanes × Lanes
  | .rough => (⟨85280919739360629080000000, 0⟩, ⟨85280975826201975900000000, 0⟩)
  | .score .first => (⟨21541778722739756874612410, 19525863940493880657774294⟩, ⟨21541789739022620081956988, 19525840540244511816131004⟩)
  | .residual .first => (⟨21541778722739756874612410, 0⟩, ⟨21541789739022620081956988, 0⟩)
  | .score .second => (⟨0, 47344982529244330272000000⟩, ⟨0, 47344924652532800208000000⟩)
  | .residual .second => (⟨47344924652532800208000000, 0⟩, ⟨47344982529244330272000000, 0⟩)
  | .score .third => (⟨21564556059488445820965866, 16414770038496428295617898⟩, ⟨21564566961219304835618914, 16414750120000222717120300⟩)
  | .residual .third => (⟨17747539323399735731099918, 0⟩, ⟨17747560143998685859622116, 0⟩)
  | .score .fourth => (⟨92115929362997674536637866, 367757671182649171127808⟩, ⟨92116009960660224044192854, 367757579824559895613312⟩)
  | .residual .fourth => (⟨2053067104248942032875840, 0⟩, ⟨2053067893875427227961152, 0⟩)
  | .score .fifth => (⟨116137181085175082232004598, 0⟩, ⟨116137262465469984058984342, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D5ChargePage002_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page002.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage002 b := by
  have h1 := w150D5Charge0017_price hb
  have h2 := w150D5Charge0018_price hb
  have h3 := w150D5Charge0019_price hb
  have h4 := w150D5Charge0020_price hb
  have h5 := w150D5Charge0021_price hb
  have h6 := w150D5Charge0022_price hb
  have h7 := w150D5Charge0023_price hb
  have h8 := w150D5Charge0024_price hb
  have h9 := w150D5Charge0025_price hb
  have h10 := w150D5Charge0026_price hb
  have h11 := w150D5Charge0027_price hb
  have h12 := w150D5Charge0028_price hb
  have h13 := w150D5Charge0029_price hb
  have h14 := w150D5Charge0030_price hb
  have h15 := w150D5Charge0031_price hb
  have h16 := w150D5Charge0032_price hb
  simp only [w150D5Page002, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage002_peak :
    packetPeaks (w150D5Page002.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page002, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0017_peak, w150D5Charge0018_peak, w150D5Charge0019_peak, w150D5Charge0020_peak, w150D5Charge0021_peak, w150D5Charge0022_peak, w150D5Charge0023_peak, w150D5Charge0024_peak, w150D5Charge0025_peak, w150D5Charge0026_peak, w150D5Charge0027_peak, w150D5Charge0028_peak, w150D5Charge0029_peak, w150D5Charge0030_peak, w150D5Charge0031_peak, w150D5Charge0032_peak]


end Goldbach.DS7.Finite
