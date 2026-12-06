import Goldbach.DoubleSieve7Data150DegreeD3Page001
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD3Part0001
import Goldbach.DoubleSieve7Data150SamplesD3Part0002

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D3Charge0001 : Component → Lanes × Lanes
  | .rough => (⟨84199931635254272088900000000, 0⟩, ⟨84199962991407881772080000000, 0⟩)
  | .score .first => (⟨0, 7376869840494006464422663794⟩, ⟨0, 7376868247881159437026973486⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7403602059585011998200000000⟩, ⟨0, 7403599737808836667608000000⟩)
  | .residual .second => (⟨7403599737808836667608000000, 0⟩, ⟨7403602059585011998200000000, 0⟩)
  | .score .third => (⟨1157572788659461775695296956, 5444041146957702914334⟩, ⟨1157572861718504939977374732, 5444038926288739381480⟩)
  | .residual .third => (⟨5444038926288739381480, 0⟩, ⟨5444041146957702914334, 0⟩)
  | .score .fourth => (⟨7403607956323765829509362542, 0⟩, ⟨7403610278103036656884434402, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 2040178018338295129484⟩, ⟨0, 2040177256617856995040⟩)
  | .residual .fifth => (⟨7484216182906596376520, 0⟩, ⟨7484219165295998043818, 0⟩)

private theorem w150D3Charge0001_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0001 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0001_first hr
  · exact w150D3Samples0001_second hr
  · exact w150D3Samples0001_third hr
  · exact w150D3Samples0001_fourth hr
  · exact w150D3Samples0001_fifth hr

theorem w150D3Charge0001_checked :
    blockCheck w150D3Packet0001 w150D3Samples0001 MeshSide.shared 20000000 w150D3Charge0001 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0001 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0001 b :=
  blockPrices_sound w150D3Charge0001_checked w150D3Charge0001_columns hb

theorem w150D3Charge0001_peak :
    packetPeaks w150D3Packet0001 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0001_checked w150D3Charge0001_columns (by decide)

def w150D3Charge0002 : Component → Lanes × Lanes
  | .rough => (⟨16503779965313718904440000000, 0⟩, ⟨16503786500579244094440000000, 0⟩)
  | .score .first => (⟨0, 3117413389264577939412381930⟩, ⟨0, 3117411645698161273301115884⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1309133723849247367440000000⟩, ⟨0, 1309133225299165609464000000⟩)
  | .residual .second => (⟨1309133225299165609464000000, 0⟩, ⟨1309133723849247367440000000, 0⟩)
  | .score .third => (⟨3359007708851199276443968846, 242618399260601615956⟩, ⟨3359009582915743540508237602, 242618382932059154722⟩)
  | .residual .third => (⟨242618382932059154722, 0⟩, ⟨242618399260601615956, 0⟩)
  | .score .fourth => (⟨2571729078177023687199890444, 0⟩, ⟨2571729728481399023204409444, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 727749008970210666006⟩, ⟨0, 727748913536281011002⟩)
  | .residual .fifth => (⟨970367296468340165724, 0⟩, ⟨970367408230812281962, 0⟩)

private theorem w150D3Charge0002_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0002 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0002_first hr
  · exact w150D3Samples0002_second hr
  · exact w150D3Samples0002_third hr
  · exact w150D3Samples0002_fourth hr
  · exact w150D3Samples0002_fifth hr

theorem w150D3Charge0002_checked :
    blockCheck w150D3Packet0002 w150D3Samples0002 MeshSide.shared 20000000 w150D3Charge0002 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0002_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0002 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0002 b :=
  blockPrices_sound w150D3Charge0002_checked w150D3Charge0002_columns hb

theorem w150D3Charge0002_peak :
    packetPeaks w150D3Packet0002 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0002_checked w150D3Charge0002_columns (by decide)

def w150D3Charge0003 : Component → Lanes × Lanes
  | .rough => (⟨30977721224335831028880000000, 0⟩, ⟨30977734851906899829540000000, 0⟩)
  | .score .first => (⟨0, 2665779845503433107338455624⟩, ⟨0, 2665778659355966277593922364⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨6111949535922547475569123670, 0⟩, ⟨6111952435674948946890803518, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨2277011008078382615991102888, 0⟩, ⟨2277012611652020863041982954, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1343502216380348702602435440, 1890507088631000891888⟩, ⟨1343502631065193385904739440, 1890506291205886095442⟩)
  | .residual .fifth => (⟨1890506291205886095442, 0⟩, ⟨1890507088631000891888, 0⟩)

private theorem w150D3Charge0003_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0003 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0003_first hr
  · exact w150D3Samples0003_second hr
  · exact w150D3Samples0003_third hr
  · exact w150D3Samples0003_fourth hr
  · exact w150D3Samples0003_fifth hr

theorem w150D3Charge0003_checked :
    blockCheck w150D3Packet0003 w150D3Samples0003 MeshSide.shared 20000000 w150D3Charge0003 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0003_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0003 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0003 b :=
  blockPrices_sound w150D3Charge0003_checked w150D3Charge0003_columns hb

theorem w150D3Charge0003_peak :
    packetPeaks w150D3Packet0003 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0003_checked w150D3Charge0003_columns (by decide)

def w150D3Charge0004 : Component → Lanes × Lanes
  | .rough => (⟨3947644574439548838400000000, 0⟩, ⟨3947644785637031988740000000, 0⟩)
  | .score .first => (⟨0, 713739256698522465114340078⟩, ⟨0, 713739222720794487699123166⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 475012924469375591304000000⟩, ⟨0, 475012903689893155944000000⟩)
  | .residual .second => (⟨475012903689893155944000000, 0⟩, ⟨475012924469375591304000000, 0⟩)
  | .score .third => (⟨324268524243736997151263262, 96809654752255007268⟩, ⟨324268546215926755313629386, 96809648800888543960⟩)
  | .residual .third => (⟨96809648800888543960, 0⟩, ⟨96809654752255007268, 0⟩)
  | .score .fourth => (⟨475012898820696864212967660, 228312040250377703044⟩, ⟨475012919600179098691259920, 228312026767463826798⟩)
  | .residual .fourth => (⟨267896435408288256460, 0⟩, ⟨267896450622825668986, 0⟩)
  | .score .fifth => (⟨7835688964333125343415362, 38121973676545984886⟩, ⟨7835690881125544017749782, 38121971689706135684⟩)
  | .residual .fifth => (⟨125528011286883205938, 0⟩, ⟨125528015500178899866, 0⟩)

private theorem w150D3Charge0004_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0004 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0004_first hr
  · exact w150D3Samples0004_second hr
  · exact w150D3Samples0004_third hr
  · exact w150D3Samples0004_fourth hr
  · exact w150D3Samples0004_fifth hr

theorem w150D3Charge0004_checked :
    blockCheck w150D3Packet0004 w150D3Samples0004 MeshSide.shared 20000000 w150D3Charge0004 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0004_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0004 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0004 b :=
  blockPrices_sound w150D3Charge0004_checked w150D3Charge0004_columns hb

theorem w150D3Charge0004_peak :
    packetPeaks w150D3Packet0004 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0004_checked w150D3Charge0004_columns (by decide)

def w150D3Charge0005 : Component → Lanes × Lanes
  | .rough => (⟨2653354905531435478920000000, 0⟩, ⟨2653355562152141042640000000, 0⟩)
  | .score .first => (⟨0, 314334092089813856435100948⟩, ⟨0, 314334062481926912094474628⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 157806849500245246728000000⟩, ⟨0, 157806846397468825320000000⟩)
  | .residual .second => (⟨157806846397468825320000000, 0⟩, ⟨157806849500245246728000000, 0⟩)
  | .score .third => (⟨394790146073138927392423964, 90193109573299111804⟩, ⟨394790235965391673724628198, 90193086564905939802⟩)
  | .residual .third => (⟨90193086564905939802, 0⟩, ⟨90193109573299111804, 0⟩)
  | .score .fourth => (⟨346108512791407080007361148, 89701934324616288204⟩, ⟨346108517819592794516142390, 89701893526906506838⟩)
  | .residual .fourth => (⟨89701893526906506838, 0⟩, ⟨89701934324616288204, 0⟩)
  | .score .fifth => (⟨243025561171882418869327934, 26342945174094699754⟩, ⟨243025600799903474509628478, 26342944617645459230⟩)
  | .residual .fifth => (⟨88668627324028082140, 0⟩, ⟨88668628641076004570, 0⟩)

private theorem w150D3Charge0005_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0005 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0005_first hr
  · exact w150D3Samples0005_second hr
  · exact w150D3Samples0005_third hr
  · exact w150D3Samples0005_fourth hr
  · exact w150D3Samples0005_fifth hr

theorem w150D3Charge0005_checked :
    blockCheck w150D3Packet0005 w150D3Samples0005 MeshSide.shared 20000000 w150D3Charge0005 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0005_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0005 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0005 b :=
  blockPrices_sound w150D3Charge0005_checked w150D3Charge0005_columns hb

theorem w150D3Charge0005_peak :
    packetPeaks w150D3Packet0005 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0005_checked w150D3Charge0005_columns (by decide)

def w150D3Charge0006 : Component → Lanes × Lanes
  | .rough => (⟨4750236494307217127720000000, 0⟩, ⟨4750238820561073731240000000, 0⟩)
  | .score .first => (⟨0, 122628425194176656668962700⟩, ⟨0, 122628381737974884336202014⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨201767585971673367547521220, 22264703341318361184⟩, ⟨201767651423370010233730780, 22264703186796364404⟩)
  | .residual .third => (⟨22264703186796364404, 0⟩, ⟨22264703341318361184, 0⟩)
  | .score .fourth => (⟨60955598833681410772881608, 0⟩, ⟨60955612182838479085361202, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨170800667908464274130437432, 68709922749863549142⟩, ⟨170800741282013569214010388, 68709892648083911548⟩)
  | .residual .fifth => (⟨90974595834880275952, 0⟩, ⟨90974626091181910326, 0⟩)

private theorem w150D3Charge0006_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0006 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0006_first hr
  · exact w150D3Samples0006_second hr
  · exact w150D3Samples0006_third hr
  · exact w150D3Samples0006_fourth hr
  · exact w150D3Samples0006_fifth hr

theorem w150D3Charge0006_checked :
    blockCheck w150D3Packet0006 w150D3Samples0006 MeshSide.shared 20000000 w150D3Charge0006 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0006_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0006 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0006 b :=
  blockPrices_sound w150D3Charge0006_checked w150D3Charge0006_columns hb

theorem w150D3Charge0006_peak :
    packetPeaks w150D3Packet0006 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0006_checked w150D3Charge0006_columns (by decide)

def w150D3Charge0007 : Component → Lanes × Lanes
  | .rough => (⟨17822720387612836722420000000, 0⟩, ⟨17822723791392912657200000000, 0⟩)
  | .score .first => (⟨0, 6257886163985745541784227422⟩, ⟨0, 6257885195981404200829319394⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4270729952565234123840000000⟩, ⟨0, 4270729441539997553736000000⟩)
  | .residual .second => (⟨4270729441539997553736000000, 0⟩, ⟨4270729952565234123840000000, 0⟩)
  | .score .third => (⟨1727035563515125422959506548, 0⟩, ⟨1727035914149673294858772156, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨4270731223812036315019672242, 0⟩, ⟨4270731734837613263131265720, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨381170662509226516799308032, 0⟩, ⟨381170731882973641758958752, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D3Charge0007_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0007 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0007_first hr
  · exact w150D3Samples0007_second hr
  · exact w150D3Samples0007_third hr
  · exact w150D3Samples0007_fourth hr
  · exact w150D3Samples0007_fifth hr

theorem w150D3Charge0007_checked :
    blockCheck w150D3Packet0007 w150D3Samples0007 MeshSide.shared 20000000 w150D3Charge0007 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0007_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0007 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0007 b :=
  blockPrices_sound w150D3Charge0007_checked w150D3Charge0007_columns hb

theorem w150D3Charge0007_peak :
    packetPeaks w150D3Packet0007 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0007_checked w150D3Charge0007_columns (by decide)

def w150D3Charge0008 : Component → Lanes × Lanes
  | .rough => (⟨14574678731615079214380000000, 0⟩, ⟨14574683001963366613560000000, 0⟩)
  | .score .first => (⟨0, 2659195238513077507140950030⟩, ⟨0, 2659194521280959405861899080⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2221502946759895036288000000⟩, ⟨0, 2221502744951871192176000000⟩)
  | .residual .second => (⟨2221502744951871192176000000, 0⟩, ⟨2221502946759895036288000000, 0⟩)
  | .score .third => (⟨902047825819047457553965200, 890281312337013547486⟩, ⟨902048330691190774147114940, 890281087445066439794⟩)
  | .residual .third => (⟨890281087445066439794, 0⟩, ⟨890281312337013547486, 0⟩)
  | .score .fourth => (⟨2528760214960852316942621764, 0⟩, ⟨2528760609555452957861034844, 0⟩)
  | .residual .fourth => (⟨740500729858728318069400652, 0⟩, ⟨740500797128052782104746976, 0⟩)
  | .score .fifth => (⟨345329824824337186984768980, 0⟩, ⟨345329856195142233522174240, 0⟩)
  | .residual .fifth => (⟨612593244326082540772, 0⟩, ⟨612593443992026667950, 0⟩)

private theorem w150D3Charge0008_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0008 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0008_first hr
  · exact w150D3Samples0008_second hr
  · exact w150D3Samples0008_third hr
  · exact w150D3Samples0008_fourth hr
  · exact w150D3Samples0008_fifth hr

theorem w150D3Charge0008_checked :
    blockCheck w150D3Packet0008 w150D3Samples0008 MeshSide.shared 20000000 w150D3Charge0008 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0008_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0008 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0008 b :=
  blockPrices_sound w150D3Charge0008_checked w150D3Charge0008_columns hb

theorem w150D3Charge0008_peak :
    packetPeaks w150D3Packet0008 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0008_checked w150D3Charge0008_columns (by decide)

def w150D3Charge0009 : Component → Lanes × Lanes
  | .rough => (⟨11747564557503135558320000000, 0⟩, ⟨11747568807889888837880000000, 0⟩)
  | .score .first => (⟨0, 3215472668838304250352125068⟩, ⟨0, 3215471514871905362071637708⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 544389817381824688992000000⟩, ⟨0, 544389777881061166800000000⟩)
  | .residual .second => (⟨544389777881061166800000000, 0⟩, ⟨544389817381824688992000000, 0⟩)
  | .score .third => (⟨2955784398373301368819394648, 0⟩, ⟨2955784932962581352409355904, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨1141373296899251770091052736, 0⟩, ⟨1141373378259197881984401540, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨556801772317545712599278580, 0⟩, ⟨556801811359271849250905520, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D3Charge0009_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0009 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0009_first hr
  · exact w150D3Samples0009_second hr
  · exact w150D3Samples0009_third hr
  · exact w150D3Samples0009_fourth hr
  · exact w150D3Samples0009_fifth hr

theorem w150D3Charge0009_checked :
    blockCheck w150D3Packet0009 w150D3Samples0009 MeshSide.shared 20000000 w150D3Charge0009 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0009_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0009 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0009 b :=
  blockPrices_sound w150D3Charge0009_checked w150D3Charge0009_columns hb

theorem w150D3Charge0009_peak :
    packetPeaks w150D3Packet0009 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0009_checked w150D3Charge0009_columns (by decide)

def w150D3Charge0010 : Component → Lanes × Lanes
  | .rough => (⟨12651019493189309980300000000, 0⟩, ⟨12651023166630553528480000000, 0⟩)
  | .score .first => (⟨0, 1710032869277070943324673388⟩, ⟨0, 1710032061974741257160251558⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 993592206727444890624000000⟩, ⟨0, 993591769566450434400000000⟩)
  | .residual .second => (⟨993591769566450434400000000, 0⟩, ⟨993592206727444890624000000, 0⟩)
  | .score .third => (⟨1091349437917061583924203444, 385729472374906632126⟩, ⟨1091349899546159054924099048, 385729401918443251068⟩)
  | .residual .third => (⟨385729401918443251068, 0⟩, ⟨385729472374906632126, 0⟩)
  | .score .fourth => (⟨525306280775315377968000000, 0⟩, ⟨525306512316312160768000000, 0⟩)
  | .residual .fourth => (⟨468285488791135056432000000, 0⟩, ⟨468285694411132729856000000, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨385729401918443251068, 0⟩, ⟨385729472374906632126, 0⟩)

private theorem w150D3Charge0010_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0010 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0010_first hr
  · exact w150D3Samples0010_second hr
  · exact w150D3Samples0010_third hr
  · exact w150D3Samples0010_fourth hr
  · exact w150D3Samples0010_fifth hr

theorem w150D3Charge0010_checked :
    blockCheck w150D3Packet0010 w150D3Samples0010 MeshSide.shared 20000000 w150D3Charge0010 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0010_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0010 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0010 b :=
  blockPrices_sound w150D3Charge0010_checked w150D3Charge0010_columns hb

theorem w150D3Charge0010_peak :
    packetPeaks w150D3Packet0010 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0010_checked w150D3Charge0010_columns (by decide)

def w150D3Charge0011 : Component → Lanes × Lanes
  | .rough => (⟨10796464203292717314580000000, 0⟩, ⟨10796466003138678894680000000, 0⟩)
  | .score .first => (⟨156593590452357526114, 5492269263983213011724631912⟩, ⟨156593597230281931280, 5492268479457303222833293490⟩)
  | .residual .first => (⟨156593590452357526114, 0⟩, ⟨156593597230281931280, 0⟩)
  | .score .second => (⟨0, 5822617953038450542896000000⟩, ⟨0, 5822617302368297319792000000⟩)
  | .residual .second => (⟨5822617302368297319792000000, 0⟩, ⟨5822617953038450542896000000, 0⟩)
  | .score .third => (⟨1065803114752939832667754548, 767485206052268487668⟩, ⟨1065803569938736654034924198, 767485124001755525068⟩)
  | .residual .third => (⟨826947686100949987044, 0⟩, ⟨826947769269725731742, 0⟩)
  | .score .fourth => (⟨6495099609895540040188000000, 0⟩, ⟨6495100623957986492744000000, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1374504663978476943476716, 0⟩, ⟨1374504794013881774580988, 0⟩)
  | .residual .fifth => (⟨826947686100949987044, 0⟩, ⟨826947769269725731742, 0⟩)

private theorem w150D3Charge0011_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0011 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0011_first hr
  · exact w150D3Samples0011_second hr
  · exact w150D3Samples0011_third hr
  · exact w150D3Samples0011_fourth hr
  · exact w150D3Samples0011_fifth hr

theorem w150D3Charge0011_checked :
    blockCheck w150D3Packet0011 w150D3Samples0011 MeshSide.shared 20000000 w150D3Charge0011 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0011_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0011 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0011 b :=
  blockPrices_sound w150D3Charge0011_checked w150D3Charge0011_columns hb

theorem w150D3Charge0011_peak :
    packetPeaks w150D3Packet0011 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0011_checked w150D3Charge0011_columns (by decide)

def w150D3Charge0012 : Component → Lanes × Lanes
  | .rough => (⟨19073955949950107293760000000, 0⟩, ⟨19073962560379493601020000000, 0⟩)
  | .score .first => (⟨1257956299628837102490, 1789697612363078501611060592⟩, ⟨1257956652382922106102, 1789696388571308397657456758⟩)
  | .residual .first => (⟨1257956299628837102490, 0⟩, ⟨1257956652382922106102, 0⟩)
  | .score .second => (⟨0, 1102244602415918842016000000⟩, ⟨0, 1102242796356457088192000000⟩)
  | .residual .second => (⟨1102242796356457088192000000, 0⟩, ⟨1102244602415918842016000000, 0⟩)
  | .score .third => (⟨8443533112659107109304202876, 0⟩, ⟨8443536046158261717938692204, 0⟩)
  | .residual .third => (⟨381206445965848592278, 0⟩, ⟨381206509978834278390, 0⟩)
  | .score .fourth => (⟨2943749683244718221944000000, 0⟩, ⟨2943752548262678673520000000, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨381206445965848592278, 0⟩, ⟨381206509978834278390, 0⟩)

private theorem w150D3Charge0012_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0012 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0012_first hr
  · exact w150D3Samples0012_second hr
  · exact w150D3Samples0012_third hr
  · exact w150D3Samples0012_fourth hr
  · exact w150D3Samples0012_fifth hr

theorem w150D3Charge0012_checked :
    blockCheck w150D3Packet0012 w150D3Samples0012 MeshSide.shared 20000000 w150D3Charge0012 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0012_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0012 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0012 b :=
  blockPrices_sound w150D3Charge0012_checked w150D3Charge0012_columns hb

theorem w150D3Charge0012_peak :
    packetPeaks w150D3Packet0012 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0012_checked w150D3Charge0012_columns (by decide)

def w150D3Charge0013 : Component → Lanes × Lanes
  | .rough => (⟨8723597882394524006500000000, 0⟩, ⟨8723603682915589440340000000, 0⟩)
  | .score .first => (⟨642281860928382080978516, 2382497577345903961693297642⟩, ⟨642281865486451864671728, 2382495895954863076416223226⟩)
  | .residual .first => (⟨642281860928382080978516, 0⟩, ⟨642281865486451864671728, 0⟩)
  | .score .second => (⟨0, 4579662074947450698016000000⟩, ⟨0, 4579658556808408660320000000⟩)
  | .residual .second => (⟨4579658556808408660320000000, 0⟩, ⟨4579662074947450698016000000, 0⟩)
  | .score .third => (⟨3791767801945028831445917816, 0⟩, ⟨3791770225541505718584205592, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨3746324044259458966488000000, 0⟩, ⟨3746326791658766037520000000, 0⟩)
  | .residual .fourth => (⟨943532793131701000456000000, 0⟩, ⟨943533617366567915672000000, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D3Charge0013_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D3Samples0013 := by
  intro row hr i hi
  cases i
  · exact w150D3Samples0013_first hr
  · exact w150D3Samples0013_second hr
  · exact w150D3Samples0013_third hr
  · exact w150D3Samples0013_fourth hr
  · exact w150D3Samples0013_fifth hr

theorem w150D3Charge0013_checked :
    blockCheck w150D3Packet0013 w150D3Samples0013 MeshSide.shared 20000000 w150D3Charge0013 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D3Charge0013_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D3Packet0013 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3Charge0013 b :=
  blockPrices_sound w150D3Charge0013_checked w150D3Charge0013_columns hb

theorem w150D3Charge0013_peak :
    packetPeaks w150D3Packet0013 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D3Charge0013_checked w150D3Charge0013_columns (by decide)

def w150D3ChargePage001 : Component → Lanes × Lanes
  | .rough => (⟨238422670004739733557520000000, 0⟩, ⟨238422754526554756031840000000, 0⟩)
  | .score .first => (⟨643696410818463275607120, 37817816243550924207022871128⟩, ⟨643696415736065068709110, 37817804277968468194881892756⟩)
  | .residual .first => (⟨643696410818463275607120, 0⟩, ⟨643696415736065068709110, 0⟩)
  | .score .second => (⟨0, 28880295111240099026344000000⟩, ⟨0, 28880285102667907673752000000⟩)
  | .residual .second => (⟨28880285102667907673752000000, 0⟩, ⟨28880295111240099026344000000, 0⟩)
  | .score .third => (⟨31526677544703369426474542998, 7939423004649365677826⟩, ⟨31526690232901994433545568258, 7939420361138654600298⟩)
  | .residual .third => (⟨8380089369203697654552, 0⟩, ⟨8380092077845657200290, 0⟩)
  | .score .fourth => (⟨34785769406872130496334913032, 318013974574993991248⟩, ⟨34785781866687074382952292416, 318013920294370333636⟩)
  | .residual .fourth => (⟨2152319369379893310152163950, 0⟩, ⟨2152320466504138375074704166, 0⟩)
  | .score .fifth => (⟨3049840898740116414272448476, 4791608957540010921160⟩, ⟨3049841568259637579952747588, 4791607270315459607946⟩)
  | .residual .fifth => (⟨12856737783337938572878, 0⟩, ⟨12856742128005741342638, 0⟩)

theorem w150D3ChargePage001_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D3Page001.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D3ChargePage001 b := by
  have h1 := w150D3Charge0001_price hb
  have h2 := w150D3Charge0002_price hb
  have h3 := w150D3Charge0003_price hb
  have h4 := w150D3Charge0004_price hb
  have h5 := w150D3Charge0005_price hb
  have h6 := w150D3Charge0006_price hb
  have h7 := w150D3Charge0007_price hb
  have h8 := w150D3Charge0008_price hb
  have h9 := w150D3Charge0009_price hb
  have h10 := w150D3Charge0010_price hb
  have h11 := w150D3Charge0011_price hb
  have h12 := w150D3Charge0012_price hb
  have h13 := w150D3Charge0013_price hb
  simp only [w150D3Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D3ChargePage001_peak :
    packetPeaks (w150D3Page001.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D3Page001, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D3Charge0001_peak, w150D3Charge0002_peak, w150D3Charge0003_peak, w150D3Charge0004_peak, w150D3Charge0005_peak, w150D3Charge0006_peak, w150D3Charge0007_peak, w150D3Charge0008_peak, w150D3Charge0009_peak, w150D3Charge0010_peak, w150D3Charge0011_peak, w150D3Charge0012_peak, w150D3Charge0013_peak]


end Goldbach.DS7.Finite
