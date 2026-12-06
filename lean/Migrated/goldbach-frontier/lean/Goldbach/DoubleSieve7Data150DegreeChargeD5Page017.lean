import Goldbach.DoubleSieve7Data150DegreeD5Page017
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0052
import Goldbach.DoubleSieve7Data150SamplesD5Part0053
import Goldbach.DoubleSieve7Data150SamplesD5Part0054
import Goldbach.DoubleSieve7Data150SamplesD5Part0055

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0257 : Component → Lanes × Lanes
  | .rough => (⟨32237233801604600000000, 0⟩, ⟨32237234636756860000000, 0⟩)
  | .score .first => (⟨7577878030055971376448, 3650427586398622567440⟩, ⟨7577878216058255611968, 3650427486672149596896⟩)
  | .residual .first => (⟨7577878030055971376448, 0⟩, ⟨7577878216058255611968, 0⟩)
  | .score .second => (⟨1791020877094240000000, 0⟩, ⟨1791021298020672000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨189665578619110986411616, 0⟩, ⟨189665584113192981959480, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 182648732158898847097370⟩, ⟨0, 182648726779479274044252⟩)
  | .residual .fourth => (⟨182648726779479274044252, 0⟩, ⟨182648732158898847097370, 0⟩)
  | .score .fifth => (⟨30119439513270089487684, 0⟩, ⟨30119440277231780618426, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0257_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0257 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0257_first hr
  · exact w150D5Samples0257_second hr
  · exact w150D5Samples0257_third hr
  · exact w150D5Samples0257_fourth hr
  · exact w150D5Samples0257_fifth hr

theorem w150D5Charge0257_checked :
    blockCheck w150D5Packet0257 w150D5Samples0257 MeshSide.shared 20000000 w150D5Charge0257 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0257_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0257 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0257 b :=
  blockPrices_sound w150D5Charge0257_checked w150D5Charge0257_columns hb

theorem w150D5Charge0257_peak :
    packetPeaks w150D5Packet0257 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0257_checked w150D5Charge0257_columns (by decide)

def w150D5Charge0258 : Component → Lanes × Lanes
  | .rough => (⟨100961725171730680000000, 0⟩, ⟨100961738010765280000000, 0⟩)
  | .score .first => (⟨45631629208009493891520, 482965592847969152208⟩, ⟨45631634669592229045968, 482965360793853417312⟩)
  | .residual .first => (⟨45631629208009493891520, 0⟩, ⟨45631634669592229045968, 0⟩)
  | .score .second => (⟨25951207233873072000000, 0⟩, ⟨25951219702851048000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨555908188651803978403724, 0⟩, ⟨555908273832154710796010, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 569508825851717186254980⟩, ⟨0, 569508737703762907550100⟩)
  | .residual .fourth => (⟨569508737703762907550100, 0⟩, ⟨569508825851717186254980, 0⟩)
  | .score .fifth => (⟨203531642681331839426852, 0⟩, ⟨203531667509396438121944, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0258_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0258 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0258_first hr
  · exact w150D5Samples0258_second hr
  · exact w150D5Samples0258_third hr
  · exact w150D5Samples0258_fourth hr
  · exact w150D5Samples0258_fifth hr

theorem w150D5Charge0258_checked :
    blockCheck w150D5Packet0258 w150D5Samples0258 MeshSide.shared 20000000 w150D5Charge0258 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0258_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0258 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0258 b :=
  blockPrices_sound w150D5Charge0258_checked w150D5Charge0258_columns hb

theorem w150D5Charge0258_peak :
    packetPeaks w150D5Packet0258 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0258_checked w150D5Charge0258_columns (by decide)

def w150D5Charge0259 : Component → Lanes × Lanes
  | .rough => (⟨11118697927633660000000, 0⟩, ⟨11118697960961380000000, 0⟩)
  | .score .first => (⟨1538635560337219784520, 5341485318269352⟩, ⟨1538635566423524159704, 5341485309925056⟩)
  | .residual .first => (⟨1538635560337219784520, 0⟩, ⟨1538635566423524159704, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨64131006304726861924226, 0⟩, ⟨64131006493909270692968, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 70571584540477498941162⟩, ⟨0, 70571584331302243620012⟩)
  | .residual .fourth => (⟨70571584331302243620012, 0⟩, ⟨70571584540477498941162, 0⟩)
  | .score .fifth => (⟨17592511097092935006270, 0⟩, ⟨17592511153396083291006, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0259_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0259 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0259_first hr
  · exact w150D5Samples0259_second hr
  · exact w150D5Samples0259_third hr
  · exact w150D5Samples0259_fourth hr
  · exact w150D5Samples0259_fifth hr

theorem w150D5Charge0259_checked :
    blockCheck w150D5Packet0259 w150D5Samples0259 MeshSide.shared 20000000 w150D5Charge0259 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0259_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0259 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0259 b :=
  blockPrices_sound w150D5Charge0259_checked w150D5Charge0259_columns hb

theorem w150D5Charge0259_peak :
    packetPeaks w150D5Packet0259 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0259_checked w150D5Charge0259_columns (by decide)

def w150D5Charge0260 : Component → Lanes × Lanes
  | .rough => (⟨11160481101455360000000, 0⟩, ⟨11160483590699580000000, 0⟩)
  | .score .first => (⟨0, 2575509262419178356432⟩, ⟨0, 2575508687975294009344⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨72886512841989418516480, 0⟩, ⟨72886529098665914677440, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 75891292880950580279832⟩, ⟨0, 75891275954088888582144⟩)
  | .residual .fourth => (⟨75891275954088888582144, 0⟩, ⟨75891292880950580279832, 0⟩)
  | .score .fifth => (⟨7208283543739251658752, 0⟩, ⟨7208285151481604722206, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0260_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0260 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0260_first hr
  · exact w150D5Samples0260_second hr
  · exact w150D5Samples0260_third hr
  · exact w150D5Samples0260_fourth hr
  · exact w150D5Samples0260_fifth hr

theorem w150D5Charge0260_checked :
    blockCheck w150D5Packet0260 w150D5Samples0260 MeshSide.shared 20000000 w150D5Charge0260 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0260_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0260 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0260 b :=
  blockPrices_sound w150D5Charge0260_checked w150D5Charge0260_columns hb

theorem w150D5Charge0260_peak :
    packetPeaks w150D5Packet0260 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0260_checked w150D5Charge0260_columns (by decide)

def w150D5Charge0261 : Component → Lanes × Lanes
  | .rough => (⟨747923352826752520000000, 0⟩, ⟨747923611017709480000000, 0⟩)
  | .score .first => (⟨515018872959271381525816, 0⟩, ⟨515019051691508731125288, 0⟩)
  | .residual .first => (⟨515018872959271381525816, 0⟩, ⟨515019051691508731125288, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨61282218856346802142522, 1052914683789599866050602⟩, ⟨61282219185886443372806, 1052914314470066908823726⟩)
  | .residual .third => (⟨1562387303169526906743126, 0⟩, ⟨1562387851191474717853922, 0⟩)
  | .score .fourth => (⟨1325147983572355798318468, 52870967114348818152586⟩, ⟨1325148413919589029770572, 52870966830039931075382⟩)
  | .residual .fourth => (⟨52870966830039931075382, 0⟩, ⟨52870967114348818152586, 0⟩)
  | .score .fifth => (⟨1733362653718872415820542, 0⟩, ⟨1733363265778602573809706, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0261_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0261 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0261_first hr
  · exact w150D5Samples0261_second hr
  · exact w150D5Samples0261_third hr
  · exact w150D5Samples0261_fourth hr
  · exact w150D5Samples0261_fifth hr

theorem w150D5Charge0261_checked :
    blockCheck w150D5Packet0261 w150D5Samples0261 MeshSide.shared 20000000 w150D5Charge0261 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0261_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0261 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0261 b :=
  blockPrices_sound w150D5Charge0261_checked w150D5Charge0261_columns hb

theorem w150D5Charge0261_peak :
    packetPeaks w150D5Packet0261 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0261_checked w150D5Charge0261_columns (by decide)

def w150D5Charge0262 : Component → Lanes × Lanes
  | .rough => (⟨525461098882603340000000, 0⟩, ⟨525461177513743700000000, 0⟩)
  | .score .first => (⟨233449843674038594488344, 0⟩, ⟨233449879547174418484656, 0⟩)
  | .residual .first => (⟨233449843674038594488344, 0⟩, ⟨233449879547174418484656, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 482465596625954743801990⟩, ⟨0, 482465522487764826539230⟩)
  | .residual .third => (⟨715915366161803421027574, 0⟩, ⟨715915476173129162286646, 0⟩)
  | .score .fourth => (⟨975620307589897229947828, 0⟩, ⟨975620454126484913139754, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨880467391288241654798386, 0⟩, ⟨880467525312231465185230, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0262_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0262 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0262_first hr
  · exact w150D5Samples0262_second hr
  · exact w150D5Samples0262_third hr
  · exact w150D5Samples0262_fourth hr
  · exact w150D5Samples0262_fifth hr

theorem w150D5Charge0262_checked :
    blockCheck w150D5Packet0262 w150D5Samples0262 MeshSide.shared 20000000 w150D5Charge0262 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0262_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0262 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0262 b :=
  blockPrices_sound w150D5Charge0262_checked w150D5Charge0262_columns hb

theorem w150D5Charge0262_peak :
    packetPeaks w150D5Packet0262 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0262_checked w150D5Charge0262_columns (by decide)

def w150D5Charge0263 : Component → Lanes × Lanes
  | .rough => (⟨19476559457936200000000, 0⟩, ⟨19476559706731560000000, 0⟩)
  | .score .first => (⟨2052359272300570225280, 1158307689724695610528⟩, ⟨2052359290091555339520, 1158307652001363830232⟩)
  | .residual .first => (⟨2052359272300570225280, 0⟩, ⟨2052359290091555339520, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2393804482204794800040, 4241581262782550231408⟩, ⟨2393804560165755681840, 4241581226014222590994⟩)
  | .residual .third => (⟨6293940498314792816274, 0⟩, ⟨6293940552874105570928, 0⟩)
  | .score .fourth => (⟨4743254429755141441072, 100450951868581641392656⟩, ⟨4743254470872293828448, 100450949681015770499232⟩)
  | .residual .fourth => (⟨100450949681015770499232, 0⟩, ⟨100450951868581641392656, 0⟩)
  | .score .fifth => (⟨20189553956023929669850, 0⟩, ⟨20189554130497557795284, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0263_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0263 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0263_first hr
  · exact w150D5Samples0263_second hr
  · exact w150D5Samples0263_third hr
  · exact w150D5Samples0263_fourth hr
  · exact w150D5Samples0263_fifth hr

theorem w150D5Charge0263_checked :
    blockCheck w150D5Packet0263 w150D5Samples0263 MeshSide.shared 20000000 w150D5Charge0263 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0263_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0263 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0263 b :=
  blockPrices_sound w150D5Charge0263_checked w150D5Charge0263_columns hb

theorem w150D5Charge0263_peak :
    packetPeaks w150D5Packet0263 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0263_checked w150D5Charge0263_columns (by decide)

def w150D5Charge0264 : Component → Lanes × Lanes
  | .rough => (⟨29392425313614080000000, 0⟩, ⟨29392426571967940000000, 0⟩)
  | .score .first => (⟨16455247807134416648646, 0⟩, ⟨16455249975329568361932, 0⟩)
  | .residual .first => (⟨16455247807134416648646, 0⟩, ⟨16455249975329568361932, 0⟩)
  | .score .second => (⟨12290167233756368000000, 0⟩, ⟨12290173985520160000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨12236797331215158799658, 27563198717417591223398⟩, ⟨12236804053659498207460, 27563197776823299783634⟩)
  | .residual .third => (⟨40900159327060449747490, 0⟩, ⟨40900160722778635043030, 0⟩)
  | .score .fourth => (⟨77058258213266417207720, 12389288390969306334840⟩, ⟨77058260842879946470840, 12389281584755751885132⟩)
  | .residual .fourth => (⟨12389281584755751885132, 0⟩, ⟨12389288390969306334840, 0⟩)
  | .score .fifth => (⟨41440241687938027349700, 0⟩, ⟨41440243380354529474398, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0264_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0264 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0264_first hr
  · exact w150D5Samples0264_second hr
  · exact w150D5Samples0264_third hr
  · exact w150D5Samples0264_fourth hr
  · exact w150D5Samples0264_fifth hr

theorem w150D5Charge0264_checked :
    blockCheck w150D5Packet0264 w150D5Samples0264 MeshSide.shared 20000000 w150D5Charge0264 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0264_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0264 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0264 b :=
  blockPrices_sound w150D5Charge0264_checked w150D5Charge0264_columns hb

theorem w150D5Charge0264_peak :
    packetPeaks w150D5Packet0264 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0264_checked w150D5Charge0264_columns (by decide)

def w150D5Charge0265 : Component → Lanes × Lanes
  | .rough => (⟨36568121167721000000000, 0⟩, ⟨36568127410774520000000, 0⟩)
  | .score .first => (⟨16536115798876252490192, 789139568006816⟩, ⟨16536118450826498134872, 789139301420256⟩)
  | .residual .first => (⟨16536115798876252490192, 0⟩, ⟨16536118450826498134872, 0⟩)
  | .score .second => (⟨226722351239870200000000, 0⟩, ⟨226722389946802024000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨187202958047723782724252, 0⟩, ⟨187202990361481359245058, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 163534893872253678838050⟩, ⟨0, 163534865854045165822936⟩)
  | .residual .fourth => (⟨163534865854045165822936, 0⟩, ⟨163534893872253678838050, 0⟩)
  | .score .fifth => (⟨93856302226198008450932, 0⟩, ⟨93856317878225237712480, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0265_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0265 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0265_first hr
  · exact w150D5Samples0265_second hr
  · exact w150D5Samples0265_third hr
  · exact w150D5Samples0265_fourth hr
  · exact w150D5Samples0265_fifth hr

theorem w150D5Charge0265_checked :
    blockCheck w150D5Packet0265 w150D5Samples0265 MeshSide.shared 20000000 w150D5Charge0265 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0265_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0265 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0265 b :=
  blockPrices_sound w150D5Charge0265_checked w150D5Charge0265_columns hb

theorem w150D5Charge0265_peak :
    packetPeaks w150D5Packet0265 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0265_checked w150D5Charge0265_columns (by decide)

def w150D5Charge0266 : Component → Lanes × Lanes
  | .rough => (⟨3708238003206100000000, 0⟩, ⟨3708242277801700000000, 0⟩)
  | .score .first => (⟨9341857264039837656390, 2668312212992736⟩, ⟨9341865086650128299730, 2668308575320848⟩)
  | .residual .first => (⟨9341857264039837656390, 0⟩, ⟨9341865086650128299730, 0⟩)
  | .score .second => (⟨32195890267264592000000, 0⟩, ⟨32195924477611944000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨32144988193267021779648, 0⟩, ⟨32145022190073600777636, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 32097848265126277846270⟩, ⟨0, 32097814448750667251910⟩)
  | .residual .fourth => (⟨32097814448750667251910, 0⟩, ⟨32097848265126277846270, 0⟩)
  | .score .fifth => (⟨5631376535720410244568, 0⟩, ⟨5631383320576718457276, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0266_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0266 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0266_first hr
  · exact w150D5Samples0266_second hr
  · exact w150D5Samples0266_third hr
  · exact w150D5Samples0266_fourth hr
  · exact w150D5Samples0266_fifth hr

theorem w150D5Charge0266_checked :
    blockCheck w150D5Packet0266 w150D5Samples0266 MeshSide.shared 20000000 w150D5Charge0266 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0266_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0266 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0266 b :=
  blockPrices_sound w150D5Charge0266_checked w150D5Charge0266_columns hb

theorem w150D5Charge0266_peak :
    packetPeaks w150D5Packet0266 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0266_checked w150D5Charge0266_columns (by decide)

def w150D5Charge0267 : Component → Lanes × Lanes
  | .rough => (⟨147075989762694720000000, 0⟩, ⟨147076132921133500000000, 0⟩)
  | .score .first => (⟨101234546310206908027712, 0⟩, ⟨101234644801336133112040, 0⟩)
  | .residual .first => (⟨101234546310206908027712, 0⟩, ⟨101234644801336133112040, 0⟩)
  | .score .second => (⟨15771913766483488000000, 0⟩, ⟨15771930378599560000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨12973666168133811690544, 206792483861221666063910⟩, ⟨12973679832933876880780, 206792282867947377524944⟩)
  | .residual .third => (⟨306852745531435134535824, 0⟩, ⟨306853043779209149272110, 0⟩)
  | .score .fourth => (⟨173438689323220809226032, 9327486810113153342980⟩, ⟨173438857898225504384730, 9327476985742272281104⟩)
  | .residual .fourth => (⟨9327476985742272281104, 0⟩, ⟨9327486810113153342980, 0⟩)
  | .score .fifth => (⟨485009028396993336462176, 0⟩, ⟨485009500156668621292930, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0267_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0267 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0267_first hr
  · exact w150D5Samples0267_second hr
  · exact w150D5Samples0267_third hr
  · exact w150D5Samples0267_fourth hr
  · exact w150D5Samples0267_fifth hr

theorem w150D5Charge0267_checked :
    blockCheck w150D5Packet0267 w150D5Samples0267 MeshSide.shared 20000000 w150D5Charge0267 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0267_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0267 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0267 b :=
  blockPrices_sound w150D5Charge0267_checked w150D5Charge0267_columns hb

theorem w150D5Charge0267_peak :
    packetPeaks w150D5Packet0267 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0267_checked w150D5Charge0267_columns (by decide)

def w150D5Charge0268 : Component → Lanes × Lanes
  | .rough => (⟨435997531798982980000000, 0⟩, ⟨435997661928606560000000, 0⟩)
  | .score .first => (⟨301843707249626710951880, 0⟩, ⟨301843797339145893127360, 0⟩)
  | .residual .first => (⟨301843707249626710951880, 0⟩, ⟨301843797339145893127360, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 623812592756423372154480⟩, ⟨0, 623812406570796777786090⟩)
  | .residual .third => (⟨925656113820423488737970, 0⟩, ⟨925656390095569265281840, 0⟩)
  | .score .fourth => (⟨871995281596731859491490, 0⟩, ⟨871995541856044084303280, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨1237361780041070935409364, 0⟩, ⟨1237362149349176888771808, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0268_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0268 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0268_first hr
  · exact w150D5Samples0268_second hr
  · exact w150D5Samples0268_third hr
  · exact w150D5Samples0268_fourth hr
  · exact w150D5Samples0268_fifth hr

theorem w150D5Charge0268_checked :
    blockCheck w150D5Packet0268 w150D5Samples0268 MeshSide.shared 20000000 w150D5Charge0268 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0268_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0268 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0268 b :=
  blockPrices_sound w150D5Charge0268_checked w150D5Charge0268_columns hb

theorem w150D5Charge0268_peak :
    packetPeaks w150D5Packet0268 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0268_checked w150D5Charge0268_columns (by decide)

def w150D5Charge0269 : Component → Lanes × Lanes
  | .rough => (⟨212063739408192660000000, 0⟩, ⟨212063775684040980000000, 0⟩)
  | .score .first => (⟨97875219682491134079888, 0⟩, ⟨97875236425130084978064, 0⟩)
  | .residual .first => (⟨97875219682491134079888, 0⟩, ⟨97875236425130084978064, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 202276502276783278670550⟩, ⟨0, 202276467675156048259350⟩)
  | .residual .third => (⟨300151687357647182339238, 0⟩, ⟨300151738701913363648614, 0⟩)
  | .score .fourth => (⟨395852426662620649702752, 0⟩, ⟨395852494377556860821856, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨484610898949709936413644, 0⟩, ⟨484610981847764613645132, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0269_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0269 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0269_first hr
  · exact w150D5Samples0269_second hr
  · exact w150D5Samples0269_third hr
  · exact w150D5Samples0269_fourth hr
  · exact w150D5Samples0269_fifth hr

theorem w150D5Charge0269_checked :
    blockCheck w150D5Packet0269 w150D5Samples0269 MeshSide.shared 20000000 w150D5Charge0269 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0269_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0269 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0269 b :=
  blockPrices_sound w150D5Charge0269_checked w150D5Charge0269_columns hb

theorem w150D5Charge0269_peak :
    packetPeaks w150D5Packet0269 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0269_checked w150D5Charge0269_columns (by decide)

def w150D5Charge0270 : Component → Lanes × Lanes
  | .rough => (⟨10953355728204920000000, 0⟩, ⟨10953358357883100000000, 0⟩)
  | .score .first => (⟨2157830571191801450336, 2564308941104576⟩, ⟨2157830582690346347224, 2564304813343296⟩)
  | .residual .first => (⟨2157830571191801450336, 0⟩, ⟨2157830582690346347224, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 4459563602185898644634⟩, ⟨0, 4459563578418388560704⟩)
  | .residual .third => (⟨6617394149610190011040, 0⟩, ⟨6617394184876244991858, 0⟩)
  | .score .fourth => (⟨16207825013143581923704, 8120310738638407358796⟩, ⟨16207825099511068825886, 8120297667395815940916⟩)
  | .residual .fourth => (⟨8120297667395815940916, 0⟩, ⟨8120310738638407358796, 0⟩)
  | .score .fifth => (⟨18200873961410900078388, 0⟩, ⟨18200877269624401873728, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0270_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0270 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0270_first hr
  · exact w150D5Samples0270_second hr
  · exact w150D5Samples0270_third hr
  · exact w150D5Samples0270_fourth hr
  · exact w150D5Samples0270_fifth hr

theorem w150D5Charge0270_checked :
    blockCheck w150D5Packet0270 w150D5Samples0270 MeshSide.shared 20000000 w150D5Charge0270 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0270_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0270 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0270 b :=
  blockPrices_sound w150D5Charge0270_checked w150D5Charge0270_columns hb

theorem w150D5Charge0270_peak :
    packetPeaks w150D5Packet0270 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0270_checked w150D5Charge0270_columns (by decide)

def w150D5Charge0271 : Component → Lanes × Lanes
  | .rough => (⟨3581797438575140000000, 0⟩, ⟨3581801362562580000000, 0⟩)
  | .score .first => (⟨1556176311306820939680, 4001384526192576⟩, ⟨1556177109393906943650, 4001379969610104⟩)
  | .residual .first => (⟨1556176311306820939680, 0⟩, ⟨1556177109393906943650, 0⟩)
  | .score .second => (⟨1533347609513664000000, 0⟩, ⟨1533348395893020000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1615151259315782954304, 3667935815676528⟩, ⟨1615152087648249293220, 3667931638809262⟩)
  | .residual .third => (⟨3667931638809262, 0⟩, ⟨3667935815676528, 0⟩)
  | .score .fourth => (⟨0, 24127690126039009214538⟩, ⟨0, 24127664673239358140754⟩)
  | .residual .fourth => (⟨24127664673239358140754, 0⟩, ⟨24127690126039009214538, 0⟩)
  | .score .fifth => (⟨4982823198950519241702, 0⟩, ⟨4982828745624238797954, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0271_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0271 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0271_first hr
  · exact w150D5Samples0271_second hr
  · exact w150D5Samples0271_third hr
  · exact w150D5Samples0271_fourth hr
  · exact w150D5Samples0271_fifth hr

theorem w150D5Charge0271_checked :
    blockCheck w150D5Packet0271 w150D5Samples0271 MeshSide.shared 20000000 w150D5Charge0271 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0271_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0271 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0271 b :=
  blockPrices_sound w150D5Charge0271_checked w150D5Charge0271_columns hb

theorem w150D5Charge0271_peak :
    packetPeaks w150D5Packet0271 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0271_checked w150D5Charge0271_columns (by decide)

def w150D5Charge0272 : Component → Lanes × Lanes
  | .rough => (⟨1647899866096480500000000, 0⟩, ⟨1647899967291202780000000, 0⟩)
  | .score .first => (⟨1139203622951116001465360, 0⟩, ⟨1139203692901938329264416, 0⟩)
  | .residual .first => (⟨1139203622951116001465360, 0⟩, ⟨1139203692901938329264416, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 2354361662948280704038706⟩, ⟨0, 2354361518382795652387850⟩)
  | .residual .third => (⟨3493565141333911653853210, 0⟩, ⟨3493565355850219033303122, 0⟩)
  | .score .fourth => (⟨2644255971474162675140070, 0⟩, ⟨2644256133879903511260210, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨3853756124989059968829030, 0⟩, ⟨3853756361626383817595670, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0272_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0272 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0272_first hr
  · exact w150D5Samples0272_second hr
  · exact w150D5Samples0272_third hr
  · exact w150D5Samples0272_fourth hr
  · exact w150D5Samples0272_fifth hr

theorem w150D5Charge0272_checked :
    blockCheck w150D5Packet0272 w150D5Samples0272 MeshSide.shared 20000000 w150D5Charge0272 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0272_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0272 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0272 b :=
  blockPrices_sound w150D5Charge0272_checked w150D5Charge0272_columns hb

theorem w150D5Charge0272_peak :
    packetPeaks w150D5Packet0272 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0272_checked w150D5Charge0272_columns (by decide)

def w150D5ChargePage017 : Component → Lanes × Lanes
  | .rough => (⟨3975580213887388460000000, 0⟩, ⟨3975580996243341500000000, 0⟩)
  | .score .first => (⟨2491473542650003115002012, 7867225496021032252664⟩, ⟨2491474051653289602336392, 7867224552060630473344⟩)
  | .residual .first => (⟨2491473542650003115002012, 0⟩, ⟨2491474051653289602336392, 0⟩)
  | .score .second => (⟨316255898227855624000000, 0⟩, ⟨316256008185298428000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1192440870755838400147014, 4958887869508585486556206⟩, ⟨1192441065809771661584698, 4958886858703715141065784⟩)
  | .residual .third => (⟨7358339855017664858621008, 0⟩, ⟨7358341354919979492928598, 0⟩)
  | .score .fourth => (⟨6484319997875154162399136, 1301539872618114405054060⟩, ⟨6484321236471067212805576, 1301539642493618046693874⟩)
  | .residual .fourth => (⟨1301539642493618046693874, 0⟩, ⟨1301539872618114405054060, 0⟩)
  | .score .fifth => (⟨9117320925785624158347840, 0⟩, ⟨9117322892887236571165178, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D5ChargePage017_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page017.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage017 b := by
  have h1 := w150D5Charge0257_price hb
  have h2 := w150D5Charge0258_price hb
  have h3 := w150D5Charge0259_price hb
  have h4 := w150D5Charge0260_price hb
  have h5 := w150D5Charge0261_price hb
  have h6 := w150D5Charge0262_price hb
  have h7 := w150D5Charge0263_price hb
  have h8 := w150D5Charge0264_price hb
  have h9 := w150D5Charge0265_price hb
  have h10 := w150D5Charge0266_price hb
  have h11 := w150D5Charge0267_price hb
  have h12 := w150D5Charge0268_price hb
  have h13 := w150D5Charge0269_price hb
  have h14 := w150D5Charge0270_price hb
  have h15 := w150D5Charge0271_price hb
  have h16 := w150D5Charge0272_price hb
  simp only [w150D5Page017, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage017_peak :
    packetPeaks (w150D5Page017.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page017, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0257_peak, w150D5Charge0258_peak, w150D5Charge0259_peak, w150D5Charge0260_peak, w150D5Charge0261_peak, w150D5Charge0262_peak, w150D5Charge0263_peak, w150D5Charge0264_peak, w150D5Charge0265_peak, w150D5Charge0266_peak, w150D5Charge0267_peak, w150D5Charge0268_peak, w150D5Charge0269_peak, w150D5Charge0270_peak, w150D5Charge0271_peak, w150D5Charge0272_peak]


end Goldbach.DS7.Finite
