import Goldbach.DoubleSieve7Data150DegreeD4Page002
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD4Part0005
import Goldbach.DoubleSieve7Data150SamplesD4Part0006
import Goldbach.DoubleSieve7Data150SamplesD4Part0007
import Goldbach.DoubleSieve7Data150SamplesD4Part0008
import Goldbach.DoubleSieve7Data150SamplesD4Part0009

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D4Charge0017 : Component → Lanes × Lanes
  | .rough => (⟨376267033328594374640000000, 0⟩, ⟨376267092598169227820000000, 0⟩)
  | .score .first => (⟨0, 150506837039267691128⟩, ⟨0, 150506813331437749856⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨16503730082253276251289946, 1106247917339024987409650⟩, ⟨16503732292167481555695144, 1106247404612121999818454⟩)
  | .residual .third => (⟨1106247404612121999818454, 0⟩, ⟨1106247917339024987409650, 0⟩)
  | .score .fourth => (⟨1150057473404651995227106, 0⟩, ⟨1150058006434956414275692, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨20206939089901054079609660, 0⟩, ⟨20206942691929736394686398, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0017_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0017 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0017_first hr
  · exact w150D4Samples0017_second hr
  · exact w150D4Samples0017_third hr
  · exact w150D4Samples0017_fourth hr
  · exact w150D4Samples0017_fifth hr

theorem w150D4Charge0017_checked :
    blockCheck w150D4Packet0017 w150D4Samples0017 MeshSide.shared 20000000 w150D4Charge0017 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0017_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0017 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0017 b :=
  blockPrices_sound w150D4Charge0017_checked w150D4Charge0017_columns hb

theorem w150D4Charge0017_peak :
    packetPeaks w150D4Packet0017 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0017_checked w150D4Charge0017_columns (by decide)

def w150D4Charge0018 : Component → Lanes × Lanes
  | .rough => (⟨529997736995513973960000000, 0⟩, ⟨529997939306625850400000000, 0⟩)
  | .score .first => (⟨30697695734249712626782770, 177631474122277468712⟩, ⟨30697702985336031166051344, 177631402593090448448⟩)
  | .residual .first => (⟨30697695734249712626782770, 0⟩, ⟨30697702985336031166051344, 0⟩)
  | .score .second => (⟨51492928075795417040000000, 0⟩, ⟨51492940238912463488000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨30756682614492660412310410, 226099662964326700438⟩, ⟨30756689972218077956067930, 226099572340476071994⟩)
  | .residual .third => (⟨238972804359424926254, 0⟩, ⟨238972898024054816310, 0⟩)
  | .score .fourth => (⟨112413687423625246752000000, 0⟩, ⟨112413749428527785752000000, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨145316814178878287286569332, 20585740833072318750⟩, ⟨145316891090587083820527280, 20585737760036369400⟩)
  | .residual .fifth => (⟨103948911791425305510, 0⟩, ⟨103948925206354106002, 0⟩)

private theorem w150D4Charge0018_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0018 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0018_first hr
  · exact w150D4Samples0018_second hr
  · exact w150D4Samples0018_third hr
  · exact w150D4Samples0018_fourth hr
  · exact w150D4Samples0018_fifth hr

theorem w150D4Charge0018_checked :
    blockCheck w150D4Packet0018 w150D4Samples0018 MeshSide.shared 20000000 w150D4Charge0018 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0018_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0018 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0018 b :=
  blockPrices_sound w150D4Charge0018_checked w150D4Charge0018_columns hb

theorem w150D4Charge0018_peak :
    packetPeaks w150D4Packet0018 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0018_checked w150D4Charge0018_columns (by decide)

def w150D4Charge0019 : Component → Lanes × Lanes
  | .rough => (⟨560270729164879664840000000, 0⟩, ⟨560270988983698643880000000, 0⟩)
  | .score .first => (⟨111537410108850477406337610, 65280408548274289768⟩, ⟨111537456061834788607342416, 65280375855123966788⟩)
  | .residual .first => (⟨111537410108850477406337610, 0⟩, ⟨111537456061834788607342416, 0⟩)
  | .score .second => (⟨187095079911407864720000000, 0⟩, ⟨187095156993861756032000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨111537363335080499554371430, 93912960676262664730⟩, ⟨111537409288045540141903408, 93912912173877189408⟩)
  | .residual .third => (⟨140686682151729155588, 0⟩, ⟨140686749924728103738, 0⟩)
  | .score .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨61202017748798694597027380, 27394546770381489426⟩, ⟨61202051541023023492900038, 27394536597734743864⟩)
  | .residual .fifth => (⟨82183609793204231592, 0⟩, ⟨82183640311144468278, 0⟩)

private theorem w150D4Charge0019_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0019 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0019_first hr
  · exact w150D4Samples0019_second hr
  · exact w150D4Samples0019_third hr
  · exact w150D4Samples0019_fourth hr
  · exact w150D4Samples0019_fifth hr

theorem w150D4Charge0019_checked :
    blockCheck w150D4Packet0019 w150D4Samples0019 MeshSide.shared 20000000 w150D4Charge0019 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0019_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0019 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0019 b :=
  blockPrices_sound w150D4Charge0019_checked w150D4Charge0019_columns hb

theorem w150D4Charge0019_peak :
    packetPeaks w150D4Packet0019 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0019_checked w150D4Charge0019_columns (by decide)

def w150D4Charge0020 : Component → Lanes × Lanes
  | .rough => (⟨291415564507256528120000000, 0⟩, ⟨291415730543401234640000000, 0⟩)
  | .score .first => (⟨102554772551546675264942142, 16783738749358718864⟩, ⟨102554827985283470784386344, 16783727452444652076⟩)
  | .residual .first => (⟨102554772551546675264942142, 0⟩, ⟨102554827985283470784386344, 0⟩)
  | .score .second => (⟨164881396319465275888000000, 0⟩, ⟨164881483875823753280000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨102554731331197595398623170, 25175608124038078296⟩, ⟨102554786764912501828448024, 25175591178666978114⟩)
  | .residual .third => (⟨66395940258533297086, 0⟩, ⟨66395979092994016616, 0⟩)
  | .score .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨17937600322936495683898962, 4601467980335516662⟩, ⟨17937612396507756106540568, 4601464277213771434⟩)
  | .residual .fifth => (⟨45821813357080090406, 0⟩, ⟨45821838949291454982, 0⟩)

private theorem w150D4Charge0020_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0020 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0020_first hr
  · exact w150D4Samples0020_second hr
  · exact w150D4Samples0020_third hr
  · exact w150D4Samples0020_fourth hr
  · exact w150D4Samples0020_fifth hr

theorem w150D4Charge0020_checked :
    blockCheck w150D4Packet0020 w150D4Samples0020 MeshSide.shared 20000000 w150D4Charge0020 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0020_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0020 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0020 b :=
  blockPrices_sound w150D4Charge0020_checked w150D4Charge0020_columns hb

theorem w150D4Charge0020_peak :
    packetPeaks w150D4Packet0020 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0020_checked w150D4Charge0020_columns (by decide)

def w150D4Charge0021 : Component → Lanes × Lanes
  | .rough => (⟨69995087685645572000000000, 0⟩, ⟨69995108092218655000000000, 0⟩)
  | .score .first => (⟨23289467890876508049029792, 10990898964073962592⟩, ⟨23289475164632829081992236, 10990895557247986128⟩)
  | .residual .first => (⟨23289467890876508049029792, 0⟩, ⟨23289475164632829081992236, 0⟩)
  | .score .second => (⟨33969393675669239104000000, 0⟩, ⟨33969403182319053920000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨23470911838918514877438284, 8009009871396577840⟩, ⟨23470919212091065796187588, 8009007484109400048⟩)
  | .residual .third => (⟨16501355903026709824, 0⟩, ⟨16501360666976341320, 0⟩)
  | .score .fourth => (⟨5320044109042061077783720, 0⟩, ⟨5320046033605307429632196, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨21885787939120277963044100, 1519246164814065004⟩, ⟨21885794477155897098012708, 1519245361647778222⟩)
  | .residual .fifth => (⟨10011593780565087998, 0⟩, ⟨10011596960393828484, 0⟩)

private theorem w150D4Charge0021_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0021 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0021_first hr
  · exact w150D4Samples0021_second hr
  · exact w150D4Samples0021_third hr
  · exact w150D4Samples0021_fourth hr
  · exact w150D4Samples0021_fifth hr

theorem w150D4Charge0021_checked :
    blockCheck w150D4Packet0021 w150D4Samples0021 MeshSide.shared 20000000 w150D4Charge0021 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0021_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0021 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0021 b :=
  blockPrices_sound w150D4Charge0021_checked w150D4Charge0021_columns hb

theorem w150D4Charge0021_peak :
    packetPeaks w150D4Packet0021 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0021_checked w150D4Charge0021_columns (by decide)

def w150D4Charge0022 : Component → Lanes × Lanes
  | .rough => (⟨122740583529291148140000000, 0⟩, ⟨122740676591512028780000000, 0⟩)
  | .score .first => (⟨0, 49096270636604811512⟩, ⟨0, 49096233411716459256⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨4779495897107126987758240, 24634009481249843570⟩, ⟨4779500021720174079998610, 24633992204311939756⟩)
  | .residual .third => (⟨24633992204311939756, 0⟩, ⟨24634009481249843570, 0⟩)
  | .score .fourth => (⟨954222670731445301289362, 0⟩, ⟨954222999957309389980898, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨39919087065943686437315318, 0⟩, ⟨39919117482421657309645702, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D4Charge0022_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0022 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0022_first hr
  · exact w150D4Samples0022_second hr
  · exact w150D4Samples0022_third hr
  · exact w150D4Samples0022_fourth hr
  · exact w150D4Samples0022_fifth hr

theorem w150D4Charge0022_checked :
    blockCheck w150D4Packet0022 w150D4Samples0022 MeshSide.shared 20000000 w150D4Charge0022 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0022_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0022 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0022 b :=
  blockPrices_sound w150D4Charge0022_checked w150D4Charge0022_columns hb

theorem w150D4Charge0022_peak :
    packetPeaks w150D4Packet0022 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0022_checked w150D4Charge0022_columns (by decide)

def w150D4Charge0023 : Component → Lanes × Lanes
  | .rough => (⟨184871823752083672320000000, 0⟩, ⟨184871919586482598560000000, 0⟩)
  | .score .first => (⟨12083793390987953478086550, 59409288658353302136⟩, ⟨12083797292859176034115908, 59409254818523377344⟩)
  | .residual .first => (⟨12083793390987953478086550, 0⟩, ⟨12083797292859176034115908, 0⟩)
  | .score .second => (⟨20269596433281695600000000, 0⟩, ⟨20269602978358432416000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨12083788323588845157662650, 75362780244706757940⟩, ⟨12083792225458431444507804, 75362737639571532626⟩)
  | .residual .third => (⟨80430136747891956526, 0⟩, ⟨80430180989296366044, 0⟩)
  | .score .fourth => (⟨38561102274315886969101696, 0⟩, ⟨38561122685189814824779568, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨49086470429029329364327364, 22467459299938347840⟩, ⟨49086495432697513494893180, 22467446871704876962⟩)
  | .residual .fifth => (⟨48089260405132016132, 0⟩, ⟨48089289729126508664, 0⟩)

private theorem w150D4Charge0023_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0023 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0023_first hr
  · exact w150D4Samples0023_second hr
  · exact w150D4Samples0023_third hr
  · exact w150D4Samples0023_fourth hr
  · exact w150D4Samples0023_fifth hr

theorem w150D4Charge0023_checked :
    blockCheck w150D4Packet0023 w150D4Samples0023 MeshSide.shared 20000000 w150D4Charge0023 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0023_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0023 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0023 b :=
  blockPrices_sound w150D4Charge0023_checked w150D4Charge0023_columns hb

theorem w150D4Charge0023_peak :
    packetPeaks w150D4Packet0023 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0023_checked w150D4Charge0023_columns (by decide)

def w150D4Charge0024 : Component → Lanes × Lanes
  | .rough => (⟨201672170192314921700000000, 0⟩, ⟨201672264108749072360000000, 0⟩)
  | .score .first => (⟨39227499850822785078935184, 23884197195886409108⟩, ⟨39227518094140451450372178, 23884186063025954548⟩)
  | .residual .first => (⟨39227499850822785078935184, 0⟩, ⟨39227518094140451450372178, 0⟩)
  | .score .second => (⟨65800991901748119168000000, 0⟩, ⟨65801022503453621456000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨39227483400574809641905392, 35372777696649436390⟩, ⟨39227501643884825586966814, 35372761272596481496⟩)
  | .residual .third => (⟨51823009248033511288, 0⟩, ⟨51823033322512841754, 0⟩)
  | .score .fourth => (⟨60501651057694476510, 0⟩, ⟨60501679232624721708, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨20252255685209487602892516, 34714583640447519816⟩, ⟨20252265012613577464173394, 34714567238643860888⟩)
  | .residual .fifth => (⟨52071850857965791332, 0⟩, ⟨52071875460671279724, 0⟩)

private theorem w150D4Charge0024_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0024 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0024_first hr
  · exact w150D4Samples0024_second hr
  · exact w150D4Samples0024_third hr
  · exact w150D4Samples0024_fourth hr
  · exact w150D4Samples0024_fifth hr

theorem w150D4Charge0024_checked :
    blockCheck w150D4Packet0024 w150D4Samples0024 MeshSide.shared 20000000 w150D4Charge0024 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0024_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0024 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0024 b :=
  blockPrices_sound w150D4Charge0024_checked w150D4Charge0024_columns hb

theorem w150D4Charge0024_peak :
    packetPeaks w150D4Packet0024 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0024_checked w150D4Charge0024_columns (by decide)

def w150D4Charge0025 : Component → Lanes × Lanes
  | .rough => (⟨71078433550404491160000000, 0⟩, ⟨71078471990774848440000000, 0⟩)
  | .score .first => (⟨35555544076383128332701704, 0⟩, ⟨35555563243155997997359746, 0⟩)
  | .residual .first => (⟨35555544076383128332701704, 0⟩, ⟨35555563243155997997359746, 0⟩)
  | .score .second => (⟨56819837120079629824000000, 0⟩, ⟨56819867869396377744000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨35555531449006314006826832, 0⟩, ⟨35555550615772197628338418, 0⟩)
  | .residual .third => (⟨12632740529356370260, 0⟩, ⟨12632747515771958954, 0⟩)
  | .score .fourth => (⟨21323530065121347348, 0⟩, ⟨21323541597232454532, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 21323541597232454532⟩, ⟨0, 21323530065121347348⟩)
  | .residual .fifth => (⟨33956270594477717608, 0⟩, ⟨33956289113004413486, 0⟩)

private theorem w150D4Charge0025_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0025 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0025_first hr
  · exact w150D4Samples0025_second hr
  · exact w150D4Samples0025_third hr
  · exact w150D4Samples0025_fourth hr
  · exact w150D4Samples0025_fifth hr

theorem w150D4Charge0025_checked :
    blockCheck w150D4Packet0025 w150D4Samples0025 MeshSide.shared 20000000 w150D4Charge0025 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0025_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0025 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0025 b :=
  blockPrices_sound w150D4Charge0025_checked w150D4Charge0025_columns hb

theorem w150D4Charge0025_peak :
    packetPeaks w150D4Packet0025 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0025_checked w150D4Charge0025_columns (by decide)

def w150D4Charge0026 : Component → Lanes × Lanes
  | .rough => (⟨2234352225277505726640000000, 0⟩, ⟨2234354054861914530860000000, 0⟩)
  | .score .first => (⟨3484485968684657860724976, 890819148621140284304⟩, ⟨3484486131690313367170290, 890818416924091234080⟩)
  | .residual .first => (⟨3484485968684657860724976, 0⟩, ⟨3484486131690313367170290, 0⟩)
  | .score .second => (⟨5844946373822113152000000, 0⟩, ⟨5844946647251056080000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨23747643919723330454533024, 461055986164832952496⟩, ⟨23747656766049834360247174, 461055594489684538546⟩)
  | .residual .third => (⟨462516831083140066834, 0⟩, ⟨462517222826645716516, 0⟩)
  | .score .fourth => (⟨426683159450478060963060358, 0⟩, ⟨426683503245426094800777924, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨486971921948661125737167302, 2191854992719146030⟩, ⟨486972289054110391231073416, 2191854890183292432⟩)
  | .residual .fifth => (⟨3653091483638820720, 0⟩, ⟨3653091654531910050, 0⟩)

private theorem w150D4Charge0026_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0026 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0026_first hr
  · exact w150D4Samples0026_second hr
  · exact w150D4Samples0026_third hr
  · exact w150D4Samples0026_fourth hr
  · exact w150D4Samples0026_fifth hr

theorem w150D4Charge0026_checked :
    blockCheck w150D4Packet0026 w150D4Samples0026 MeshSide.shared 20000000 w150D4Charge0026 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0026_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0026 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0026 b :=
  blockPrices_sound w150D4Charge0026_checked w150D4Charge0026_columns hb

theorem w150D4Charge0026_peak :
    packetPeaks w150D4Packet0026 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0026_checked w150D4Charge0026_columns (by decide)

def w150D4Charge0027 : Component → Lanes × Lanes
  | .rough => (⟨3792338477578716956820000000, 0⟩, ⟨3792341431714701308140000000, 0⟩)
  | .score .first => (⟨21007224490764414238437072, 1423883602657108567004⟩, ⟨21007224905302464273520272, 1423882477516651012700⟩)
  | .residual .first => (⟨21007224490764414238437072, 0⟩, ⟨21007224905302464273520272, 0⟩)
  | .score .second => (⟨35237938024388284544000000, 0⟩, ⟨35237938719742690944000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨21007220086022161189901504, 1094801387259500168152⟩, ⟨21007220500560124305683904, 1094800520783988334848⟩)
  | .residual .third => (⟨1099205263037036870416, 0⟩, ⟨1099206129599468004520, 0⟩)
  | .score .fourth => (⟨1671404999437076483554627134, 0⟩, ⟨1671406458006882888933933912, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨943160560793034367035153976, 4404742339967836368⟩, ⟨943161349248795172118899198, 4404742253048535568⟩)
  | .residual .fifth => (⟨8809484506097071136, 0⟩, ⟨8809484679935672736, 0⟩)

private theorem w150D4Charge0027_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0027 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0027_first hr
  · exact w150D4Samples0027_second hr
  · exact w150D4Samples0027_third hr
  · exact w150D4Samples0027_fourth hr
  · exact w150D4Samples0027_fifth hr

theorem w150D4Charge0027_checked :
    blockCheck w150D4Packet0027 w150D4Samples0027 MeshSide.shared 20000000 w150D4Charge0027 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0027_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0027 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0027 b :=
  blockPrices_sound w150D4Charge0027_checked w150D4Charge0027_columns hb

theorem w150D4Charge0027_peak :
    packetPeaks w150D4Packet0027 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0027_checked w150D4Charge0027_columns (by decide)

def w150D4Charge0028 : Component → Lanes × Lanes
  | .rough => (⟨3202425385215623410000000000, 0⟩, ⟨3202427858440092599120000000, 0⟩)
  | .score .first => (⟨372499515903940860134064468, 483348343084195079776⟩, ⟨372500066269803469838933616, 483348079436465242240⟩)
  | .residual .first => (⟨372499515903940860134064468, 0⟩, ⟨372500066269803469838933616, 0⟩)
  | .score .second => (⟨628547990426637759040000000, 0⟩, ⟨628548914415293760192000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨372499462672456471264280450, 562397064258526149626⟩, ⟨372500013038208053373096504, 562396747729024468348⟩)
  | .residual .third => (⟨630910497397352670464, 0⟩, ⟨630910927749325010424, 0⟩)
  | .score .fourth => (⟨480349075394822689516887922, 0⟩, ⟨480349356928366331450204552, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨300509292336630249925638826, 68541111278728115662⟩, ⟨300509456264522383404711136, 68540997450776372002⟩)
  | .residual .fifth => (⟨137081994901552744004, 0⟩, ⟨137082222557456231324, 0⟩)

private theorem w150D4Charge0028_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0028 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0028_first hr
  · exact w150D4Samples0028_second hr
  · exact w150D4Samples0028_third hr
  · exact w150D4Samples0028_fourth hr
  · exact w150D4Samples0028_fifth hr

theorem w150D4Charge0028_checked :
    blockCheck w150D4Packet0028 w150D4Samples0028 MeshSide.shared 20000000 w150D4Charge0028 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0028_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0028 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0028 b :=
  blockPrices_sound w150D4Charge0028_checked w150D4Charge0028_columns hb

theorem w150D4Charge0028_peak :
    packetPeaks w150D4Packet0028 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0028_checked w150D4Charge0028_columns (by decide)

def w150D4Charge0029 : Component → Lanes × Lanes
  | .rough => (⟨2768532973264128442660000000, 0⟩, ⟨2768534380076729997540000000, 0⟩)
  | .score .first => (⟨1001813152660480612031256630, 133591272592175779804⟩, ⟨1001813759599141341874344108, 133591245752414065592⟩)
  | .residual .first => (⟨1001813152660480612031256630, 0⟩, ⟨1001813759599141341874344108, 0⟩)
  | .score .second => (⟨1680461395601646491760000000, 0⟩, ⟨1680462413692680878816000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨1001813043061812015003284538, 163133258541739881608⟩, ⟨1001813650000414692110612992, 163133229355876721022⟩)
  | .residual .third => (⟨272731897952904693114, 0⟩, ⟨272731985191503612724, 0⟩)
  | .score .fourth => (⟨198753478646510016843210398, 0⟩, ⟨198753504708427355915702136, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨83066327160658896055905974, 109598726649763731116⟩, ⟨83066343849476849184017996, 109598668597027972092⟩)
  | .residual .fifth => (⟨219197337194055944184, 0⟩, ⟨219197453299527462232, 0⟩)

private theorem w150D4Charge0029_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0029 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0029_first hr
  · exact w150D4Samples0029_second hr
  · exact w150D4Samples0029_third hr
  · exact w150D4Samples0029_fourth hr
  · exact w150D4Samples0029_fifth hr

theorem w150D4Charge0029_checked :
    blockCheck w150D4Packet0029 w150D4Samples0029 MeshSide.shared 20000000 w150D4Charge0029 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0029_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0029 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0029 b :=
  blockPrices_sound w150D4Charge0029_checked w150D4Charge0029_columns hb

theorem w150D4Charge0029_peak :
    packetPeaks w150D4Packet0029 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0029_checked w150D4Charge0029_columns (by decide)

def w150D4Charge0030 : Component → Lanes × Lanes
  | .rough => (⟨459208029614720106540000000, 0⟩, ⟨459208323355578722320000000, 0⟩)
  | .score .first => (⟨131590229638606496764324868, 31955406415506462936⟩, ⟨131590305016573053416665024, 31955382042607371140⟩)
  | .residual .first => (⟨131590229638606496764324868, 0⟩, ⟨131590305016573053416665024, 0⟩)
  | .score .second => (⟨239544895521346600672000000, 0⟩, ⟨239545033022437126112000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨131590260312257767925223960, 31925606619251861812⟩, ⟨131590335690241596450548936, 31925582267689110264⟩)
  | .residual .third => (⟨31925582267689110264, 0⟩, ⟨31925606619251861812, 0⟩)
  | .score .fourth => (⟨21264079283231624823578372, 0⟩, ⟨21264095503525381081817712, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨19832622127201203909786766, 928607202171736036⟩, ⟨19832637255602170210864616, 928606791828793812⟩)
  | .residual .fifth => (⟨958406566747054688, 0⟩, ⟨958406998426337160, 0⟩)

private theorem w150D4Charge0030_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0030 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0030_first hr
  · exact w150D4Samples0030_second hr
  · exact w150D4Samples0030_third hr
  · exact w150D4Samples0030_fourth hr
  · exact w150D4Samples0030_fifth hr

theorem w150D4Charge0030_checked :
    blockCheck w150D4Packet0030 w150D4Samples0030 MeshSide.shared 20000000 w150D4Charge0030 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0030_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0030 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0030 b :=
  blockPrices_sound w150D4Charge0030_checked w150D4Charge0030_columns hb

theorem w150D4Charge0030_peak :
    packetPeaks w150D4Packet0030 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0030_checked w150D4Charge0030_columns (by decide)

def w150D4Charge0031 : Component → Lanes × Lanes
  | .rough => (⟨2783820190103320333680000000, 0⟩, ⟨2783821948696216317640000000, 0⟩)
  | .score .first => (⟨471856463250269235914120154, 717777238531153146504⟩, ⟨471856773335787458307980796, 717776795165817724000⟩)
  | .residual .first => (⟨471856463250269235914120154, 0⟩, ⟨471856773335787458307980796, 0⟩)
  | .score .second => (⟨791500912451061014928000000, 0⟩, ⟨791501432594702379232000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨471856364313067504521444292, 797600912960935374158⟩, ⟨471856674398520708961278860, 797600410510462222478⟩)
  | .residual .third => (⟨896538024566844849344, 0⟩, ⟨896538592035273171562, 0⟩)
  | .score .fourth => (⟨1590870258702004106455304840, 0⟩, ⟨1590871255729561604015585568, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 179444515795283834360⟩, ⟨0, 179444404953949406502⟩)
  | .residual .fifth => (⟨1075982429520794255846, 0⟩, ⟨1075983107830557005922, 0⟩)

private theorem w150D4Charge0031_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0031 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0031_first hr
  · exact w150D4Samples0031_second hr
  · exact w150D4Samples0031_third hr
  · exact w150D4Samples0031_fourth hr
  · exact w150D4Samples0031_fifth hr

theorem w150D4Charge0031_checked :
    blockCheck w150D4Packet0031 w150D4Samples0031 MeshSide.shared 20000000 w150D4Charge0031 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0031_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0031 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0031 b :=
  blockPrices_sound w150D4Charge0031_checked w150D4Charge0031_columns hb

theorem w150D4Charge0031_peak :
    packetPeaks w150D4Packet0031 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0031_checked w150D4Charge0031_columns (by decide)

def w150D4Charge0032 : Component → Lanes × Lanes
  | .rough => (⟨579038681073170583800000000, 0⟩, ⟨579038982253846805060000000, 0⟩)
  | .score .first => (⟨122069234124879716955592944, 73639976282735931208⟩, ⟨122069298825437713361419482, 73639938472122414664⟩)
  | .residual .first => (⟨122069234124879716955592944, 0⟩, ⟨122069298825437713361419482, 0⟩)
  | .score .second => (⟨168671190970046808384000000, 0⟩, ⟨168671280672133719216000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨122069240772070499704951196, 136432157454502563758⟩, ⟨122069305472632546109967638, 136432087173493264896⟩)
  | .residual .third => (⟨136432087173493264896, 0⟩, ⟨136432157454502563758, 0⟩)
  | .score .fourth => (⟨196703318240413275023175140, 0⟩, ⟨196703414576954123982041518, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 34922208545353062378⟩, ⟨0, 34922190557100314642⟩)
  | .residual .fifth => (⟨171354277730593579538, 0⟩, ⟨171354365999855626136, 0⟩)

private theorem w150D4Charge0032_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D4Samples0032 := by
  intro row hr i hi
  cases i
  · exact w150D4Samples0032_first hr
  · exact w150D4Samples0032_second hr
  · exact w150D4Samples0032_third hr
  · exact w150D4Samples0032_fourth hr
  · exact w150D4Samples0032_fifth hr

theorem w150D4Charge0032_checked :
    blockCheck w150D4Packet0032 w150D4Samples0032 MeshSide.shared 20000000 w150D4Charge0032 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D4Charge0032_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D4Packet0032 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4Charge0032 b :=
  blockPrices_sound w150D4Charge0032_checked w150D4Charge0032_columns hb

theorem w150D4Charge0032_peak :
    packetPeaks w150D4Packet0032 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D4Charge0032_checked w150D4Charge0032_columns (by decide)

def w150D4ChargePage002 : Component → Lanes × Lanes
  | .rough => (⟨18228025124833169907020000000, 0⟩, ⟨18228037171200712440560000000, 0⟩)
  | .score .first => (⟨2479266489641343234135336864, 4308598102098111905356⟩, ⟨2479268254910978559561653760, 4308595224392779658860⟩)
  | .residual .first => (⟨2479266489641343234135336864, 0⟩, ⟨2479268254910978559561653760, 0⟩)
  | .score .second => (⟨4130138492806396313824000000, 0⟩, ⟨4130141437406367068928000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2521052953409629392351805318, 1109983830521342906420464⟩, ⟨2521054737902897851689549748, 1109983315358725828072298⟩)
  | .residual .third => (⟨1110409741457002769210368, 0⟩, ⟨1110410256919518541639272, 0⟩)
  | .score .fourth => (⟨4744427564930836672091069906, 0⟩, ⟨4744430869678079783847907916, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2209347696826003155678337476, 532638353090209173980⟩, ⟨2209349245797443211330945630, 532637993666017435168⟩)
  | .residual .fifth => (⟨1993120332483329710694, 0⟩, ⟨1993121588750276305180, 0⟩)

theorem w150D4ChargePage002_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D4Page002.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D4ChargePage002 b := by
  have h1 := w150D4Charge0017_price hb
  have h2 := w150D4Charge0018_price hb
  have h3 := w150D4Charge0019_price hb
  have h4 := w150D4Charge0020_price hb
  have h5 := w150D4Charge0021_price hb
  have h6 := w150D4Charge0022_price hb
  have h7 := w150D4Charge0023_price hb
  have h8 := w150D4Charge0024_price hb
  have h9 := w150D4Charge0025_price hb
  have h10 := w150D4Charge0026_price hb
  have h11 := w150D4Charge0027_price hb
  have h12 := w150D4Charge0028_price hb
  have h13 := w150D4Charge0029_price hb
  have h14 := w150D4Charge0030_price hb
  have h15 := w150D4Charge0031_price hb
  have h16 := w150D4Charge0032_price hb
  simp only [w150D4Page002, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D4ChargePage002_peak :
    packetPeaks (w150D4Page002.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D4Page002, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D4Charge0017_peak, w150D4Charge0018_peak, w150D4Charge0019_peak, w150D4Charge0020_peak, w150D4Charge0021_peak, w150D4Charge0022_peak, w150D4Charge0023_peak, w150D4Charge0024_peak, w150D4Charge0025_peak, w150D4Charge0026_peak, w150D4Charge0027_peak, w150D4Charge0028_peak, w150D4Charge0029_peak, w150D4Charge0030_peak, w150D4Charge0031_peak, w150D4Charge0032_peak]


end Goldbach.DS7.Finite
