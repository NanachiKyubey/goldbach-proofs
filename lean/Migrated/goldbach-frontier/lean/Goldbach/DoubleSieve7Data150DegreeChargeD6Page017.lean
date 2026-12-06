import Goldbach.DoubleSieve7Data150DegreeD6Page017
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0063
import Goldbach.DoubleSieve7Data150SamplesD6Part0064
import Goldbach.DoubleSieve7Data150SamplesD6Part0065
import Goldbach.DoubleSieve7Data150SamplesD6Part0066

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0257 : Component → Lanes × Lanes
  | .rough => (⟨6584602448276980000000, 0⟩, ⟨6584604808519860000000, 0⟩)
  | .score .first => (⟨0, 59160171396263223701214⟩, ⟨0, 59160150190378075219902⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 79015257702238320000000⟩, ⟨0, 79015229379323760000000⟩)
  | .residual .second => (⟨79015229379323760000000, 0⟩, ⟨79015257702238320000000, 0⟩)
  | .score .third => (⟨0, 28009925115485091572916⟩, ⟨0, 28009915075364500339188⟩)
  | .residual .third => (⟨28009915075364500339188, 0⟩, ⟨28009925115485091572916, 0⟩)
  | .score .fourth => (⟨19973325479711842786938, 0⟩, ⟨19973332639126495944666, 0⟩)
  | .residual .fourth => (⟨59041903899611917213062, 0⟩, ⟨59041925063111824055334, 0⟩)
  | .score .fifth => (⟨28297102511146100821888, 0⟩, ⟨28297112654208685266816, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0257_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0257 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0257_first hr
  · exact w150D6Samples0257_second hr
  · exact w150D6Samples0257_third hr
  · exact w150D6Samples0257_fourth hr
  · exact w150D6Samples0257_fifth hr

theorem w150D6Charge0257_checked :
    blockCheck w150D6Packet0257 w150D6Samples0257 MeshSide.shared 20000000 w150D6Charge0257 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0257_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0257 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0257 b :=
  blockPrices_sound w150D6Charge0257_checked w150D6Charge0257_columns hb

theorem w150D6Charge0257_peak :
    packetPeaks w150D6Packet0257 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0257_checked w150D6Charge0257_columns (by decide)

def w150D6Charge0258 : Component → Lanes × Lanes
  | .rough => (⟨238202687851620000000, 0⟩, ⟨238203008304080000000, 0⟩)
  | .score .first => (⟨0, 2202462722315738215864⟩, ⟨0, 2202459759361565431446⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2858436099648960000000⟩, ⟨0, 2858432254219440000000⟩)
  | .residual .second => (⟨2858432254219440000000, 0⟩, ⟨2858436099648960000000, 0⟩)
  | .score .third => (⟨0, 2789724750662289165032⟩, ⟨0, 2789720997669556464498⟩)
  | .residual .third => (⟨2789720997669556464498, 0⟩, ⟨2789724750662289165032, 0⟩)
  | .score .fourth => (⟨2374087916413868497668, 0⟩, ⟨2374091110258236639312, 0⟩)
  | .residual .fourth => (⟨484344337805571502332, 0⟩, ⟨484344989390723360688, 0⟩)
  | .score .fifth => (⟨3070635666558237735726, 0⟩, ⟨3070639797463568767384, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0258_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0258 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0258_first hr
  · exact w150D6Samples0258_second hr
  · exact w150D6Samples0258_third hr
  · exact w150D6Samples0258_fourth hr
  · exact w150D6Samples0258_fifth hr

theorem w150D6Charge0258_checked :
    blockCheck w150D6Packet0258 w150D6Samples0258 MeshSide.shared 20000000 w150D6Charge0258 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0258_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0258 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0258 b :=
  blockPrices_sound w150D6Charge0258_checked w150D6Charge0258_columns hb

theorem w150D6Charge0258_peak :
    packetPeaks w150D6Packet0258 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0258_checked w150D6Charge0258_columns (by decide)

def w150D6Charge0259 : Component → Lanes × Lanes
  | .rough => (⟨24286427497477880000000, 0⟩, ⟨24286446157656560000000, 0⟩)
  | .score .first => (⟨0, 224556325718119310793448⟩, ⟨0, 224556153183153329228404⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 291437353891878720000000⟩, ⟨0, 291437129969734560000000⟩)
  | .residual .second => (⟨291437129969734560000000, 0⟩, ⟨291437353891878720000000, 0⟩)
  | .score .third => (⟨0, 109569343728807733906424⟩, ⟨0, 109569259542611097421052⟩)
  | .residual .third => (⟨109569259542611097421052, 0⟩, ⟨109569343728807733906424, 0⟩)
  | .score .fourth => (⟨76907135364436774728632, 0⟩, ⟨76907194455090919574384, 0⟩)
  | .residual .fourth => (⟨214529994605297785271368, 0⟩, ⟨214530159436787800425616, 0⟩)
  | .score .fifth => (⟨120581794372777457239772, 0⟩, ⟨120581887020320155099064, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0259_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0259 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0259_first hr
  · exact w150D6Samples0259_second hr
  · exact w150D6Samples0259_third hr
  · exact w150D6Samples0259_fourth hr
  · exact w150D6Samples0259_fifth hr

theorem w150D6Charge0259_checked :
    blockCheck w150D6Packet0259 w150D6Samples0259 MeshSide.shared 20000000 w150D6Charge0259 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0259_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0259 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0259 b :=
  blockPrices_sound w150D6Charge0259_checked w150D6Charge0259_columns hb

theorem w150D6Charge0259_peak :
    packetPeaks w150D6Packet0259 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0259_checked w150D6Charge0259_columns (by decide)

def w150D6Charge0260 : Component → Lanes × Lanes
  | .rough => (⟨198965714039892040000000, 0⟩, ⟨198965905437509640000000, 0⟩)
  | .score .first => (⟨0, 1839670257978044889216012⟩, ⟨0, 1839668488285374316749932⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2387590865250115680000000⟩, ⟨0, 2387588568478704480000000⟩)
  | .residual .second => (⟨2387588568478704480000000, 0⟩, ⟨2387590865250115680000000, 0⟩)
  | .score .third => (⟨0, 889225428181189483427328⟩, ⟨0, 889224572780219709367808⟩)
  | .residual .third => (⟨889224572780219709367808, 0⟩, ⟨889225428181189483427328, 0⟩)
  | .score .fourth => (⟨565947866128199681264368, 0⟩, ⟨565948410548999945490288, 0⟩)
  | .residual .fourth => (⟨1821640702350504798735632, 0⟩, ⟨1821642454701115734509712, 0⟩)
  | .score .fifth => (⟨953228102431429028665456, 0⟩, ⟨953229019401414109434096, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0260_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0260 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0260_first hr
  · exact w150D6Samples0260_second hr
  · exact w150D6Samples0260_third hr
  · exact w150D6Samples0260_fourth hr
  · exact w150D6Samples0260_fifth hr

theorem w150D6Charge0260_checked :
    blockCheck w150D6Packet0260 w150D6Samples0260 MeshSide.shared 20000000 w150D6Charge0260 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0260_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0260 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0260 b :=
  blockPrices_sound w150D6Charge0260_checked w150D6Charge0260_columns hb

theorem w150D6Charge0260_peak :
    packetPeaks w150D6Packet0260 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0260_checked w150D6Charge0260_columns (by decide)

def w150D6Charge0261 : Component → Lanes × Lanes
  | .rough => (⟨19767337631058780000000, 0⟩, ⟨19767344718168860000000, 0⟩)
  | .score .first => (⟨0, 182771998434858165690538⟩, ⟨0, 182771932906316476484874⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 237208136618026320000000⟩, ⟨0, 237208051572705360000000⟩)
  | .residual .second => (⟨237208051572705360000000, 0⟩, ⟨237208136618026320000000, 0⟩)
  | .score .third => (⟨0, 89181223715107221334094⟩, ⟨0, 89181191741306058391662⟩)
  | .residual .third => (⟨89181191741306058391662, 0⟩, ⟨89181223715107221334094, 0⟩)
  | .score .fourth => (⟨62596662730417590344892, 0⟩, ⟨62596685172966389332604, 0⟩)
  | .residual .fourth => (⟨174611388842287769655108, 0⟩, ⟨174611451445059930667396, 0⟩)
  | .score .fifth => (⟨98144572386083875829982, 0⟩, ⟨98144607573492581887934, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0261_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0261 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0261_first hr
  · exact w150D6Samples0261_second hr
  · exact w150D6Samples0261_third hr
  · exact w150D6Samples0261_fourth hr
  · exact w150D6Samples0261_fifth hr

theorem w150D6Charge0261_checked :
    blockCheck w150D6Packet0261 w150D6Samples0261 MeshSide.shared 20000000 w150D6Charge0261 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0261_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0261 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0261 b :=
  blockPrices_sound w150D6Charge0261_checked w150D6Charge0261_columns hb

theorem w150D6Charge0261_peak :
    packetPeaks w150D6Packet0261 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0261_checked w150D6Charge0261_columns (by decide)

def w150D6Charge0262 : Component → Lanes × Lanes
  | .rough => (⟨18257768240496200000000, 0⟩, ⟨18257774702604100000000, 0⟩)
  | .score .first => (⟨0, 168814275106012930829030⟩, ⟨0, 168814215356340335748460⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 219093296431249200000000⟩, ⟨0, 219093218885954400000000⟩)
  | .residual .second => (⟨219093218885954400000000, 0⟩, ⟨219093296431249200000000, 0⟩)
  | .score .third => (⟨0, 80825844919762411902750⟩, ⟨0, 80825816312479241425500⟩)
  | .residual .third => (⟨80825816312479241425500, 0⟩, ⟨80825844919762411902750, 0⟩)
  | .score .fourth => (⟨46050236015922009037400, 0⟩, ⟨46050252314825031330700, 0⟩)
  | .residual .fourth => (⟨173042982870032390962600, 0⟩, ⟨173043044116424168669300, 0⟩)
  | .score .fifth => (⟨84293302444285094935580, 0⟩, ⟨84293332278841458408190, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0262_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0262 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0262_first hr
  · exact w150D6Samples0262_second hr
  · exact w150D6Samples0262_third hr
  · exact w150D6Samples0262_fourth hr
  · exact w150D6Samples0262_fifth hr

theorem w150D6Charge0262_checked :
    blockCheck w150D6Packet0262 w150D6Samples0262 MeshSide.shared 20000000 w150D6Charge0262 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0262_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0262 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0262 b :=
  blockPrices_sound w150D6Charge0262_checked w150D6Charge0262_columns hb

theorem w150D6Charge0262_peak :
    packetPeaks w150D6Packet0262 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0262_checked w150D6Charge0262_columns (by decide)

def w150D6Charge0263 : Component → Lanes × Lanes
  | .rough => (⟨513914863100800000000, 0⟩, ⟨513914981045680000000, 0⟩)
  | .score .first => (⟨0, 4752926881172384385704⟩, ⟨0, 4752925790627653540704⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6166979772548160000000⟩, ⟨0, 6166978357209600000000⟩)
  | .residual .second => (⟨6166978357209600000000, 0⟩, ⟨6166979772548160000000, 0⟩)
  | .score .third => (⟨0, 2287186264201824179284⟩, ⟨0, 2287185746838813561348⟩)
  | .residual .third => (⟨2287185746838813561348, 0⟩, ⟨2287186264201824179284, 0⟩)
  | .score .fourth => (⟨1162098578523862987708, 0⟩, ⟨1162098838207282455484, 0⟩)
  | .residual .fourth => (⟨5004879778685737012292, 0⟩, ⟨5004880934340877544516, 0⟩)
  | .score .fifth => (⟨2322229822499561267652, 0⟩, ⟨2322230346755161992052, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0263_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0263 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0263_first hr
  · exact w150D6Samples0263_second hr
  · exact w150D6Samples0263_third hr
  · exact w150D6Samples0263_fourth hr
  · exact w150D6Samples0263_fifth hr

theorem w150D6Charge0263_checked :
    blockCheck w150D6Packet0263 w150D6Samples0263 MeshSide.shared 20000000 w150D6Charge0263 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0263_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0263 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0263 b :=
  blockPrices_sound w150D6Charge0263_checked w150D6Charge0263_columns hb

theorem w150D6Charge0263_peak :
    packetPeaks w150D6Packet0263 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0263_checked w150D6Charge0263_columns (by decide)

def w150D6Charge0264 : Component → Lanes × Lanes
  | .rough => (⟨1461937022178720000000, 0⟩, ⟨1461938371777240000000, 0⟩)
  | .score .first => (⟨0, 13899666632949837883108⟩, ⟨0, 13899653801376442954224⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 17543260461326880000000⟩, ⟨0, 17543244266144640000000⟩)
  | .residual .second => (⟨17543244266144640000000, 0⟩, ⟨17543260461326880000000, 0⟩)
  | .score .third => (⟨0, 6786774192755779756604⟩, ⟨0, 6786767927498240218512⟩)
  | .residual .third => (⟨6786767927498240218512, 0⟩, ⟨6786774192755779756604, 0⟩)
  | .score .fourth => (⟨3411193353650152385232, 0⟩, ⟨3411196502719798804844, 0⟩)
  | .residual .fourth => (⟨14132050912494487614768, 0⟩, ⟨14132063958607081195156, 0⟩)
  | .score .fifth => (⟨7470931940047739626224, 0⟩, ⟨7470938836896602707108, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0264_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0264 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0264_first hr
  · exact w150D6Samples0264_second hr
  · exact w150D6Samples0264_third hr
  · exact w150D6Samples0264_fourth hr
  · exact w150D6Samples0264_fifth hr

theorem w150D6Charge0264_checked :
    blockCheck w150D6Packet0264 w150D6Samples0264 MeshSide.shared 20000000 w150D6Charge0264 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0264_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0264 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0264 b :=
  blockPrices_sound w150D6Charge0264_checked w150D6Charge0264_columns hb

theorem w150D6Charge0264_peak :
    packetPeaks w150D6Packet0264 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0264_checked w150D6Charge0264_columns (by decide)

def w150D6Charge0265 : Component → Lanes × Lanes
  | .rough => (⟨6662518789476640000000, 0⟩, ⟨6662524569911260000000, 0⟩)
  | .score .first => (⟨0, 63345262867014205994842⟩, ⟨0, 63345207908395044855088⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 79950294838935120000000⟩, ⟨0, 79950225473719680000000⟩)
  | .residual .second => (⟨79950225473719680000000, 0⟩, ⟨79950294838935120000000, 0⟩)
  | .score .third => (⟨0, 30647642336699903609544⟩, ⟨0, 30647615746675217697216⟩)
  | .residual .third => (⟨30647615746675217697216, 0⟩, ⟨30647642336699903609544, 0⟩)
  | .score .fourth => (⟨13399097471565223382576, 0⟩, ⟨13399109096689196575034, 0⟩)
  | .residual .fourth => (⟨66551128002154456617424, 0⟩, ⟨66551185742245923424966, 0⟩)
  | .score .fifth => (⟨32887699806606874655968, 0⟩, ⟨32887728340139693287012, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0265_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0265 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0265_first hr
  · exact w150D6Samples0265_second hr
  · exact w150D6Samples0265_third hr
  · exact w150D6Samples0265_fourth hr
  · exact w150D6Samples0265_fifth hr

theorem w150D6Charge0265_checked :
    blockCheck w150D6Packet0265 w150D6Samples0265 MeshSide.shared 20000000 w150D6Charge0265 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0265_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0265 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0265 b :=
  blockPrices_sound w150D6Charge0265_checked w150D6Charge0265_columns hb

theorem w150D6Charge0265_peak :
    packetPeaks w150D6Packet0265 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0265_checked w150D6Charge0265_columns (by decide)

def w150D6Charge0266 : Component → Lanes × Lanes
  | .rough => (⟨1330301174189700000000, 0⟩, ⟨1330301802695700000000, 0⟩)
  | .score .first => (⟨0, 12648106059493957994190⟩, ⟨0, 12648100083849535863990⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 15963621632348400000000⟩, ⟨0, 15963614090276400000000⟩)
  | .residual .second => (⟨15963614090276400000000, 0⟩, ⟨15963621632348400000000, 0⟩)
  | .score .third => (⟨0, 6175676155306060727970⟩, ⟨0, 6175673237585052005370⟩)
  | .residual .third => (⟨6175673237585052005370, 0⟩, ⟨6175676155306060727970, 0⟩)
  | .score .fourth => (⟨3104042414211563637570, 0⟩, ⟨3104043880728559516170, 0⟩)
  | .residual .fourth => (⟨12859571676064836362430, 0⟩, ⟨12859577751619840483830, 0⟩)
  | .score .fifth => (⟨6798233700467749083990, 0⟩, ⟨6798236912319886814190, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0266_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0266 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0266_first hr
  · exact w150D6Samples0266_second hr
  · exact w150D6Samples0266_third hr
  · exact w150D6Samples0266_fourth hr
  · exact w150D6Samples0266_fifth hr

theorem w150D6Charge0266_checked :
    blockCheck w150D6Packet0266 w150D6Samples0266 MeshSide.shared 20000000 w150D6Charge0266 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0266_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0266 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0266 b :=
  blockPrices_sound w150D6Charge0266_checked w150D6Charge0266_columns hb

theorem w150D6Charge0266_peak :
    packetPeaks w150D6Packet0266 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0266_checked w150D6Charge0266_columns (by decide)

def w150D6Charge0267 : Component → Lanes × Lanes
  | .rough => (⟨16607540406966340000000, 0⟩, ⟨16607550805749700000000, 0⟩)
  | .score .first => (⟨0, 157899555990908763715990⟩, ⟨0, 157899457122430527829078⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 199290609668996400000000⟩, ⟨0, 199290484883596080000000⟩)
  | .residual .second => (⟨199290484883596080000000, 0⟩, ⟨199290609668996400000000, 0⟩)
  | .score .third => (⟨0, 75692179502447748715990⟩, ⟨0, 75692132107947144829078⟩)
  | .residual .third => (⟨75692132107947144829078, 0⟩, ⟨75692179502447748715990, 0⟩)
  | .score .fourth => (⟨28048370365820887738058, 0⟩, ⟨28048387928260592106890, 0⟩)
  | .residual .fourth => (⟨171242114517775192261942, 0⟩, ⟨171242221740735807893110, 0⟩)
  | .score .fifth => (⟨79087693212015075739138, 0⟩, ⟨79087742732640526628290, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0267_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0267 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0267_first hr
  · exact w150D6Samples0267_second hr
  · exact w150D6Samples0267_third hr
  · exact w150D6Samples0267_fourth hr
  · exact w150D6Samples0267_fifth hr

theorem w150D6Charge0267_checked :
    blockCheck w150D6Packet0267 w150D6Samples0267 MeshSide.shared 20000000 w150D6Charge0267 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0267_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0267 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0267 b :=
  blockPrices_sound w150D6Charge0267_checked w150D6Charge0267_columns hb

theorem w150D6Charge0267_peak :
    packetPeaks w150D6Packet0267 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0267_checked w150D6Charge0267_columns (by decide)

def w150D6Charge0268 : Component → Lanes × Lanes
  | .rough => (⟨270430321411640000000, 0⟩, ⟨270430354127360000000, 0⟩)
  | .score .first => (⟨0, 2575391473532524230512⟩, ⟨0, 2575391162432002698468⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3245164249528320000000⟩, ⟨0, 3245163856939680000000⟩)
  | .residual .second => (⟨3245163856939680000000, 0⟩, ⟨3245164249528320000000, 0⟩)
  | .score .third => (⟨0, 1225257851516047465390⟩, ⟨0, 1225257703743192944070⟩)
  | .residual .third => (⟨1225257703743192944070, 0⟩, ⟨1225257851516047465390, 0⟩)
  | .score .fourth => (⟨371741646058496426070, 0⟩, ⟨371741690795311879090, 0⟩)
  | .residual .fourth => (⟨2873422210881183573930, 0⟩, ⟨2873422558733008120910, 0⟩)
  | .score .fifth => (⟨1251532318516358933138, 0⟩, ⟨1251532468744897693922, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0268_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0268 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0268_first hr
  · exact w150D6Samples0268_second hr
  · exact w150D6Samples0268_third hr
  · exact w150D6Samples0268_fourth hr
  · exact w150D6Samples0268_fifth hr

theorem w150D6Charge0268_checked :
    blockCheck w150D6Packet0268 w150D6Samples0268 MeshSide.shared 20000000 w150D6Charge0268 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0268_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0268 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0268 b :=
  blockPrices_sound w150D6Charge0268_checked w150D6Charge0268_columns hb

theorem w150D6Charge0268_peak :
    packetPeaks w150D6Packet0268 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0268_checked w150D6Charge0268_columns (by decide)

def w150D6Charge0269 : Component → Lanes × Lanes
  | .rough => (⟨96832850778020000000, 0⟩, ⟨96832852229560000000, 0⟩)
  | .score .first => (⟨0, 945982898834130809556⟩, ⟨0, 945982884653695292502⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1161994226754720000000⟩, ⟨0, 1161994209336240000000⟩)
  | .residual .second => (⟨1161994209336240000000, 0⟩, ⟨1161994226754720000000, 0⟩)
  | .score .third => (⟨0, 458094300940303587616⟩, ⟨0, 458094294073396476272⟩)
  | .residual .third => (⟨458094294073396476272, 0⟩, ⟨458094300940303587616, 0⟩)
  | .score .fourth => (⟨114048046754748418452, 0⟩, ⟨114048048464346973656, 0⟩)
  | .residual .fourth => (⟨1047946162581491581548, 0⟩, ⟨1047946178290373026344, 0⟩)
  | .score .fifth => (⟨492059617211136638720, 0⟩, ⟨492059624587189404160, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0269_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0269 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0269_first hr
  · exact w150D6Samples0269_second hr
  · exact w150D6Samples0269_third hr
  · exact w150D6Samples0269_fourth hr
  · exact w150D6Samples0269_fifth hr

theorem w150D6Charge0269_checked :
    blockCheck w150D6Packet0269 w150D6Samples0269 MeshSide.shared 20000000 w150D6Charge0269 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0269_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0269 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0269 b :=
  blockPrices_sound w150D6Charge0269_checked w150D6Charge0269_columns hb

theorem w150D6Charge0269_peak :
    packetPeaks w150D6Packet0269 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0269_checked w150D6Charge0269_columns (by decide)

def w150D6Charge0270 : Component → Lanes × Lanes
  | .rough => (⟨16141606570280000000, 0⟩, ⟨16141606739540000000, 0⟩)
  | .score .first => (⟨0, 157691151130310725854⟩, ⟨0, 157691149476769992828⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 193699280874480000000⟩, ⟨0, 193699278843360000000⟩)
  | .residual .second => (⟨193699278843360000000, 0⟩, ⟨193699280874480000000, 0⟩)
  | .score .third => (⟨0, 77045201280452344602⟩, ⟨0, 77045200472560603764⟩)
  | .residual .third => (⟨77045200472560603764, 0⟩, ⟨77045201280452344602, 0⟩)
  | .score .fourth => (⟨24212487335131537344, 0⟩, ⟨24212487589022349792, 0⟩)
  | .residual .fourth => (⟨169486791508228462656, 0⟩, ⟨169486793285457650208, 0⟩)
  | .score .fifth => (⟨84833932411206274820, 0⟩, ⟨84833933300770231010, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0270_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0270 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0270_first hr
  · exact w150D6Samples0270_second hr
  · exact w150D6Samples0270_third hr
  · exact w150D6Samples0270_fourth hr
  · exact w150D6Samples0270_fifth hr

theorem w150D6Charge0270_checked :
    blockCheck w150D6Packet0270 w150D6Samples0270 MeshSide.shared 20000000 w150D6Charge0270 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0270_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0270 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0270 b :=
  blockPrices_sound w150D6Charge0270_checked w150D6Charge0270_columns hb

theorem w150D6Charge0270_peak :
    packetPeaks w150D6Packet0270 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0270_checked w150D6Charge0270_columns (by decide)

def w150D6Charge0271 : Component → Lanes × Lanes
  | .rough => (⟨133145193608720000000, 0⟩, ⟨133145196248920000000, 0⟩)
  | .score .first => (⟨0, 1300726724591337601092⟩, ⟨0, 1300726698798603090072⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1597742354987040000000⟩, ⟨0, 1597742323304640000000⟩)
  | .residual .second => (⟨1597742323304640000000, 0⟩, ⟨1597742354987040000000, 0⟩)
  | .score .third => (⟨0, 624246712361869331828⟩, ⟨0, 624246699983381662648⟩)
  | .residual .third => (⟨624246699983381662648, 0⟩, ⟨624246712361869331828, 0⟩)
  | .score .fourth => (⟨113913755101953926688, 0⟩, ⟨113913757360804494768, 0⟩)
  | .residual .fourth => (⟨1483828568202686073312, 0⟩, ⟨1483828597626235505232, 0⟩)
  | .score .fifth => (⟨653405444125613899160, 0⟩, ⟨653405457082304312260, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0271_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0271 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0271_first hr
  · exact w150D6Samples0271_second hr
  · exact w150D6Samples0271_third hr
  · exact w150D6Samples0271_fourth hr
  · exact w150D6Samples0271_fifth hr

theorem w150D6Charge0271_checked :
    blockCheck w150D6Packet0271 w150D6Samples0271 MeshSide.shared 20000000 w150D6Charge0271 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0271_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0271 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0271 b :=
  blockPrices_sound w150D6Charge0271_checked w150D6Charge0271_columns hb

theorem w150D6Charge0271_peak :
    packetPeaks w150D6Packet0271 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0271_checked w150D6Charge0271_columns (by decide)

def w150D6Charge0272 : Component → Lanes × Lanes
  | .rough => (⟨236433929799240000000, 0⟩, ⟨236433954814180000000, 0⟩)
  | .score .first => (⟨0, 2309778890202501233718⟩, ⟨0, 2309778645825671361324⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2837207457770160000000⟩, ⟨0, 2837207157590880000000⟩)
  | .residual .second => (⟨2837207157590880000000, 0⟩, ⟨2837207457770160000000, 0⟩)
  | .score .third => (⟨0, 1098509557918331883276⟩, ⟨0, 1098509441694963279768⟩)
  | .residual .third => (⟨1098509441694963279768, 0⟩, ⟨1098509557918331883276, 0⟩)
  | .score .fourth => (⟨126099246538053022968, 0⟩, ⟨126099259879476095676, 0⟩)
  | .residual .fourth => (⟨2711107911052826977032, 0⟩, ⟨2711108197890683904324, 0⟩)
  | .score .fifth => (⟨1119135181142073619800, 0⟩, ⟨1119135299547665541100, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0272_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0272 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0272_first hr
  · exact w150D6Samples0272_second hr
  · exact w150D6Samples0272_third hr
  · exact w150D6Samples0272_fourth hr
  · exact w150D6Samples0272_fifth hr

theorem w150D6Charge0272_checked :
    blockCheck w150D6Packet0272 w150D6Samples0272 MeshSide.shared 20000000 w150D6Charge0272 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0272_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0272 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0272 b :=
  blockPrices_sound w150D6Charge0272_checked w150D6Charge0272_columns hb

theorem w150D6Charge0272_peak :
    packetPeaks w150D6Packet0272 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0272_checked w150D6Charge0272_columns (by decide)

def w150D6ChargePage017 : Component → Lanes × Lanes
  | .rough => (⟨295429248703133600000000, 0⟩, ⟨295429493328102240000000, 0⟩)
  | .score .first => (⟨0, 2737010580925444213020672⟩, ⟨0, 2737008314928790046341296⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3545153919937226880000000⟩, ⟨0, 3545150984437603200000000⟩)
  | .residual .second => (⟨3545150984437603200000000, 0⟩, ⟨3545153919937226880000000, 0⟩)
  | .score .third => (⟨0, 1324674102486442552910648⟩, ⟨0, 1324673004556162126687754⟩)
  | .residual .third => (⟨1324673004556162126687754, 0⟩, ⟨1324674102486442552910648, 0⟩)
  | .score .fourth => (⟨823724131000661840122564, 0⟩, ⟨823724817731961409563358, 0⟩)
  | .residual .fourth => (⟨2721426853436941359877436, 0⟩, ⟨2721429102205265470436642, 0⟩)
  | .score .fifth => (⟨1419783264787323184967014, 0⟩, ⟨1419784442677755257474588, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage017_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page017.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage017 b := by
  have h1 := w150D6Charge0257_price hb
  have h2 := w150D6Charge0258_price hb
  have h3 := w150D6Charge0259_price hb
  have h4 := w150D6Charge0260_price hb
  have h5 := w150D6Charge0261_price hb
  have h6 := w150D6Charge0262_price hb
  have h7 := w150D6Charge0263_price hb
  have h8 := w150D6Charge0264_price hb
  have h9 := w150D6Charge0265_price hb
  have h10 := w150D6Charge0266_price hb
  have h11 := w150D6Charge0267_price hb
  have h12 := w150D6Charge0268_price hb
  have h13 := w150D6Charge0269_price hb
  have h14 := w150D6Charge0270_price hb
  have h15 := w150D6Charge0271_price hb
  have h16 := w150D6Charge0272_price hb
  simp only [w150D6Page017, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage017_peak :
    packetPeaks (w150D6Page017.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page017, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0257_peak, w150D6Charge0258_peak, w150D6Charge0259_peak, w150D6Charge0260_peak, w150D6Charge0261_peak, w150D6Charge0262_peak, w150D6Charge0263_peak, w150D6Charge0264_peak, w150D6Charge0265_peak, w150D6Charge0266_peak, w150D6Charge0267_peak, w150D6Charge0268_peak, w150D6Charge0269_peak, w150D6Charge0270_peak, w150D6Charge0271_peak, w150D6Charge0272_peak]


end Goldbach.DS7.Finite
