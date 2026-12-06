import Goldbach.DoubleSieve7Data150DegreeD6Page026
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0092
import Goldbach.DoubleSieve7Data150SamplesD6Part0093
import Goldbach.DoubleSieve7Data150SamplesD6Part0094
import Goldbach.DoubleSieve7Data150SamplesD6Part0095

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0401 : Component → Lanes × Lanes
  | .rough => (⟨1743738659852088240000000, 0⟩, ⟨1743746319431655080000000, 0⟩)
  | .score .first => (⟨0, 15251081693540885247010180⟩, ⟨0, 15251014701643950303026040⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 20924955833179860960000000⟩, ⟨0, 20924863918225058880000000⟩)
  | .residual .second => (⟨20924863918225058880000000, 0⟩, ⟨20924955833179860960000000, 0⟩)
  | .score .third => (⟨0, 8222441690314616786529596⟩, ⟨0, 8222405572419680558298888⟩)
  | .residual .third => (⟨8222405572419680558298888, 0⟩, ⟨8222441690314616786529596, 0⟩)
  | .score .fourth => (⟨8834954110050357434851992, 0⟩, ⟨8834992918637637968645364, 0⟩)
  | .residual .fourth => (⟨12089909808174701445148008, 0⟩, ⟨12089962914542222991354636, 0⟩)
  | .score .fifth => (⟨8494164103828040776744056, 0⟩, ⟨8494201415454665253768452, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0401_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0401 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0401_first hr
  · exact w150D6Samples0401_second hr
  · exact w150D6Samples0401_third hr
  · exact w150D6Samples0401_fourth hr
  · exact w150D6Samples0401_fifth hr

theorem w150D6Charge0401_checked :
    blockCheck w150D6Packet0401 w150D6Samples0401 MeshSide.shared 20000000 w150D6Charge0401 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0401_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0401 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0401 b :=
  blockPrices_sound w150D6Charge0401_checked w150D6Charge0401_columns hb

theorem w150D6Charge0401_peak :
    packetPeaks w150D6Packet0401 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0401_checked w150D6Charge0401_columns (by decide)

def w150D6Charge0402 : Component → Lanes × Lanes
  | .rough => (⟨68441298327342560000000, 0⟩, ⟨68441313986397100000000, 0⟩)
  | .score .first => (⟨0, 598598580073295880540350⟩, ⟨0, 598598443116722913555760⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 821295767836765200000000⟩, ⟨0, 821295579928110720000000⟩)
  | .residual .second => (⟨821295579928110720000000, 0⟩, ⟨821295767836765200000000, 0⟩)
  | .score .third => (⟨0, 322727398584608839052770⟩, ⟨0, 322727324746080008453072⟩)
  | .residual .third => (⟨322727324746080008453072, 0⟩, ⟨322727398584608839052770, 0⟩)
  | .score .fourth => (⟨346769698852481208705648, 0⟩, ⟨346769778191794749767430, 0⟩)
  | .residual .fourth => (⟨474525881075629511294352, 0⟩, ⟨474525989644970450232570, 0⟩)
  | .score .fifth => (⟨333393777896059357212464, 0⟩, ⟨333393854175023651572990, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0402_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0402 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0402_first hr
  · exact w150D6Samples0402_second hr
  · exact w150D6Samples0402_third hr
  · exact w150D6Samples0402_fourth hr
  · exact w150D6Samples0402_fifth hr

theorem w150D6Charge0402_checked :
    blockCheck w150D6Packet0402 w150D6Samples0402 MeshSide.shared 20000000 w150D6Charge0402 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0402_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0402 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0402 b :=
  blockPrices_sound w150D6Charge0402_checked w150D6Charge0402_columns hb

theorem w150D6Charge0402_peak :
    packetPeaks w150D6Packet0402 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0402_checked w150D6Charge0402_columns (by decide)

def w150D6Charge0403 : Component → Lanes × Lanes
  | .rough => (⟨302827554032187680000000, 0⟩, ⟨302827630706092860000000, 0⟩)
  | .score .first => (⟨0, 2641612288104852439111530⟩, ⟨0, 2641611619254961925477200⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3633931568473114320000000⟩, ⟨0, 3633930648386252160000000⟩)
  | .residual .second => (⟨3633930648386252160000000, 0⟩, ⟨3633931568473114320000000, 0⟩)
  | .score .third => (⟨0, 1274694799989707804811360⟩, ⟨0, 1274694476991526754706224⟩)
  | .residual .third => (⟨1274694476991526754706224, 0⟩, ⟨1274694799989707804811360, 0⟩)
  | .score .fourth => (⟨1312959709993334708168208, 0⟩, ⟨1312960042792945288404762, 0⟩)
  | .residual .fourth => (⟨2320970938392917451831792, 0⟩, ⟨2320971525680169031595238, 0⟩)
  | .score .fifth => (⟨1323166741749891441716432, 0⟩, ⟨1323167077018807317441924, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0403_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0403 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0403_first hr
  · exact w150D6Samples0403_second hr
  · exact w150D6Samples0403_third hr
  · exact w150D6Samples0403_fourth hr
  · exact w150D6Samples0403_fifth hr

theorem w150D6Charge0403_checked :
    blockCheck w150D6Packet0403 w150D6Samples0403 MeshSide.shared 20000000 w150D6Charge0403 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0403_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0403 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0403 b :=
  blockPrices_sound w150D6Charge0403_checked w150D6Charge0403_columns hb

theorem w150D6Charge0403_peak :
    packetPeaks w150D6Packet0403 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0403_checked w150D6Charge0403_columns (by decide)

def w150D6Charge0404 : Component → Lanes × Lanes
  | .rough => (⟨869734629768019540000000, 0⟩, ⟨869734912604704000000000, 0⟩)
  | .score .first => (⟨0, 7586768526046210275376000⟩, ⟨0, 7586766058838760541012510⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10436818951256448000000000⟩, ⟨0, 10436815557216234480000000⟩)
  | .residual .second => (⟨10436815557216234480000000, 0⟩, ⟨10436818951256448000000000, 0⟩)
  | .score .third => (⟨0, 3659580460721127643865600⟩, ⟨0, 3659579270630228653587656⟩)
  | .residual .third => (⟨3659579270630228653587656, 0⟩, ⟨3659580460721127643865600, 0⟩)
  | .score .fourth => (⟨3768855773585486816661646, 0⟩, ⟨3768856999212976770889600, 0⟩)
  | .residual .fourth => (⟨6667959783630747663338354, 0⟩, ⟨6667961952043471229110400, 0⟩)
  | .score .fifth => (⟨3798805520428863453531316, 0⟩, ⟨3798806755795976055481600, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0404_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0404 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0404_first hr
  · exact w150D6Samples0404_second hr
  · exact w150D6Samples0404_third hr
  · exact w150D6Samples0404_fourth hr
  · exact w150D6Samples0404_fifth hr

theorem w150D6Charge0404_checked :
    blockCheck w150D6Packet0404 w150D6Samples0404 MeshSide.shared 20000000 w150D6Charge0404 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0404_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0404 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0404 b :=
  blockPrices_sound w150D6Charge0404_checked w150D6Charge0404_columns hb

theorem w150D6Charge0404_peak :
    packetPeaks w150D6Packet0404 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0404_checked w150D6Charge0404_columns (by decide)

def w150D6Charge0405 : Component → Lanes × Lanes
  | .rough => (⟨54759818432399800000000, 0⟩, ⟨54759833449004580000000, 0⟩)
  | .score .first => (⟨0, 477674490102093045213270⟩, ⟨0, 477674359111025695983700⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 657118001388054960000000⟩, ⟨0, 657117821188797600000000⟩)
  | .residual .second => (⟨657117821188797600000000, 0⟩, ⟨657118001388054960000000, 0⟩)
  | .score .third => (⟨0, 230412754067976154849512⟩, ⟨0, 230412690882662281820720⟩)
  | .residual .third => (⟨230412690882662281820720, 0⟩, ⟨230412754067976154849512, 0⟩)
  | .score .fourth => (⟨237292906129873506092020, 0⟩, ⟨237292971201926161796742, 0⟩)
  | .residual .fourth => (⟨419824915058924093907980, 0⟩, ⟨419825030186128798203258, 0⟩)
  | .score .fifth => (⟨239178587857502409404920, 0⟩, ⟨239178653446659359011332, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0405_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0405 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0405_first hr
  · exact w150D6Samples0405_second hr
  · exact w150D6Samples0405_third hr
  · exact w150D6Samples0405_fourth hr
  · exact w150D6Samples0405_fifth hr

theorem w150D6Charge0405_checked :
    blockCheck w150D6Packet0405 w150D6Samples0405 MeshSide.shared 20000000 w150D6Charge0405 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0405_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0405 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0405 b :=
  blockPrices_sound w150D6Charge0405_checked w150D6Charge0405_columns hb

theorem w150D6Charge0405_peak :
    packetPeaks w150D6Packet0405 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0405_checked w150D6Charge0405_columns (by decide)

def w150D6Charge0406 : Component → Lanes × Lanes
  | .rough => (⟨2268007068995260000000, 0⟩, ⟨2268007371920700000000, 0⟩)
  | .score .first => (⟨0, 19784013147865077637050⟩, ⟨0, 19784010505421776093690⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 27216088463048400000000⟩, ⟨0, 27216084827943120000000⟩)
  | .residual .second => (⟨27216084827943120000000, 0⟩, ⟨27216088463048400000000, 0⟩)
  | .score .third => (⟨0, 9543086454004190475480⟩, ⟨0, 9543085179385907119064⟩)
  | .residual .third => (⟨9543085179385907119064, 0⟩, ⟨9543086454004190475480, 0⟩)
  | .score .fourth => (⟨9828045525559213068874, 0⟩, ⟨9828046838238108945930, 0⟩)
  | .residual .fourth => (⟨17388039302383906931126, 0⟩, ⟨17388041624810291054070, 0⟩)
  | .score .fifth => (⟨9906145482983599344604, 0⟩, ⟨9906146806093884210780, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0406_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0406 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0406_first hr
  · exact w150D6Samples0406_second hr
  · exact w150D6Samples0406_third hr
  · exact w150D6Samples0406_fourth hr
  · exact w150D6Samples0406_fifth hr

theorem w150D6Charge0406_checked :
    blockCheck w150D6Packet0406 w150D6Samples0406 MeshSide.shared 20000000 w150D6Charge0406 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0406_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0406 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0406 b :=
  blockPrices_sound w150D6Charge0406_checked w150D6Charge0406_columns hb

theorem w150D6Charge0406_peak :
    packetPeaks w150D6Packet0406 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0406_checked w150D6Charge0406_columns (by decide)

def w150D6Charge0407 : Component → Lanes × Lanes
  | .rough => (⟨917964282528194620000000, 0⟩, ⟨917964790932687360000000, 0⟩)
  | .score .first => (⟨0, 8247564728113162415134464⟩, ⟨0, 8247560160292039693924938⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 11015577491192248320000000⟩, ⟨0, 11015571390338335440000000⟩)
  | .residual .second => (⟨11015571390338335440000000, 0⟩, ⟨11015577491192248320000000, 0⟩)
  | .score .third => (⟨0, 3862517146134221246997504⟩, ⟨0, 3862515006922467401073368⟩)
  | .residual .third => (⟨3862515006922467401073368, 0⟩, ⟨3862517146134221246997504, 0⟩)
  | .score .fourth => (⟨3549467981605426634357646, 0⟩, ⟨3549469947439504312159488, 0⟩)
  | .residual .fourth => (⟨7466103408732908805642354, 0⟩, ⟨7466107543752744007840512, 0⟩)
  | .score .fifth => (⟨4075170796205805472381492, 0⟩, ⟨4075173053194645787352576, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0407_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0407 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0407_first hr
  · exact w150D6Samples0407_second hr
  · exact w150D6Samples0407_third hr
  · exact w150D6Samples0407_fourth hr
  · exact w150D6Samples0407_fifth hr

theorem w150D6Charge0407_checked :
    blockCheck w150D6Packet0407 w150D6Samples0407 MeshSide.shared 20000000 w150D6Charge0407 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0407_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0407 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0407 b :=
  blockPrices_sound w150D6Charge0407_checked w150D6Charge0407_columns hb

theorem w150D6Charge0407_peak :
    packetPeaks w150D6Packet0407 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0407_checked w150D6Charge0407_columns (by decide)

def w150D6Charge0408 : Component → Lanes × Lanes
  | .rough => (⟨81998235425657380000000, 0⟩, ⟨81998244811033960000000, 0⟩)
  | .score .first => (⟨0, 736723062094287456591804⟩, ⟨0, 736722977770246266929862⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 983978937732407520000000⟩, ⟨0, 983978825107888560000000⟩)
  | .residual .second => (⟨983978825107888560000000, 0⟩, ⟨983978937732407520000000, 0⟩)
  | .score .third => (⟨0, 345023719497706273769744⟩, ⟨0, 345023680006891025459432⟩)
  | .residual .third => (⟨345023680006891025459432, 0⟩, ⟨345023719497706273769744, 0⟩)
  | .score .fourth => (⟨317060387567503526193954, 0⟩, ⟨317060423857688558525268, 0⟩)
  | .residual .fourth => (⟨666918437540385033806046, 0⟩, ⟨666918513874718961474732, 0⟩)
  | .score .fifth => (⟨364019407625245899241708, 0⟩, ⟨364019449290279363150136, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0408_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0408 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0408_first hr
  · exact w150D6Samples0408_second hr
  · exact w150D6Samples0408_third hr
  · exact w150D6Samples0408_fourth hr
  · exact w150D6Samples0408_fifth hr

theorem w150D6Charge0408_checked :
    blockCheck w150D6Packet0408 w150D6Samples0408 MeshSide.shared 20000000 w150D6Charge0408 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0408_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0408 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0408 b :=
  blockPrices_sound w150D6Charge0408_checked w150D6Charge0408_columns hb

theorem w150D6Charge0408_peak :
    packetPeaks w150D6Packet0408 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0408_checked w150D6Charge0408_columns (by decide)

def w150D6Charge0409 : Component → Lanes × Lanes
  | .rough => (⟨6702584441565140000000, 0⟩, ⟨6702585273037820000000, 0⟩)
  | .score .first => (⟨0, 60220181025582531024618⟩, ⟨0, 60220173555116543990286⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 80431023276453840000000⟩, ⟨0, 80431013298781680000000⟩)
  | .residual .second => (⟨80431013298781680000000, 0⟩, ⟨80431023276453840000000, 0⟩)
  | .score .third => (⟨0, 28202443924054252277848⟩, ⟨0, 28202440425469649943496⟩)
  | .residual .third => (⟨28202440425469649943496, 0⟩, ⟨28202443924054252277848, 0⟩)
  | .score .fourth => (⟨25916704301195337048762, 0⟩, ⟨25916707516228548484206, 0⟩)
  | .residual .fourth => (⟨54514308997586342951238, 0⟩, ⟨54514315760225291515794, 0⟩)
  | .score .fifth => (⟨29755162477719518588924, 0⟩, ⟨29755166168923248266612, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0409_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0409 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0409_first hr
  · exact w150D6Samples0409_second hr
  · exact w150D6Samples0409_third hr
  · exact w150D6Samples0409_fourth hr
  · exact w150D6Samples0409_fifth hr

theorem w150D6Charge0409_checked :
    blockCheck w150D6Packet0409 w150D6Samples0409 MeshSide.shared 20000000 w150D6Charge0409 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0409_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0409 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0409 b :=
  blockPrices_sound w150D6Charge0409_checked w150D6Charge0409_columns hb

theorem w150D6Charge0409_peak :
    packetPeaks w150D6Packet0409 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0409_checked w150D6Charge0409_columns (by decide)

def w150D6Charge0410 : Component → Lanes × Lanes
  | .rough => (⟨134873950922300000000, 0⟩, ⟨134873958176640000000, 0⟩)
  | .score .first => (⟨0, 1211791248625607459136⟩, ⟨0, 1211791183448119933770⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1618487498119680000000⟩, ⟨0, 1618487411067600000000⟩)
  | .residual .second => (⟨1618487411067600000000, 0⟩, ⟨1618487498119680000000, 0⟩)
  | .score .third => (⟨0, 567508668273598692096⟩, ⟨0, 567508637749538389720⟩)
  | .residual .third => (⟨567508637749538389720, 0⟩, ⟨567508668273598692096, 0⟩)
  | .score .fourth => (⟨521513504896767784590, 0⟩, ⟨521513532946930571712, 0⟩)
  | .residual .fourth => (⟨1096973906170832215410, 0⟩, ⟨1096973965172749428288, 0⟩)
  | .score .fifth => (⟨598753564194988592180, 0⟩, ⟨598753596399590749824, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0410_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0410 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0410_first hr
  · exact w150D6Samples0410_second hr
  · exact w150D6Samples0410_third hr
  · exact w150D6Samples0410_fourth hr
  · exact w150D6Samples0410_fifth hr

theorem w150D6Charge0410_checked :
    blockCheck w150D6Packet0410 w150D6Samples0410 MeshSide.shared 20000000 w150D6Charge0410 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0410_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0410 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0410 b :=
  blockPrices_sound w150D6Charge0410_checked w150D6Charge0410_columns hb

theorem w150D6Charge0410_peak :
    packetPeaks w150D6Packet0410 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0410_checked w150D6Charge0410_columns (by decide)

def w150D6Charge0411 : Component → Lanes × Lanes
  | .rough => (⟨84539799904262640000000, 0⟩, ⟨84539834714647500000000, 0⟩)
  | .score .first => (⟨0, 761509207085642670342750⟩, ⟨0, 761508893524246879113816⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1014478016575770000000000⟩, ⟨0, 1014477598851151680000000⟩)
  | .residual .second => (⟨1014477598851151680000000, 0⟩, ⟨1014478016575770000000000, 0⟩)
  | .score .third => (⟨0, 398638181313316545983250⟩, ⟨0, 398638017168821134488168⟩)
  | .residual .third => (⟨398638017168821134488168, 0⟩, ⟨398638181313316545983250, 0⟩)
  | .score .fourth => (⟨388883645976267502559688, 0⟩, ⟨388883806104271088138250, 0⟩)
  | .residual .fourth => (⟨625593952874884177440312, 0⟩, ⟨625594210471498911861750, 0⟩)
  | .score .fifth => (⟨417864853137167644145784, 0⟩, ⟨417865025198567998119750, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0411_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0411 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0411_first hr
  · exact w150D6Samples0411_second hr
  · exact w150D6Samples0411_third hr
  · exact w150D6Samples0411_fourth hr
  · exact w150D6Samples0411_fifth hr

theorem w150D6Charge0411_checked :
    blockCheck w150D6Packet0411 w150D6Samples0411 MeshSide.shared 20000000 w150D6Charge0411 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0411_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0411 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0411 b :=
  blockPrices_sound w150D6Charge0411_checked w150D6Charge0411_columns hb

theorem w150D6Charge0411_peak :
    packetPeaks w150D6Packet0411 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0411_checked w150D6Charge0411_columns (by decide)

def w150D6Charge0412 : Component → Lanes × Lanes
  | .rough => (⟨2087430904273755620000000, 0⟩, ⟨2087438785580332900000000, 0⟩)
  | .score .first => (⟨0, 18803015877811729364298010⟩, ⟨0, 18802944885390905249631578⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 25049265426963994800000000⟩, ⟨0, 25049170851285067440000000⟩)
  | .residual .second => (⟨25049170851285067440000000, 0⟩, ⟨25049265426963994800000000, 0⟩)
  | .score .third => (⟨0, 9843085261467224698898230⟩, ⟨0, 9843048098043248957109494⟩)
  | .residual .third => (⟨9843048098043248957109494, 0⟩, ⟨9843085261467224698898230, 0⟩)
  | .score .fourth => (⟨9602196145446334486162654, 0⟩, ⟨9602232399509394728230430, 0⟩)
  | .residual .fourth => (⟨15446974705838732953837346, 0⟩, ⟨15447033027454600071769570, 0⟩)
  | .score .fifth => (⟨10317791256143686633512722, 0⟩, ⟨10317830212008488462145490, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0412_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0412 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0412_first hr
  · exact w150D6Samples0412_second hr
  · exact w150D6Samples0412_third hr
  · exact w150D6Samples0412_fourth hr
  · exact w150D6Samples0412_fifth hr

theorem w150D6Charge0412_checked :
    blockCheck w150D6Packet0412 w150D6Samples0412 MeshSide.shared 20000000 w150D6Charge0412 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0412_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0412 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0412 b :=
  blockPrices_sound w150D6Charge0412_checked w150D6Charge0412_columns hb

theorem w150D6Charge0412_peak :
    packetPeaks w150D6Packet0412 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0412_checked w150D6Charge0412_columns (by decide)

def w150D6Charge0413 : Component → Lanes × Lanes
  | .rough => (⟨5503004477314580000000, 0⟩, ⟨5503010273875680000000, 0⟩)
  | .score .first => (⟨0, 49569448584658113721392⟩, ⟨0, 49569396370992662590802⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 66036123286508160000000⟩, ⟨0, 66036053727774960000000⟩)
  | .residual .second => (⟨66036053727774960000000, 0⟩, ⟨66036123286508160000000, 0⟩)
  | .score .third => (⟨0, 25948832461417286676816⟩, ⟨0, 25948805128378576877246⟩)
  | .residual .third => (⟨25948805128378576877246, 0⟩, ⟨25948832461417286676816, 0⟩)
  | .score .fourth => (⟨25313857465777066007686, 0⟩, ⟨25313884129996962967056, 0⟩)
  | .residual .fourth => (⟨40722196261997893992314, 0⟩, ⟨40722239156511197032944, 0⟩)
  | .score .fifth => (⟨27200350134851545417898, 0⟩, ⟨27200378786198668253808, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0413_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0413 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0413_first hr
  · exact w150D6Samples0413_second hr
  · exact w150D6Samples0413_third hr
  · exact w150D6Samples0413_fourth hr
  · exact w150D6Samples0413_fifth hr

theorem w150D6Charge0413_checked :
    blockCheck w150D6Packet0413 w150D6Samples0413 MeshSide.shared 20000000 w150D6Charge0413 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0413_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0413 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0413 b :=
  blockPrices_sound w150D6Charge0413_checked w150D6Charge0413_columns hb

theorem w150D6Charge0413_peak :
    packetPeaks w150D6Packet0413 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0413_checked w150D6Charge0413_columns (by decide)

def w150D6Charge0414 : Component → Lanes × Lanes
  | .rough => (⟨43687663529000000000, 0⟩, ⟨43687676738720000000, 0⟩)
  | .score .first => (⟨0, 393525350327570253968⟩, ⟨0, 393525231338416360100⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 524252120864640000000⟩, ⟨0, 524251962348000000000⟩)
  | .residual .second => (⟨524251962348000000000, 0⟩, ⟨524252120864640000000, 0⟩)
  | .score .third => (⟨0, 206004377223013140464⟩, ⟨0, 206004314934048722300⟩)
  | .residual .third => (⟨206004314934048722300, 0⟩, ⟨206004377223013140464, 0⟩)
  | .score .fourth => (⟨200963544940745644300, 0⟩, ⟨200963605705546149424, 0⟩)
  | .residual .fourth => (⟨323288417407254355700, 0⟩, ⟨323288515159093850576, 0⟩)
  | .score .fifth => (⟨215940174037851074900, 0⟩, ⟨215940239331094186832, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0414_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0414 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0414_first hr
  · exact w150D6Samples0414_second hr
  · exact w150D6Samples0414_third hr
  · exact w150D6Samples0414_fourth hr
  · exact w150D6Samples0414_fifth hr

theorem w150D6Charge0414_checked :
    blockCheck w150D6Packet0414 w150D6Samples0414 MeshSide.shared 20000000 w150D6Charge0414 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0414_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0414 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0414 b :=
  blockPrices_sound w150D6Charge0414_checked w150D6Charge0414_columns hb

theorem w150D6Charge0414_peak :
    packetPeaks w150D6Packet0414 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0414_checked w150D6Charge0414_columns (by decide)

def w150D6Charge0415 : Component → Lanes × Lanes
  | .rough => (⟨56360734451667820000000, 0⟩, ⟨56360749286288480000000, 0⟩)
  | .score .first => (⟨0, 506379909616498274548752⟩, ⟨0, 506379776333070283761618⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 676328991435461760000000⟩, ⟨0, 676328813420013840000000⟩)
  | .residual .second => (⟨676328813420013840000000, 0⟩, ⟨676328991435461760000000, 0⟩)
  | .score .third => (⟨0, 237148921873218606657472⟩, ⟨0, 237148859453638660209848⟩)
  | .residual .third => (⟨237148859453638660209848, 0⟩, ⟨237148921873218606657472, 0⟩)
  | .score .fourth => (⟨217928547072654100063206, 0⟩, ⟨217928604433285721713584, 0⟩)
  | .residual .fourth => (⟨458400266347359739936794, 0⟩, ⟨458400387002176038286416, 0⟩)
  | .score .fifth => (⟨250205398468858917724612, 0⟩, ⟨250205464325030053191968, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0415_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0415 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0415_first hr
  · exact w150D6Samples0415_second hr
  · exact w150D6Samples0415_third hr
  · exact w150D6Samples0415_fourth hr
  · exact w150D6Samples0415_fifth hr

theorem w150D6Charge0415_checked :
    blockCheck w150D6Packet0415 w150D6Samples0415 MeshSide.shared 20000000 w150D6Charge0415 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0415_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0415 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0415 b :=
  blockPrices_sound w150D6Charge0415_checked w150D6Charge0415_columns hb

theorem w150D6Charge0415_peak :
    packetPeaks w150D6Packet0415 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0415_checked w150D6Charge0415_columns (by decide)

def w150D6Charge0416 : Component → Lanes × Lanes
  | .rough => (⟨524329512150961520000000, 0⟩, ⟨524329652700917140000000, 0⟩)
  | .score .first => (⟨0, 4710902631816748884295086⟩, ⟨0, 4710901369028820676726248⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6291955832411005680000000⟩, ⟨0, 6291954145811538240000000⟩)
  | .residual .second => (⟨6291954145811538240000000, 0⟩, ⟨6291955832411005680000000, 0⟩)
  | .score .third => (⟨0, 2206219992082899326676296⟩, ⟨0, 2206219400691357044242528⟩)
  | .residual .third => (⟨2206219400691357044242528, 0⟩, ⟨2206219992082899326676296, 0⟩)
  | .score .fourth => (⟨2027410925036148478711416, 0⟩, ⟨2027411468496909190750362, 0⟩)
  | .residual .fourth => (⟨4264543220775389761288584, 0⟩, ⟨4264544363914096489249638, 0⟩)
  | .score .fifth => (⟨2327685680342151220158032, 0⟩, ⟨2327686304293524331512124, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0416_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0416 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0416_first hr
  · exact w150D6Samples0416_second hr
  · exact w150D6Samples0416_third hr
  · exact w150D6Samples0416_fourth hr
  · exact w150D6Samples0416_fifth hr

theorem w150D6Charge0416_checked :
    blockCheck w150D6Packet0416 w150D6Samples0416 MeshSide.shared 20000000 w150D6Charge0416 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0416_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0416 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0416 b :=
  blockPrices_sound w150D6Charge0416_checked w150D6Charge0416_columns hb

theorem w150D6Charge0416_peak :
    packetPeaks w150D6Packet0416 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0416_checked w150D6Charge0416_columns (by decide)

def w150D6ChargePage026 : Component → Lanes × Lanes
  | .rough => (⟨6806777586748863700000000, 0⟩, ⟨6806794232757510520000000, 0⟩)
  | .score .first => (⟨0, 60453009953762464852558360⟩, ⟨0, 60452862141151067948111918⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 81681530793090126240000000⟩, ⟨0, 81681331040986364400000000⟩)
  | .residual .second => (⟨81681331040986364400000000, 0⟩, ⟨81681530793090126240000000, 0⟩)
  | .score .third => (⟨0, 30666958201931596269354038⟩, ⟨0, 30666880241642520200501224⟩)
  | .residual .third => (⟨30666880241642520200501224, 0⟩, ⟨30666958201931596269354038, 0⟩)
  | .score .fourth => (⟨30665560915658237532082290, 0⟩, ⟨30665640475501450636139608, 0⟩)
  | .residual .fourth => (⟨51015770125328126867917710, 0⟩, ⟨51015890317588675603860392, 0⟩)
  | .score .fifth => (⟨32009122475517060728792044, 0⟩, ⟨32009203649798614118416198, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage026_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page026.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage026 b := by
  have h1 := w150D6Charge0401_price hb
  have h2 := w150D6Charge0402_price hb
  have h3 := w150D6Charge0403_price hb
  have h4 := w150D6Charge0404_price hb
  have h5 := w150D6Charge0405_price hb
  have h6 := w150D6Charge0406_price hb
  have h7 := w150D6Charge0407_price hb
  have h8 := w150D6Charge0408_price hb
  have h9 := w150D6Charge0409_price hb
  have h10 := w150D6Charge0410_price hb
  have h11 := w150D6Charge0411_price hb
  have h12 := w150D6Charge0412_price hb
  have h13 := w150D6Charge0413_price hb
  have h14 := w150D6Charge0414_price hb
  have h15 := w150D6Charge0415_price hb
  have h16 := w150D6Charge0416_price hb
  simp only [w150D6Page026, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage026_peak :
    packetPeaks (w150D6Page026.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page026, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0401_peak, w150D6Charge0402_peak, w150D6Charge0403_peak, w150D6Charge0404_peak, w150D6Charge0405_peak, w150D6Charge0406_peak, w150D6Charge0407_peak, w150D6Charge0408_peak, w150D6Charge0409_peak, w150D6Charge0410_peak, w150D6Charge0411_peak, w150D6Charge0412_peak, w150D6Charge0413_peak, w150D6Charge0414_peak, w150D6Charge0415_peak, w150D6Charge0416_peak]


end Goldbach.DS7.Finite
