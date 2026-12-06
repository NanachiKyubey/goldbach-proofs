import Goldbach.DoubleSieve7Data150DegreeD6Page020
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0072
import Goldbach.DoubleSieve7Data150SamplesD6Part0073
import Goldbach.DoubleSieve7Data150SamplesD6Part0074
import Goldbach.DoubleSieve7Data150SamplesD6Part0075

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0305 : Component → Lanes × Lanes
  | .rough => (⟨4829360832628520000000, 0⟩, ⟨4829364656728480000000, 0⟩)
  | .score .first => (⟨0, 44653070104536686198384⟩, ⟨0, 44653034746303101014716⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 57952375880741760000000⟩, ⟨0, 57952329991542240000000⟩)
  | .residual .second => (⟨57952329991542240000000, 0⟩, ⟨57952375880741760000000, 0⟩)
  | .score .third => (⟨0, 23255271859681426942960⟩, ⟨0, 23255253445150632608540⟩)
  | .residual .third => (⟨23255253445150632608540, 0⟩, ⟨23255271859681426942960, 0⟩)
  | .score .fourth => (⟨17707682142895680685440, 0⟩, ⟨17707696164615929218560, 0⟩)
  | .residual .fourth => (⟨40244647848646559314560, 0⟩, ⟨40244679716125830781440, 0⟩)
  | .score .fifth => (⟨25761315510075972726832, 0⟩, ⟨25761335909016748914368, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0305_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0305 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0305_first hr
  · exact w150D6Samples0305_second hr
  · exact w150D6Samples0305_third hr
  · exact w150D6Samples0305_fourth hr
  · exact w150D6Samples0305_fifth hr

theorem w150D6Charge0305_checked :
    blockCheck w150D6Packet0305 w150D6Samples0305 MeshSide.shared 20000000 w150D6Charge0305 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0305_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0305 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0305 b :=
  blockPrices_sound w150D6Charge0305_checked w150D6Charge0305_columns hb

theorem w150D6Charge0305_peak :
    packetPeaks w150D6Packet0305 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0305_checked w150D6Charge0305_columns (by decide)

def w150D6Charge0306 : Component → Lanes × Lanes
  | .rough => (⟨649873474580160000000, 0⟩, ⟨649873741957460000000, 0⟩)
  | .score .first => (⟨0, 6008835493152027025918⟩, ⟨0, 6008833020939185399328⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7798484903489520000000⟩, ⟨0, 7798481694961920000000⟩)
  | .residual .second => (⟨7798481694961920000000, 0⟩, ⟨7798484903489520000000, 0⟩)
  | .score .third => (⟨0, 3129395193347662330670⟩, ⟨0, 3129393905821819372320⟩)
  | .residual .third => (⟨3129393905821819372320, 0⟩, ⟨3129395193347662330670, 0⟩)
  | .score .fourth => (⟨2382872872785784427520, 0⟩, ⟨2382873853170643773120, 0⟩)
  | .residual .fourth => (⟨5415608822176135572480, 0⟩, ⟨5415611050318876226880, 0⟩)
  | .score .fifth => (⟨3466627613985252617856, 0⟩, ⟨3466629040259085584536, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0306_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0306 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0306_first hr
  · exact w150D6Samples0306_second hr
  · exact w150D6Samples0306_third hr
  · exact w150D6Samples0306_fourth hr
  · exact w150D6Samples0306_fifth hr

theorem w150D6Charge0306_checked :
    blockCheck w150D6Packet0306 w150D6Samples0306 MeshSide.shared 20000000 w150D6Charge0306 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0306_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0306 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0306 b :=
  blockPrices_sound w150D6Charge0306_checked w150D6Charge0306_columns hb

theorem w150D6Charge0306_peak :
    packetPeaks w150D6Packet0306 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0306_checked w150D6Charge0306_columns (by decide)

def w150D6Charge0307 : Component → Lanes × Lanes
  | .rough => (⟨4259256985821740000000, 0⟩, ⟨4259258835494040000000, 0⟩)
  | .score .first => (⟨0, 39381781433651552546532⟩, ⟨0, 39381764331288663621442⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 51111106025928480000000⟩, ⟨0, 51111083829860880000000⟩)
  | .residual .second => (⟨51111083829860880000000, 0⟩, ⟨51111106025928480000000, 0⟩)
  | .score .third => (⟨0, 20509990274220227528580⟩, ⟨0, 20509981367327655667730⟩)
  | .residual .third => (⟨20509981367327655667730, 0⟩, ⟨20509990274220227528580, 0⟩)
  | .score .fourth => (⟨15617298330716971049280, 0⟩, ⟨15617305112858602634880, 0⟩)
  | .residual .fourth => (⟨35493785499143908950720, 0⟩, ⟨35493800913069877365120, 0⟩)
  | .score .fifth => (⟨22720203946849943214184, 0⟩, ⟨22720213813578349302864, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0307_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0307 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0307_first hr
  · exact w150D6Samples0307_second hr
  · exact w150D6Samples0307_third hr
  · exact w150D6Samples0307_fourth hr
  · exact w150D6Samples0307_fifth hr

theorem w150D6Charge0307_checked :
    blockCheck w150D6Packet0307 w150D6Samples0307 MeshSide.shared 20000000 w150D6Charge0307 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0307_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0307 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0307 b :=
  blockPrices_sound w150D6Charge0307_checked w150D6Charge0307_columns hb

theorem w150D6Charge0307_peak :
    packetPeaks w150D6Packet0307 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0307_checked w150D6Charge0307_columns (by decide)

def w150D6Charge0308 : Component → Lanes × Lanes
  | .rough => (⟨511666454500320000000, 0⟩, ⟨511666939498240000000, 0⟩)
  | .score .first => (⟨0, 4864774072166516103808⟩, ⟨0, 4864769460953392612944⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6140003273978880000000⟩, ⟨0, 6139997454003840000000⟩)
  | .residual .second => (⟨6139997454003840000000, 0⟩, ⟨6140003273978880000000, 0⟩)
  | .score .third => (⟨0, 2597696160646226656896⟩, ⟨0, 2597693698346755166928⟩)
  | .residual .third => (⟨2597693698346755166928, 0⟩, ⟨2597696160646226656896, 0⟩)
  | .score .fourth => (⟨1262113316655213335040, 0⟩, ⟨1262114512986002657280, 0⟩)
  | .residual .fourth => (⟨4877884137348626664960, 0⟩, ⟨4877888760992877342720, 0⟩)
  | .score .fifth => (⟨2846284440433399487424, 0⟩, ⟨2846287138366830919168, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0308_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0308 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0308_first hr
  · exact w150D6Samples0308_second hr
  · exact w150D6Samples0308_third hr
  · exact w150D6Samples0308_fourth hr
  · exact w150D6Samples0308_fifth hr

theorem w150D6Charge0308_checked :
    blockCheck w150D6Packet0308 w150D6Samples0308 MeshSide.shared 20000000 w150D6Charge0308 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0308_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0308 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0308 b :=
  blockPrices_sound w150D6Charge0308_checked w150D6Charge0308_columns hb

theorem w150D6Charge0308_peak :
    packetPeaks w150D6Packet0308 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0308_checked w150D6Charge0308_columns (by decide)

def w150D6Charge0309 : Component → Lanes × Lanes
  | .rough => (⟨137828157914880000000, 0⟩, ⟨137828250401960000000, 0⟩)
  | .score .first => (⟨0, 1310429201513488765532⟩, ⟨0, 1310428322174383456896⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1653939004823520000000⟩, ⟨0, 1653937894978560000000⟩)
  | .residual .second => (⟨1653937894978560000000, 0⟩, ⟨1653939004823520000000, 0⟩)
  | .score .third => (⟨0, 699744089873896938684⟩, ⟨0, 699743620323660097152⟩)
  | .residual .third => (⟨699743620323660097152, 0⟩, ⟨699744089873896938684, 0⟩)
  | .score .fourth => (⟨339976857940212879360, 0⟩, ⟨339977086075503477120, 0⟩)
  | .residual .fourth => (⟨1313961037038347120640, 0⟩, ⟨1313961918748016522880, 0⟩)
  | .score .fifth => (⟨766706783054262345216, 0⟩, ⟨766707297538912315472, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0309_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0309 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0309_first hr
  · exact w150D6Samples0309_second hr
  · exact w150D6Samples0309_third hr
  · exact w150D6Samples0309_fourth hr
  · exact w150D6Samples0309_fifth hr

theorem w150D6Charge0309_checked :
    blockCheck w150D6Packet0309 w150D6Samples0309 MeshSide.shared 20000000 w150D6Charge0309 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0309_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0309 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0309 b :=
  blockPrices_sound w150D6Charge0309_checked w150D6Charge0309_columns hb

theorem w150D6Charge0309_peak :
    packetPeaks w150D6Packet0309 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0309_checked w150D6Charge0309_columns (by decide)

def w150D6Charge0310 : Component → Lanes × Lanes
  | .rough => (⟨489381144438660000000, 0⟩, ⟨489381513566340000000, 0⟩)
  | .score .first => (⟨0, 4652891001575696049078⟩, ⟨0, 4652887492021671034422⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 5872578162796080000000⟩, ⟨0, 5872573733263920000000⟩)
  | .residual .second => (⟨5872573733263920000000, 0⟩, ⟨5872578162796080000000, 0⟩)
  | .score .third => (⟨0, 2484554659969180046886⟩, ⟨0, 2484552785934562792614⟩)
  | .residual .third => (⟨2484552785934562792614, 0⟩, ⟨2484554659969180046886, 0⟩)
  | .score .fourth => (⟨1207142766314798339520, 0⟩, ⟨1207143676831711020480, 0⟩)
  | .residual .fourth => (⟨4665430966949121660480, 0⟩, ⟨4665434485964368979520, 0⟩)
  | .score .fifth => (⟨2722316314868706891912, 0⟩, ⟨2722318368242272574088, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0310_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0310 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0310_first hr
  · exact w150D6Samples0310_second hr
  · exact w150D6Samples0310_third hr
  · exact w150D6Samples0310_fourth hr
  · exact w150D6Samples0310_fifth hr

theorem w150D6Charge0310_checked :
    blockCheck w150D6Packet0310 w150D6Samples0310 MeshSide.shared 20000000 w150D6Charge0310 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0310_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0310 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0310 b :=
  blockPrices_sound w150D6Charge0310_checked w150D6Charge0310_columns hb

theorem w150D6Charge0310_peak :
    packetPeaks w150D6Packet0310 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0310_checked w150D6Charge0310_columns (by decide)

def w150D6Charge0311 : Component → Lanes × Lanes
  | .rough => (⟨7870699198620000000, 0⟩, ⟨7870704578140000000, 0⟩)
  | .score .first => (⟨0, 74832271944256570138⟩, ⟨0, 74832220797412018554⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 94448454937680000000⟩, ⟨0, 94448390383440000000⟩)
  | .residual .second => (⟨94448390383440000000, 0⟩, ⟨94448454937680000000, 0⟩)
  | .score .third => (⟨0, 39958999665416696106⟩, ⟨0, 39958972353981519498⟩)
  | .residual .third => (⟨39958972353981519498, 0⟩, ⟨39958999665416696106, 0⟩)
  | .score .fourth => (⟨19414433333658392640, 0⟩, ⟨19414446603169750080, 0⟩)
  | .residual .fourth => (⟨75033957049781607360, 0⟩, ⟨75034008334510249920, 0⟩)
  | .score .fifth => (⟨43782914567344812984, 0⟩, ⟨43782944492394497848, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0311_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0311 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0311_first hr
  · exact w150D6Samples0311_second hr
  · exact w150D6Samples0311_third hr
  · exact w150D6Samples0311_fourth hr
  · exact w150D6Samples0311_fifth hr

theorem w150D6Charge0311_checked :
    blockCheck w150D6Packet0311 w150D6Samples0311 MeshSide.shared 20000000 w150D6Charge0311 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0311_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0311 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0311 b :=
  blockPrices_sound w150D6Charge0311_checked w150D6Charge0311_columns hb

theorem w150D6Charge0311_peak :
    packetPeaks w150D6Packet0311 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0311_checked w150D6Charge0311_columns (by decide)

def w150D6Charge0312 : Component → Lanes × Lanes
  | .rough => (⟨8817827151940000000, 0⟩, ⟨8817827193940000000, 0⟩)
  | .score .first => (⟨0, 86143426928773155294⟩, ⟨0, 86143426518465281094⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 105813926327280000000⟩, ⟨0, 105813925823280000000⟩)
  | .residual .second => (⟨105813925823280000000, 0⟩, ⟨105813926327280000000, 0⟩)
  | .score .third => (⟨0, 47073673314072254222⟩, ⟨0, 47073673089856669622⟩)
  | .residual .third => (⟨47073673089856669622, 0⟩, ⟨47073673314072254222, 0⟩)
  | .score .fourth => (⟨11169294754202143680, 0⟩, ⟨11169294807402367680, 0⟩)
  | .residual .fourth => (⟨94644631069077856320, 0⟩, ⟨94644631519877632320, 0⟩)
  | .score .fifth => (⟨51066107462699815512, 0⟩, ⟨51066107705931677112, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0312_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0312 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0312_first hr
  · exact w150D6Samples0312_second hr
  · exact w150D6Samples0312_third hr
  · exact w150D6Samples0312_fourth hr
  · exact w150D6Samples0312_fifth hr

theorem w150D6Charge0312_checked :
    blockCheck w150D6Packet0312 w150D6Samples0312 MeshSide.shared 20000000 w150D6Charge0312 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0312_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0312 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0312 b :=
  blockPrices_sound w150D6Charge0312_checked w150D6Charge0312_columns hb

theorem w150D6Charge0312_peak :
    packetPeaks w150D6Packet0312 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0312_checked w150D6Charge0312_columns (by decide)

def w150D6Charge0313 : Component → Lanes × Lanes
  | .rough => (⟨3432956529880000000, 0⟩, ⟨3432958155160000000, 0⟩)
  | .score .first => (⟨0, 33537375306220318116⟩, ⟨0, 33537359428477894788⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 41195497861920000000⟩, ⟨0, 41195478358560000000⟩)
  | .residual .second => (⟨41195478358560000000, 0⟩, ⟨41195497861920000000, 0⟩)
  | .score .third => (⟨0, 18326731420631831108⟩, ⟨0, 18326722744129323044⟩)
  | .residual .third => (⟨18326722744129323044, 0⟩, ⟨18326731420631831108, 0⟩)
  | .score .fourth => (⟨4348429913616159360, 0⟩, ⟨4348431972312827520, 0⟩)
  | .residual .fourth => (⟨36847048444943840640, 0⟩, ⟨36847065889607172480, 0⟩)
  | .score .fifth => (⟨19881057322728295824, 0⟩, ⟨19881066735106391568, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0313_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0313 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0313_first hr
  · exact w150D6Samples0313_second hr
  · exact w150D6Samples0313_third hr
  · exact w150D6Samples0313_fourth hr
  · exact w150D6Samples0313_fifth hr

theorem w150D6Charge0313_checked :
    blockCheck w150D6Packet0313 w150D6Samples0313 MeshSide.shared 20000000 w150D6Charge0313 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0313_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0313 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0313 b :=
  blockPrices_sound w150D6Charge0313_checked w150D6Charge0313_columns hb

theorem w150D6Charge0313_peak :
    packetPeaks w150D6Packet0313 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0313_checked w150D6Charge0313_columns (by decide)

def w150D6Charge0314 : Component → Lanes × Lanes
  | .rough => (⟨8817811224220000000, 0⟩, ⟨8817811273780000000, 0⟩)
  | .score .first => (⟨0, 86143271400987285678⟩, ⟨0, 86143270916823994122⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 105813735285360000000⟩, ⟨0, 105813734690640000000⟩)
  | .residual .second => (⟨105813734690640000000, 0⟩, ⟨105813735285360000000, 0⟩)
  | .score .third => (⟨0, 47073588324834603614⟩, ⟨0, 47073588060260213786⟩)
  | .residual .third => (⟨47073588060260213786, 0⟩, ⟨47073588324834603614, 0⟩)
  | .score .fourth => (⟨11169274579005195840, 0⟩, ⟨11169274641781460160, 0⟩)
  | .residual .fourth => (⟨94644460111634804160, 0⟩, ⟨94644460643578539840, 0⟩)
  | .score .fifth => (⟨51066015221533466856, 0⟩, ⟨51066015508547063544, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0314_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0314 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0314_first hr
  · exact w150D6Samples0314_second hr
  · exact w150D6Samples0314_third hr
  · exact w150D6Samples0314_fourth hr
  · exact w150D6Samples0314_fifth hr

theorem w150D6Charge0314_checked :
    blockCheck w150D6Packet0314 w150D6Samples0314 MeshSide.shared 20000000 w150D6Charge0314 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0314_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0314 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0314 b :=
  blockPrices_sound w150D6Charge0314_checked w150D6Charge0314_columns hb

theorem w150D6Charge0314_peak :
    packetPeaks w150D6Packet0314 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0314_checked w150D6Charge0314_columns (by decide)

def w150D6Charge0315 : Component → Lanes × Lanes
  | .rough => (⟨387039925020000000, 0⟩, ⟨387040322420000000, 0⟩)
  | .score .first => (⟨0, 3781087902900780942⟩, ⟨0, 3781084020606752202⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4644483869040000000⟩, ⟨0, 4644479100240000000⟩)
  | .residual .second => (⟨4644479100240000000, 0⟩, ⟨4644483869040000000, 0⟩)
  | .score .third => (⟨0, 2066201717980304446⟩, ⟨0, 2066199596473796826⟩)
  | .residual .third => (⟨2066199596473796826, 0⟩, ⟨2066201717980304446, 0⟩)
  | .score .fourth => (⟨490252635904933440, 0⟩, ⟨490253139280386240, 0⟩)
  | .residual .fourth => (⟨4154226464335066560, 0⟩, ⟨4154230729759613760, 0⟩)
  | .score .fifth => (⟨2241439082765214696, 0⟩, ⟨2241441384201924216, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0315_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0315 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0315_first hr
  · exact w150D6Samples0315_second hr
  · exact w150D6Samples0315_third hr
  · exact w150D6Samples0315_fourth hr
  · exact w150D6Samples0315_fifth hr

theorem w150D6Charge0315_checked :
    blockCheck w150D6Packet0315 w150D6Samples0315 MeshSide.shared 20000000 w150D6Charge0315 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0315_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0315 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0315 b :=
  blockPrices_sound w150D6Charge0315_checked w150D6Charge0315_columns hb

theorem w150D6Charge0315_peak :
    packetPeaks w150D6Packet0315 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0315_checked w150D6Charge0315_columns (by decide)

def w150D6Charge0316 : Component → Lanes × Lanes
  | .rough => (⟨2097425039607940000000, 0⟩, ⟨2097425201277400000000, 0⟩)
  | .score .first => (⟨0, 17247298789743004563580⟩, ⟨0, 17247297460321826588698⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 25169102415328800000000⟩, ⟨0, 25169100475295280000000⟩)
  | .residual .second => (⟨25169100475295280000000, 0⟩, ⟨25169102415328800000000, 0⟩)
  | .score .third => (⟨0, 9164144228530821172220⟩, ⟨0, 9164143522158909608282⟩)
  | .residual .third => (⟨9164143522158909608282, 0⟩, ⟨9164144228530821172220, 0⟩)
  | .score .fourth => (⟨12864219843716442915630, 0⟩, ⟨12864220835290127877300, 0⟩)
  | .residual .fourth => (⟨12304880631578837084370, 0⟩, ⟨12304881580038672122700, 0⟩)
  | .score .fifth => (⟨9843593247387191849200, 0⟩, ⟨9843594006131068132000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0316_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0316 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0316_first hr
  · exact w150D6Samples0316_second hr
  · exact w150D6Samples0316_third hr
  · exact w150D6Samples0316_fourth hr
  · exact w150D6Samples0316_fifth hr

theorem w150D6Charge0316_checked :
    blockCheck w150D6Packet0316 w150D6Samples0316 MeshSide.shared 20000000 w150D6Charge0316 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0316_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0316 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0316 b :=
  blockPrices_sound w150D6Charge0316_checked w150D6Charge0316_columns hb

theorem w150D6Charge0316_peak :
    packetPeaks w150D6Packet0316 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0316_checked w150D6Charge0316_columns (by decide)

def w150D6Charge0317 : Component → Lanes × Lanes
  | .rough => (⟨22493915150324780000000, 0⟩, ⟨22493916735721060000000, 0⟩)
  | .score .first => (⟨0, 184450222954321349888982⟩, ⟨0, 184450209954064402526466⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 269927000828652720000000⟩, ⟨0, 269926981803897360000000⟩)
  | .residual .second => (⟨269926981803897360000000, 0⟩, ⟨269927000828652720000000, 0⟩)
  | .score .third => (⟨0, 86861226713406509195580⟩, ⟨0, 86861220591330601935540⟩)
  | .residual .third => (⟨86861220591330601935540, 0⟩, ⟨86861226713406509195580, 0⟩)
  | .score .fourth => (⟨124466469210940543002810, 0⟩, ⟨124466477983476402279870, 0⟩)
  | .residual .fourth => (⟨145460512592956816997190, 0⟩, ⟨145460522845176317720130, 0⟩)
  | .score .fifth => (⟨93853854507498735579624, 0⟩, ⟨93853861122423296531448, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0317_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0317 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0317_first hr
  · exact w150D6Samples0317_second hr
  · exact w150D6Samples0317_third hr
  · exact w150D6Samples0317_fourth hr
  · exact w150D6Samples0317_fifth hr

theorem w150D6Charge0317_checked :
    blockCheck w150D6Packet0317 w150D6Samples0317 MeshSide.shared 20000000 w150D6Charge0317 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0317_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0317 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0317 b :=
  blockPrices_sound w150D6Charge0317_checked w150D6Charge0317_columns hb

theorem w150D6Charge0317_peak :
    packetPeaks w150D6Packet0317 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0317_checked w150D6Charge0317_columns (by decide)

def w150D6Charge0318 : Component → Lanes × Lanes
  | .rough => (⟨50617313310194160000000, 0⟩, ⟨50617341487578500000000, 0⟩)
  | .score .first => (⟨0, 430637009383581290472350⟩, ⟨0, 430636769658930255468936⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 607408097850942000000000⟩, ⟨0, 607407759722329920000000⟩)
  | .residual .second => (⟨607407759722329920000000, 0⟩, ⟨607408097850942000000000, 0⟩)
  | .score .third => (⟨0, 255617802290308119103250⟩, ⟨0, 255617659994390403873720⟩)
  | .residual .third => (⟨255617659994390403873720, 0⟩, ⟨255617802290308119103250, 0⟩)
  | .score .fourth => (⟨314952484410388111866144, 0⟩, ⟨314952659736509189929400, 0⟩)
  | .residual .fourth => (⟨292455275311941808133856, 0⟩, ⟨292455438114432810070600, 0⟩)
  | .score .fifth => (⟨277318876408914587304096, 0⟩, ⟨277319030785353285744600, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0318_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0318 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0318_first hr
  · exact w150D6Samples0318_second hr
  · exact w150D6Samples0318_third hr
  · exact w150D6Samples0318_fourth hr
  · exact w150D6Samples0318_fifth hr

theorem w150D6Charge0318_checked :
    blockCheck w150D6Packet0318 w150D6Samples0318 MeshSide.shared 20000000 w150D6Charge0318 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0318_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0318 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0318 b :=
  blockPrices_sound w150D6Charge0318_checked w150D6Charge0318_columns hb

theorem w150D6Charge0318_peak :
    packetPeaks w150D6Packet0318 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0318_checked w150D6Charge0318_columns (by decide)

def w150D6Charge0319 : Component → Lanes × Lanes
  | .rough => (⟨89483679101416900000000, 0⟩, ⟨89483717142992600000000, 0⟩)
  | .score .first => (⟨0, 759235345094149588111260⟩, ⟨0, 759235022325831768219690⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1073804605715911200000000⟩, ⟨0, 1073804149217002800000000⟩)
  | .residual .second => (⟨1073804149217002800000000, 0⟩, ⟨1073804605715911200000000, 0⟩)
  | .score .third => (⟨0, 406462980079964431489720⟩, ⟨0, 406462807283251022156180⟩)
  | .residual .third => (⟨406462807283251022156180, 0⟩, ⟨406462980079964431489720, 0⟩)
  | .score .fourth => (⟨503097681980472575419960, 0⟩, ⟨503097895858899856709840, 0⟩)
  | .residual .fourth => (⟨570706467236530224580040, 0⟩, ⟨570706709857011343290160, 0⟩)
  | .score .fifth => (⟨443657074333207182592160, 0⟩, ⟨443657262942061306248640, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0319_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0319 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0319_first hr
  · exact w150D6Samples0319_second hr
  · exact w150D6Samples0319_third hr
  · exact w150D6Samples0319_fourth hr
  · exact w150D6Samples0319_fifth hr

theorem w150D6Charge0319_checked :
    blockCheck w150D6Packet0319 w150D6Samples0319 MeshSide.shared 20000000 w150D6Charge0319 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0319_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0319 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0319 b :=
  blockPrices_sound w150D6Charge0319_checked w150D6Charge0319_columns hb

theorem w150D6Charge0319_peak :
    packetPeaks w150D6Packet0319 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0319_checked w150D6Charge0319_columns (by decide)

def w150D6Charge0320 : Component → Lanes × Lanes
  | .rough => (⟨4200612726988720000000, 0⟩, ⟨4200613541390280000000, 0⟩)
  | .score .first => (⟨0, 35640610085612151632628⟩, ⟨0, 35640603175724306185272⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 50407362496683360000000⟩, ⟨0, 50407352723864640000000⟩)
  | .residual .second => (⟨50407352723864640000000, 0⟩, ⟨50407362496683360000000, 0⟩)
  | .score .third => (⟨0, 18902779839017196256260⟩, ⟨0, 18902776174206511449240⟩)
  | .residual .third => (⟨18902776174206511449240, 0⟩, ⟨18902779839017196256260, 0⟩)
  | .score .fourth => (⟨22263273496839123330064, 0⟩, ⟨22263277813172440619736, 0⟩)
  | .residual .fourth => (⟨28144079227025516669936, 0⟩, ⟨28144084683510919380264, 0⟩)
  | .score .fifth => (⟨20344413440209586488208, 0⟩, ⟨20344417384520362042392, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0320_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0320 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0320_first hr
  · exact w150D6Samples0320_second hr
  · exact w150D6Samples0320_third hr
  · exact w150D6Samples0320_fourth hr
  · exact w150D6Samples0320_fifth hr

theorem w150D6Charge0320_checked :
    blockCheck w150D6Packet0320 w150D6Samples0320 MeshSide.shared 20000000 w150D6Charge0320 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0320_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0320 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0320 b :=
  blockPrices_sound w150D6Charge0320_checked w150D6Charge0320_columns hb

theorem w150D6Charge0320_peak :
    packetPeaks w150D6Packet0320 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0320_checked w150D6Charge0320_columns (by decide)

def w150D6ChargePage020 : Component → Lanes × Lanes
  | .rough => (⟨179799638712446460000000, 0⟩, ⟨179799714388129800000000, 0⟩)
  | .score .first => (⟨0, 1528366705047486489468220⟩, ⟨0, 1528366057310234742069570⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2157596572657557600000000⟩, ⟨0, 2157595664549357520000000⟩)
  | .residual .second => (⟨2157595664549357520000000, 0⟩, ⟨2157596572657557600000000, 0⟩)
  | .score .third => (⟨0, 829840084583408633351202⟩, ⟨0, 829839725544087236251022⟩)
  | .residual .third => (⟨829839725544087236251022, 0⟩, ⟨829840084583408633351202, 0⟩)
  | .score .fourth => (⟨1016207806914881844075728, 0⟩, ⟨1016208234335050356989266, 0⟩)
  | .residual .fourth => (⟨1141387857634475675924272, 0⟩, ⟨1141388338322507243010734, 0⟩)
  | .score .fifth => (⟨903469304080141892702584, 0⟩, ⟨903469695383317699863864, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage020_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page020.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage020 b := by
  have h1 := w150D6Charge0305_price hb
  have h2 := w150D6Charge0306_price hb
  have h3 := w150D6Charge0307_price hb
  have h4 := w150D6Charge0308_price hb
  have h5 := w150D6Charge0309_price hb
  have h6 := w150D6Charge0310_price hb
  have h7 := w150D6Charge0311_price hb
  have h8 := w150D6Charge0312_price hb
  have h9 := w150D6Charge0313_price hb
  have h10 := w150D6Charge0314_price hb
  have h11 := w150D6Charge0315_price hb
  have h12 := w150D6Charge0316_price hb
  have h13 := w150D6Charge0317_price hb
  have h14 := w150D6Charge0318_price hb
  have h15 := w150D6Charge0319_price hb
  have h16 := w150D6Charge0320_price hb
  simp only [w150D6Page020, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage020_peak :
    packetPeaks (w150D6Page020.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page020, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0305_peak, w150D6Charge0306_peak, w150D6Charge0307_peak, w150D6Charge0308_peak, w150D6Charge0309_peak, w150D6Charge0310_peak, w150D6Charge0311_peak, w150D6Charge0312_peak, w150D6Charge0313_peak, w150D6Charge0314_peak, w150D6Charge0315_peak, w150D6Charge0316_peak, w150D6Charge0317_peak, w150D6Charge0318_peak, w150D6Charge0319_peak, w150D6Charge0320_peak]


end Goldbach.DS7.Finite
