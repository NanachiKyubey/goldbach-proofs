import Goldbach.DoubleSieve7Data150DegreeD6Page010
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0030
import Goldbach.DoubleSieve7Data150SamplesD6Part0031
import Goldbach.DoubleSieve7Data150SamplesD6Part0032
import Goldbach.DoubleSieve7Data150SamplesD6Part0033

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0145 : Component → Lanes × Lanes
  | .rough => (⟨31568318282801720000000, 0⟩, ⟨31568352113455480000000, 0⟩)
  | .score .first => (⟨0, 271973655644237573800556⟩, ⟨0, 271973364179971625630284⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 378820225361465760000000⟩, ⟨0, 378819819393620640000000⟩)
  | .residual .second => (⟨378819819393620640000000, 0⟩, ⟨378820225361465760000000, 0⟩)
  | .score .third => (⟨0, 139964437866908977838624⟩, ⟨0, 139964288206315513638156⟩)
  | .residual .third => (⟨139964288206315513638156, 0⟩, ⟨139964437866908977838624, 0⟩)
  | .score .fourth => (⟨127144265363274943806790, 0⟩, ⟨127144401800326507404340, 0⟩)
  | .residual .fourth => (⟨251675554030345696193210, 0⟩, ⟨251675823561139252595660, 0⟩)
  | .score .fifth => (⟨154158137407014300390100, 0⟩, ⟨154158302169808442824020, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0145_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0145 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0145_first hr
  · exact w150D6Samples0145_second hr
  · exact w150D6Samples0145_third hr
  · exact w150D6Samples0145_fourth hr
  · exact w150D6Samples0145_fifth hr

theorem w150D6Charge0145_checked :
    blockCheck w150D6Packet0145 w150D6Samples0145 MeshSide.shared 20000000 w150D6Charge0145 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0145_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0145 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0145 b :=
  blockPrices_sound w150D6Charge0145_checked w150D6Charge0145_columns hb

theorem w150D6Charge0145_peak :
    packetPeaks w150D6Packet0145 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0145_checked w150D6Charge0145_columns (by decide)

def w150D6Charge0146 : Component → Lanes × Lanes
  | .rough => (⟨131942253109018940000000, 0⟩, ⟨131942303009155920000000, 0⟩)
  | .score .first => (⟨0, 1136734358339360918862024⟩, ⟨0, 1136733928430234752780918⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1583307636109871040000000⟩, ⟨0, 1583307037308227280000000⟩)
  | .residual .second => (⟨1583307037308227280000000, 0⟩, ⟨1583307636109871040000000, 0⟩)
  | .score .third => (⟨0, 551113526211888220444944⟩, ⟨0, 551113317782598884820108⟩)
  | .residual .third => (⟨551113317782598884820108, 0⟩, ⟨551113526211888220444944, 0⟩)
  | .score .fourth => (⟨549760170811614030179044, 0⟩, ⟨549760378729147520991792, 0⟩)
  | .residual .fourth => (⟨1033546866496613249820956, 0⟩, ⟨1033547257380723519008208, 0⟩)
  | .score .fifth => (⟨599403615068811448078666, 0⟩, ⟨599403841761336347794488, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0146_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0146 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0146_first hr
  · exact w150D6Samples0146_second hr
  · exact w150D6Samples0146_third hr
  · exact w150D6Samples0146_fourth hr
  · exact w150D6Samples0146_fifth hr

theorem w150D6Charge0146_checked :
    blockCheck w150D6Packet0146 w150D6Samples0146 MeshSide.shared 20000000 w150D6Charge0146 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0146_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0146 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0146 b :=
  blockPrices_sound w150D6Charge0146_checked w150D6Charge0146_columns hb

theorem w150D6Charge0146_peak :
    packetPeaks w150D6Packet0146 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0146_checked w150D6Charge0146_columns (by decide)

def w150D6Charge0147 : Component → Lanes × Lanes
  | .rough => (⟨159888274622943500000000, 0⟩, ⟨159888421717177220000000, 0⟩)
  | .score .first => (⟨0, 1377501061611424934262634⟩, ⟨0, 1377499794337278813581950⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1918661060606126640000000⟩, ⟨0, 1918659295475322000000000⟩)
  | .residual .second => (⟨1918659295475322000000000, 0⟩, ⟨1918661060606126640000000, 0⟩)
  | .score .third => (⟨0, 628485314942284256639168⟩, ⟨0, 628484736748035962446400⟩)
  | .residual .third => (⟨628484736748035962446400, 0⟩, ⟨628485314942284256639168, 0⟩)
  | .score .fourth => (⟨687520524219477325366650, 0⟩, ⟨687521156725550177345598, 0⟩)
  | .residual .fourth => (⟨1231138771255844674633350, 0⟩, ⟨1231139903880576462654402, 0⟩)
  | .score .fifth => (⟨674184754875656401450850, 0⟩, ⟨674185375113069920392502, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0147_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0147 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0147_first hr
  · exact w150D6Samples0147_second hr
  · exact w150D6Samples0147_third hr
  · exact w150D6Samples0147_fourth hr
  · exact w150D6Samples0147_fifth hr

theorem w150D6Charge0147_checked :
    blockCheck w150D6Packet0147 w150D6Samples0147 MeshSide.shared 20000000 w150D6Charge0147 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0147_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0147 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0147 b :=
  blockPrices_sound w150D6Charge0147_checked w150D6Charge0147_columns hb

theorem w150D6Charge0147_peak :
    packetPeaks w150D6Packet0147 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0147_checked w150D6Charge0147_columns (by decide)

def w150D6Charge0148 : Component → Lanes × Lanes
  | .rough => (⟨137545184896520000000, 0⟩, ⟨137545214314300000000, 0⟩)
  | .score .first => (⟨0, 1181831491776981681610⟩, ⟨0, 1181831239010216981804⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1650542571771600000000⟩, ⟨0, 1650542218758240000000⟩)
  | .residual .second => (⟨1650542218758240000000, 0⟩, ⟨1650542571771600000000, 0⟩)
  | .score .third => (⟨0, 504685838235223443370⟩, ⟨0, 504685730294448969068⟩)
  | .residual .third => (⟨504685730294448969068, 0⟩, ⟨504685838235223443370, 0⟩)
  | .score .fourth => (⟨453899921675106889468, 0⟩, ⟨453900018753954454370, 0⟩)
  | .residual .fourth => (⟨1196642297083133110532, 0⟩, ⟨1196642553017645545630, 0⟩)
  | .score .fifth => (⟨559355828689787263120, 0⟩, ⟨559355948323249695800, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0148_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0148 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0148_first hr
  · exact w150D6Samples0148_second hr
  · exact w150D6Samples0148_third hr
  · exact w150D6Samples0148_fourth hr
  · exact w150D6Samples0148_fifth hr

theorem w150D6Charge0148_checked :
    blockCheck w150D6Packet0148 w150D6Samples0148 MeshSide.shared 20000000 w150D6Charge0148 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0148_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0148 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0148 b :=
  blockPrices_sound w150D6Charge0148_checked w150D6Charge0148_columns hb

theorem w150D6Charge0148_peak :
    packetPeaks w150D6Packet0148 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0148_checked w150D6Charge0148_columns (by decide)

def w150D6Charge0149 : Component → Lanes × Lanes
  | .rough => (⟨49463993714838520000000, 0⟩, ⟨49464025701958620000000, 0⟩)
  | .score .first => (⟨0, 425010376232065465500474⟩, ⟨0, 425010101388727193845204⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 593568308423503440000000⟩, ⟨0, 593567924578062240000000⟩)
  | .residual .second => (⟨593567924578062240000000, 0⟩, ⟨593568308423503440000000, 0⟩)
  | .score .third => (⟨0, 169319420974314487062702⟩, ⟨0, 169319311479776242202492⟩)
  | .residual .third => (⟨169319311479776242202492, 0⟩, ⟨169319420974314487062702, 0⟩)
  | .score .fourth => (⟨169826668609708712385984, 0⟩, ⟨169826778432342046823904, 0⟩)
  | .residual .fourth => (⟨423741255968353527614016, 0⟩, ⟨423741529991161393176096, 0⟩)
  | .score .fifth => (⟨185014192167900161243824, 0⟩, ⟨185014311811922825425944, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0149_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0149 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0149_first hr
  · exact w150D6Samples0149_second hr
  · exact w150D6Samples0149_third hr
  · exact w150D6Samples0149_fourth hr
  · exact w150D6Samples0149_fifth hr

theorem w150D6Charge0149_checked :
    blockCheck w150D6Packet0149 w150D6Samples0149 MeshSide.shared 20000000 w150D6Charge0149 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0149_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0149 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0149 b :=
  blockPrices_sound w150D6Charge0149_checked w150D6Charge0149_columns hb

theorem w150D6Charge0149_peak :
    packetPeaks w150D6Packet0149 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0149_checked w150D6Charge0149_columns (by decide)

def w150D6Charge0150 : Component → Lanes × Lanes
  | .rough => (⟨503725409597760000000, 0⟩, ⟨503725979962940000000, 0⟩)
  | .score .first => (⟨0, 4591639365353760582194⟩, ⟨0, 4591634184066572068536⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6044711759555280000000⟩, ⟨0, 6044704915173120000000⟩)
  | .residual .second => (⟨6044704915173120000000, 0⟩, ⟨6044711759555280000000, 0⟩)
  | .score .third => (⟨0, 1956767377017580422802⟩, ⟨0, 1956765177083179920588⟩)
  | .residual .third => (⟨1956765177083179920588, 0⟩, ⟨1956767377017580422802, 0⟩)
  | .score .fourth => (⟨1259350672178020467126, 0⟩, ⟨1259352129879418784154, 0⟩)
  | .residual .fourth => (⟨4785354242995099532874, 0⟩, ⟨4785359629675861215846, 0⟩)
  | .score .fifth => (⟨2045563774446735054276, 0⟩, ⟨2045566079724083921204, 0⟩)
  | .residual .fifth => (⟨203778994149110, 0⟩, ⟨203779004461990, 0⟩)

private theorem w150D6Charge0150_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0150 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0150_first hr
  · exact w150D6Samples0150_second hr
  · exact w150D6Samples0150_third hr
  · exact w150D6Samples0150_fourth hr
  · exact w150D6Samples0150_fifth hr

theorem w150D6Charge0150_checked :
    blockCheck w150D6Packet0150 w150D6Samples0150 MeshSide.shared 20000000 w150D6Charge0150 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0150_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0150 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0150 b :=
  blockPrices_sound w150D6Charge0150_checked w150D6Charge0150_columns hb

theorem w150D6Charge0150_peak :
    packetPeaks w150D6Packet0150 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0150_checked w150D6Charge0150_columns (by decide)

def w150D6Charge0151 : Component → Lanes × Lanes
  | .rough => (⟨91739582419544640000000, 0⟩, ⟨91739624491743420000000, 0⟩)
  | .score .first => (⟨0, 372725261258872665348408⟩, ⟨0, 372725095816798871000840⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 880700395120736832000000⟩, ⟨0, 880699991227628544000000⟩)
  | .residual .second => (⟨880699991227628544000000, 0⟩, ⟨880700395120736832000000, 0⟩)
  | .score .third => (⟨38956185574925946536036, 0⟩, ⟨38956214728264579092300, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨746987296831455745060144, 0⟩, ⟨746987642487967464676686, 0⟩)
  | .residual .fourth => (⟨133712694396172798939856, 0⟩, ⟨133712752632769367323314, 0⟩)
  | .score .fifth => (⟨242546529794536736475660, 0⟩, ⟨242546631554012690192430, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0151_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0151 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0151_first hr
  · exact w150D6Samples0151_second hr
  · exact w150D6Samples0151_third hr
  · exact w150D6Samples0151_fourth hr
  · exact w150D6Samples0151_fifth hr

theorem w150D6Charge0151_checked :
    blockCheck w150D6Packet0151 w150D6Samples0151 MeshSide.shared 20000000 w150D6Charge0151 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0151_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0151 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0151 b :=
  blockPrices_sound w150D6Charge0151_checked w150D6Charge0151_columns hb

theorem w150D6Charge0151_peak :
    packetPeaks w150D6Packet0151 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0151_checked w150D6Charge0151_columns (by decide)

def w150D6Charge0152 : Component → Lanes × Lanes
  | .rough => (⟨9158820443728680000000, 0⟩, ⟨9158825333777420000000, 0⟩)
  | .score .first => (⟨0, 37692132695079056227348⟩, ⟨0, 37692112570624306147992⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 87924723204263232000000⟩, ⟨0, 87924676259795328000000⟩)
  | .residual .second => (⟨87924676259795328000000, 0⟩, ⟨87924723204263232000000, 0⟩)
  | .score .third => (⟨7115655209146931726844, 0⟩, ⟨7115659008315285724786, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨69912377623583260971048, 0⟩, ⟨69912414950981063894412, 0⟩)
  | .residual .fourth => (⟨18012298636212067028952, 0⟩, ⟨18012308253282168105588, 0⟩)
  | .score .fifth => (⟨21047643468873165070848, 0⟩, ⟨21047654706565077178112, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0152_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0152 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0152_first hr
  · exact w150D6Samples0152_second hr
  · exact w150D6Samples0152_third hr
  · exact w150D6Samples0152_fourth hr
  · exact w150D6Samples0152_fifth hr

theorem w150D6Charge0152_checked :
    blockCheck w150D6Packet0152 w150D6Samples0152 MeshSide.shared 20000000 w150D6Charge0152 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0152_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0152 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0152 b :=
  blockPrices_sound w150D6Charge0152_checked w150D6Charge0152_columns hb

theorem w150D6Charge0152_peak :
    packetPeaks w150D6Packet0152 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0152_checked w150D6Charge0152_columns (by decide)

def w150D6Charge0153 : Component → Lanes × Lanes
  | .rough => (⟨202216449396877920000000, 0⟩, ⟨202216523776509200000000, 0⟩)
  | .score .first => (⟨0, 920863919016180196929200⟩, ⟨0, 920863580302421912869920⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1941278628254488320000000⟩, ⟨0, 1941277914210028032000000⟩)
  | .residual .second => (⟨1941277914210028032000000, 0⟩, ⟨1941278628254488320000000, 0⟩)
  | .score .third => (⟨0, 118219844351875186154920⟩, ⟨0, 118219800868047709278192⟩)
  | .residual .third => (⟨118219800868047709278192, 0⟩, ⟨118219844351875186154920, 0⟩)
  | .score .fourth => (⟨1590770500631481360370032, 0⟩, ⟨1590771085751651559033320, 0⟩)
  | .residual .fourth => (⟨350507413578546671629968, 0⟩, ⟨350507542502836760966680, 0⟩)
  | .score .fifth => (⟨705916189900864749660480, 0⟩, ⟨705916449552273307224800, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0153_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0153 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0153_first hr
  · exact w150D6Samples0153_second hr
  · exact w150D6Samples0153_third hr
  · exact w150D6Samples0153_fourth hr
  · exact w150D6Samples0153_fifth hr

theorem w150D6Charge0153_checked :
    blockCheck w150D6Packet0153 w150D6Samples0153 MeshSide.shared 20000000 w150D6Charge0153 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0153_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0153 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0153 b :=
  blockPrices_sound w150D6Charge0153_checked w150D6Charge0153_columns hb

theorem w150D6Charge0153_peak :
    packetPeaks w150D6Packet0153 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0153_checked w150D6Charge0153_columns (by decide)

def w150D6Charge0154 : Component → Lanes × Lanes
  | .rough => (⟨48871676111953060000000, 0⟩, ⟨48871694702642320000000, 0⟩)
  | .score .first => (⟨0, 221426603694669554755680⟩, ⟨0, 221426519464458013468440⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 469168269145366272000000⟩, ⟨0, 469168090674749376000000⟩)
  | .residual .second => (⟨469168090674749376000000, 0⟩, ⟨469168269145366272000000, 0⟩)
  | .score .third => (⟨0, 3759591955745927864496⟩, ⟨0, 3759590525605102609068⟩)
  | .residual .third => (⟨3759590525605102609068, 0⟩, ⟨3759591955745927864496, 0⟩)
  | .score .fourth => (⟨361650667135503648546524, 0⟩, ⟨361650804706704562268528, 0⟩)
  | .residual .fourth => (⟨107517423539245727453476, 0⟩, ⟨107517464438661709731472, 0⟩)
  | .score .fifth => (⟨147332273941645814303866, 0⟩, ⟨147332329986552408952552, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0154_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0154 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0154_first hr
  · exact w150D6Samples0154_second hr
  · exact w150D6Samples0154_third hr
  · exact w150D6Samples0154_fourth hr
  · exact w150D6Samples0154_fifth hr

theorem w150D6Charge0154_checked :
    blockCheck w150D6Packet0154 w150D6Samples0154 MeshSide.shared 20000000 w150D6Charge0154 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0154_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0154 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0154 b :=
  blockPrices_sound w150D6Charge0154_checked w150D6Charge0154_columns hb

theorem w150D6Charge0154_peak :
    packetPeaks w150D6Packet0154 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0154_checked w150D6Charge0154_columns (by decide)

def w150D6Charge0155 : Component → Lanes × Lanes
  | .rough => (⟨3308772508174000000000, 0⟩, ⟨3308774205871620000000, 0⟩)
  | .score .first => (⟨0, 14914951561484883859140⟩, ⟨0, 14914943908778415278000⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 31764232376367552000000⟩, ⟨0, 31764216078470400000000⟩)
  | .residual .second => (⟨31764216078470400000000, 0⟩, ⟨31764232376367552000000, 0⟩)
  | .score .third => (⟨1425301735097319023000, 0⟩, ⟨1425302466405185453490, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨22940840480418860533800, 0⟩, ⟨22940852251131470177694, 0⟩)
  | .residual .fourth => (⟨8823375598051539466200, 0⟩, ⟨8823380125236081822306, 0⟩)
  | .score .fifth => (⟨8399180705308857326800, 0⟩, ⟨8399185014843301936284, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0155_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0155 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0155_first hr
  · exact w150D6Samples0155_second hr
  · exact w150D6Samples0155_third hr
  · exact w150D6Samples0155_fourth hr
  · exact w150D6Samples0155_fifth hr

theorem w150D6Charge0155_checked :
    blockCheck w150D6Packet0155 w150D6Samples0155 MeshSide.shared 20000000 w150D6Charge0155 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0155_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0155 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0155 b :=
  blockPrices_sound w150D6Charge0155_checked w150D6Charge0155_columns hb

theorem w150D6Charge0155_peak :
    packetPeaks w150D6Packet0155 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0155_checked w150D6Charge0155_columns (by decide)

def w150D6Charge0156 : Component → Lanes × Lanes
  | .rough => (⟨288957449567359720000000, 0⟩, ⟨288957536341873960000000, 0⟩)
  | .score .first => (⟨0, 1435898076478333852744976⟩, ⟨0, 1435897645275328518630032⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2773992348881990016000000⟩, ⟨0, 2773991515846653312000000⟩)
  | .residual .second => (⟨2773991515846653312000000, 0⟩, ⟨2773992348881990016000000, 0⟩)
  | .score .third => (⟨0, 415655649263057336120152⟩, ⟨0, 415655524440851580461464⟩)
  | .residual .third => (⟨415655524440851580461464, 0⟩, ⟨415655649263057336120152, 0⟩)
  | .score .fourth => (⟨2205710140227315120969108, 0⟩, ⟨2205710802606590197765044, 0⟩)
  | .residual .fourth => (⟨568281375619338191030892, 0⟩, ⟨568281546275399818234956, 0⟩)
  | .score .fifth => (⟨1215787457703592536140980, 0⟩, ⟨1215787822807057490141140, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0156_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0156 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0156_first hr
  · exact w150D6Samples0156_second hr
  · exact w150D6Samples0156_third hr
  · exact w150D6Samples0156_fourth hr
  · exact w150D6Samples0156_fifth hr

theorem w150D6Charge0156_checked :
    blockCheck w150D6Packet0156 w150D6Samples0156 MeshSide.shared 20000000 w150D6Charge0156 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0156_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0156 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0156 b :=
  blockPrices_sound w150D6Charge0156_checked w150D6Charge0156_columns hb

theorem w150D6Charge0156_peak :
    packetPeaks w150D6Packet0156 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0156_checked w150D6Charge0156_columns (by decide)

def w150D6Charge0157 : Component → Lanes × Lanes
  | .rough => (⟨84580623369365100000000, 0⟩, ⟨84580649115317300000000, 0⟩)
  | .score .first => (⟨0, 418349305015309055123780⟩, ⟨0, 418349177671746165904860⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 811974231507046080000000⟩, ⟨0, 811973984345904960000000⟩)
  | .residual .second => (⟨811973984345904960000000, 0⟩, ⟨811974231507046080000000, 0⟩)
  | .score .third => (⟨0, 78725460641595433058470⟩, ⟨0, 78725436677935094650890⟩)
  | .residual .third => (⟨78725436677935094650890, 0⟩, ⟨78725460641595433058470, 0⟩)
  | .score .fourth => (⟨606161602159899193820220, 0⟩, ⟨606161786672699088089060, 0⟩)
  | .residual .fourth => (⟨205812382186005766179780, 0⟩, ⟨205812444834346991910940, 0⟩)
  | .score .fifth => (⟨315593869952771893216860, 0⟩, ⟨315593966018092373699780, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0157_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0157 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0157_first hr
  · exact w150D6Samples0157_second hr
  · exact w150D6Samples0157_third hr
  · exact w150D6Samples0157_fourth hr
  · exact w150D6Samples0157_fifth hr

theorem w150D6Charge0157_checked :
    blockCheck w150D6Packet0157 w150D6Samples0157 MeshSide.shared 20000000 w150D6Charge0157 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0157_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0157 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0157 b :=
  blockPrices_sound w150D6Charge0157_checked w150D6Charge0157_columns hb

theorem w150D6Charge0157_peak :
    packetPeaks w150D6Packet0157 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0157_checked w150D6Charge0157_columns (by decide)

def w150D6Charge0158 : Component → Lanes × Lanes
  | .rough => (⟨10431218453106880000000, 0⟩, ⟨10431224032630300000000, 0⟩)
  | .score .first => (⟨0, 51353767100520029532480⟩, ⟨0, 51353739632070943761408⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 100139750713250880000000⟩, ⟨0, 100139697149826048000000⟩)
  | .residual .second => (⟨100139697149826048000000, 0⟩, ⟨100139750713250880000000, 0⟩)
  | .score .third => (⟨0, 4413258953683679532480⟩, ⟨0, 4413256593089983761408⟩)
  | .residual .third => (⟨4413256593089983761408, 0⟩, ⟨4413258953683679532480, 0⟩)
  | .score .fourth => (⟨69889221007517588087840, 0⟩, ⟨69889258390355189466650, 0⟩)
  | .residual .fourth => (⟨30250476142308459912160, 0⟩, ⟨30250492322895690533350, 0⟩)
  | .score .fifth => (⟨33954249239822997987616, 0⟩, ⟨33954267401510407159210, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0158_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0158 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0158_first hr
  · exact w150D6Samples0158_second hr
  · exact w150D6Samples0158_third hr
  · exact w150D6Samples0158_fourth hr
  · exact w150D6Samples0158_fifth hr

theorem w150D6Charge0158_checked :
    blockCheck w150D6Packet0158 w150D6Samples0158 MeshSide.shared 20000000 w150D6Charge0158 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0158_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0158 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0158 b :=
  blockPrices_sound w150D6Charge0158_checked w150D6Charge0158_columns hb

theorem w150D6Charge0158_peak :
    packetPeaks w150D6Packet0158 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0158_checked w150D6Charge0158_columns (by decide)

def w150D6Charge0159 : Component → Lanes × Lanes
  | .rough => (⟨342455517487213520000000, 0⟩, ⟨342455593248910440000000, 0⟩)
  | .score .first => (⟨0, 1701718836455906847412404⟩, ⟨0, 1701718459979304952792972⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3287573695189540224000000⟩, ⟨0, 3287572967877249792000000⟩)
  | .residual .second => (⟨3287572967877249792000000, 0⟩, ⟨3287573695189540224000000, 0⟩)
  | .score .third => (⟨28951442807192075498, 492118592493391836972476⟩, ⟨28951444175458780622, 492118483536013460137756⟩)
  | .residual .third => (⟨492118483536013460137756, 0⟩, ⟨492118592493391836972476, 0⟩)
  | .score .fourth => (⟨2613599981818099782931914, 0⟩, ⟨2613600560110168162760970, 0⟩)
  | .residual .fourth => (⟨673972986059150009068086, 0⟩, ⟨673973135079372061239030, 0⟩)
  | .score .fifth => (⟨1440391545426559267211162, 0⟩, ⟨1440391864170530676020058, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0159_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0159 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0159_first hr
  · exact w150D6Samples0159_second hr
  · exact w150D6Samples0159_third hr
  · exact w150D6Samples0159_fourth hr
  · exact w150D6Samples0159_fifth hr

theorem w150D6Charge0159_checked :
    blockCheck w150D6Packet0159 w150D6Samples0159 MeshSide.shared 20000000 w150D6Charge0159 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0159_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0159 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0159 b :=
  blockPrices_sound w150D6Charge0159_checked w150D6Charge0159_columns hb

theorem w150D6Charge0159_peak :
    packetPeaks w150D6Packet0159 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0159_checked w150D6Charge0159_columns (by decide)

def w150D6Charge0160 : Component → Lanes × Lanes
  | .rough => (⟨105442259999919320000000, 0⟩, ⟨105442278819518640000000, 0⟩)
  | .score .first => (⟨0, 521534234186759969096304⟩, ⟨0, 521534141102036943924152⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1012245876667378944000000⟩, ⟨0, 1012245695999225472000000⟩)
  | .residual .second => (⟨1012245695999225472000000, 0⟩, ⟨1012245876667378944000000, 0⟩)
  | .score .third => (⟨0, 98142921081730760675496⟩, ⟨0, 98142903564938905161748⟩)
  | .residual .third => (⟨98142903564938905161748, 0⟩, ⟨98142921081730760675496, 0⟩)
  | .score .fourth => (⟨755670113446593792886904, 0⟩, ⟨755670248320493054669808, 0⟩)
  | .residual .fourth => (⟨256575582552631679113096, 0⟩, ⟨256575628346885889330192, 0⟩)
  | .score .fifth => (⟨393434448273334960442552, 0⟩, ⟨393434518494503163733104, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0160_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0160 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0160_first hr
  · exact w150D6Samples0160_second hr
  · exact w150D6Samples0160_third hr
  · exact w150D6Samples0160_fourth hr
  · exact w150D6Samples0160_fifth hr

theorem w150D6Charge0160_checked :
    blockCheck w150D6Packet0160 w150D6Samples0160 MeshSide.shared 20000000 w150D6Charge0160 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0160_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0160 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0160 b :=
  blockPrices_sound w150D6Charge0160_checked w150D6Charge0160_columns hb

theorem w150D6Charge0160_peak :
    packetPeaks w150D6Packet0160 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0160_checked w150D6Charge0160_columns (by decide)

def w150D6ChargePage010 : Component → Lanes × Lanes
  | .rough => (⟨1560666480081339800000000, 0⟩, ⟨1560667097804819100000000, 0⟩)
  | .score .first => (⟨0, 8913470010147335745719212⟩, ⟨0, 8913466069482858218667312⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 15878814635892722112000000⟩, ⟨0, 15878808073558694784000000⟩)
  | .residual .second => (⟨15878808073558694784000000, 0⟩, ⟨15878814635892722112000000, 0⟩)
  | .score .third => (⟨47526093961977389361378, 2702379471951728906230100⟩, ⟨47526127647160509051198, 2702378101330586068057338⟩)
  | .residual .third => (⟨2702378101330586068057338, 0⟩, ⟨2702379471951728906230100, 0⟩)
  | .score .fourth => (⟨10579257620959796493272596, 0⟩, ⟨10579261424084741438606330, 0⟩)
  | .residual .fourth => (⟨5299550452598898290727404, 0⟩, ⟨5299553211807980673393670, 0⟩)
  | .score .fifth => (⟨6139769007529829811317660, 0⟩, ⟨6139771442590125766291428, 0⟩)
  | .residual .fifth => (⟨203778994149110, 0⟩, ⟨203779004461990, 0⟩)

theorem w150D6ChargePage010_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page010.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage010 b := by
  have h1 := w150D6Charge0145_price hb
  have h2 := w150D6Charge0146_price hb
  have h3 := w150D6Charge0147_price hb
  have h4 := w150D6Charge0148_price hb
  have h5 := w150D6Charge0149_price hb
  have h6 := w150D6Charge0150_price hb
  have h7 := w150D6Charge0151_price hb
  have h8 := w150D6Charge0152_price hb
  have h9 := w150D6Charge0153_price hb
  have h10 := w150D6Charge0154_price hb
  have h11 := w150D6Charge0155_price hb
  have h12 := w150D6Charge0156_price hb
  have h13 := w150D6Charge0157_price hb
  have h14 := w150D6Charge0158_price hb
  have h15 := w150D6Charge0159_price hb
  have h16 := w150D6Charge0160_price hb
  simp only [w150D6Page010, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage010_peak :
    packetPeaks (w150D6Page010.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page010, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0145_peak, w150D6Charge0146_peak, w150D6Charge0147_peak, w150D6Charge0148_peak, w150D6Charge0149_peak, w150D6Charge0150_peak, w150D6Charge0151_peak, w150D6Charge0152_peak, w150D6Charge0153_peak, w150D6Charge0154_peak, w150D6Charge0155_peak, w150D6Charge0156_peak, w150D6Charge0157_peak, w150D6Charge0158_peak, w150D6Charge0159_peak, w150D6Charge0160_peak]


end Goldbach.DS7.Finite
