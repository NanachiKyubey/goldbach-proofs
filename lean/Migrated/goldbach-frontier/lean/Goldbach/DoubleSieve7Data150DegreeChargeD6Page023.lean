import Goldbach.DoubleSieve7Data150DegreeD6Page023
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0080
import Goldbach.DoubleSieve7Data150SamplesD6Part0081
import Goldbach.DoubleSieve7Data150SamplesD6Part0082
import Goldbach.DoubleSieve7Data150SamplesD6Part0083

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0353 : Component → Lanes × Lanes
  | .rough => (⟨6742628564400000000, 0⟩, ⟨6742628974240000000, 0⟩)
  | .score .first => (⟨0, 65870327641422403824⟩, ⟨0, 65870323637599090440⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 80911547690880000000⟩, ⟨0, 80911542772800000000⟩)
  | .residual .second => (⟨80911542772800000000, 0⟩, ⟨80911547690880000000, 0⟩)
  | .score .third => (⟨0, 31612586022076218416⟩, ⟨0, 31612584100555353960⟩)
  | .residual .third => (⟨31612584100555353960, 0⟩, ⟨31612586022076218416, 0⟩)
  | .score .fourth => (⟨5768736105552336360, 0⟩, ⟨5768736456195825456, 0⟩)
  | .residual .fourth => (⟨75142806667247663640, 0⟩, ⟨75142811234684174544, 0⟩)
  | .score .fifth => (⟨34976065471152090480, 0⟩, ⟨34976067597116843808, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0353_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0353 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0353_first hr
  · exact w150D6Samples0353_second hr
  · exact w150D6Samples0353_third hr
  · exact w150D6Samples0353_fourth hr
  · exact w150D6Samples0353_fifth hr

theorem w150D6Charge0353_checked :
    blockCheck w150D6Packet0353 w150D6Samples0353 MeshSide.shared 20000000 w150D6Charge0353 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0353_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0353 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0353 b :=
  blockPrices_sound w150D6Charge0353_checked w150D6Charge0353_columns hb

theorem w150D6Charge0353_peak :
    packetPeaks w150D6Packet0353 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0353_checked w150D6Charge0353_columns (by decide)

def w150D6Charge0354 : Component → Lanes × Lanes
  | .rough => (⟨7105270277580000000, 0⟩, ⟨7105270742460000000, 0⟩)
  | .score .first => (⟨0, 69413060332243292346⟩, ⟨0, 69413055790721279058⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 85263248909520000000⟩, ⟨0, 85263243330960000000⟩)
  | .residual .second => (⟨85263243330960000000, 0⟩, ⟨85263248909520000000, 0⟩)
  | .score .third => (⟨0, 33012211923300617172⟩, ⟨0, 33012209763394593156⟩)
  | .residual .third => (⟨33012209763394593156, 0⟩, ⟨33012211923300617172, 0⟩)
  | .score .fourth => (⟨3789522718263433926, 0⟩, ⟨3789522966202393662, 0⟩)
  | .residual .fourth => (⟨81473720612696566074, 0⟩, ⟨81473725943317606338, 0⟩)
  | .score .fifth => (⟨36041762009619431136, 0⟩, ⟨36041764367741454432, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0354_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0354 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0354_first hr
  · exact w150D6Samples0354_second hr
  · exact w150D6Samples0354_third hr
  · exact w150D6Samples0354_fourth hr
  · exact w150D6Samples0354_fifth hr

theorem w150D6Charge0354_checked :
    blockCheck w150D6Packet0354 w150D6Samples0354 MeshSide.shared 20000000 w150D6Charge0354 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0354_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0354 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0354 b :=
  blockPrices_sound w150D6Charge0354_checked w150D6Charge0354_columns hb

theorem w150D6Charge0354_peak :
    packetPeaks w150D6Packet0354 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0354_checked w150D6Charge0354_columns (by decide)

def w150D6Charge0355 : Component → Lanes × Lanes
  | .rough => (⟨213885059708194260000000, 0⟩, ⟨213885102883046840000000, 0⟩)
  | .score .first => (⟨0, 1770326172177510142069508⟩, ⟨0, 1770325814836748738510602⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2566621234596562080000000⟩, ⟨0, 2566620716498331120000000⟩)
  | .residual .second => (⟨2566620716498331120000000, 0⟩, ⟨2566621234596562080000000, 0⟩)
  | .score .third => (⟨0, 1040132245527309553134620⟩, ⟨0, 1040132035947379210566176⟩)
  | .residual .third => (⟨1040132035947379210566176, 0⟩, ⟨1040132245527309553134620, 0⟩)
  | .score .fourth => (⟨1801935726374066386583202, 0⟩, ⟨1801936089462210912928712, 0⟩)
  | .residual .fourth => (⟨764684990124264733416798, 0⟩, ⟨764685145134351167071288, 0⟩)
  | .score .fifth => (⟨1053312637266877735567536, 0⟩, ⟨1053312849537574762849236, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0355_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0355 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0355_first hr
  · exact w150D6Samples0355_second hr
  · exact w150D6Samples0355_third hr
  · exact w150D6Samples0355_fourth hr
  · exact w150D6Samples0355_fifth hr

theorem w150D6Charge0355_checked :
    blockCheck w150D6Packet0355 w150D6Samples0355 MeshSide.shared 20000000 w150D6Charge0355 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0355_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0355 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0355 b :=
  blockPrices_sound w150D6Charge0355_checked w150D6Charge0355_columns hb

theorem w150D6Charge0355_peak :
    packetPeaks w150D6Packet0355 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0355_checked w150D6Charge0355_columns (by decide)

def w150D6Charge0356 : Component → Lanes × Lanes
  | .rough => (⟨104815100684758060000000, 0⟩, ⟨104815123139400180000000, 0⟩)
  | .score .first => (⟨0, 864322139567536107088566⟩, ⟨0, 864321954402993633864122⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1257781477672802160000000⟩, ⟨0, 1257781208217096720000000⟩)
  | .residual .second => (⟨1257781208217096720000000, 0⟩, ⟨1257781477672802160000000, 0⟩)
  | .score .third => (⟨0, 438611512999158350931690⟩, ⟨0, 438611419035002615416230⟩)
  | .residual .third => (⟨438611419035002615416230, 0⟩, ⟨438611512999158350931690, 0⟩)
  | .score .fourth => (⟨761656936360092084424708, 0⟩, ⟨761657099530606756920924, 0⟩)
  | .residual .fourth => (⟨496124271857004635575292, 0⟩, ⟨496124378142195403079076, 0⟩)
  | .score .fifth => (⟨450691086869659201460274, 0⟩, ⟨450691183421654059236222, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0356_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0356 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0356_first hr
  · exact w150D6Samples0356_second hr
  · exact w150D6Samples0356_third hr
  · exact w150D6Samples0356_fourth hr
  · exact w150D6Samples0356_fifth hr

theorem w150D6Charge0356_checked :
    blockCheck w150D6Packet0356 w150D6Samples0356 MeshSide.shared 20000000 w150D6Charge0356 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0356_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0356 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0356 b :=
  blockPrices_sound w150D6Charge0356_checked w150D6Charge0356_columns hb

theorem w150D6Charge0356_peak :
    packetPeaks w150D6Packet0356 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0356_checked w150D6Charge0356_columns (by decide)

def w150D6Charge0357 : Component → Lanes × Lanes
  | .rough => (⟨66317278490523180000000, 0⟩, ⟨66317292783050080000000, 0⟩)
  | .score .first => (⟨0, 545332516677841183031536⟩, ⟨0, 545332399149224784883806⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 795807513396600960000000⟩, ⟨0, 795807341886278160000000⟩)
  | .residual .second => (⟨795807341886278160000000, 0⟩, ⟨795807513396600960000000, 0⟩)
  | .score .third => (⟨0, 243843923981653321164256⟩, ⟨0, 243843871429058113295676⟩)
  | .residual .third => (⟨243843871429058113295676, 0⟩, ⟨243843923981653321164256, 0⟩)
  | .score .fourth => (⟨424430920557468653668218, 0⟩, ⟨424431012029713705555408, 0⟩)
  | .residual .fourth => (⟨371376421328809506331782, 0⟩, ⟨371376501366887254444592, 0⟩)
  | .score .fifth => (⟨254147958364890246702084, 0⟩, ⟨254148013138195397174304, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0357_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0357 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0357_first hr
  · exact w150D6Samples0357_second hr
  · exact w150D6Samples0357_third hr
  · exact w150D6Samples0357_fourth hr
  · exact w150D6Samples0357_fifth hr

theorem w150D6Charge0357_checked :
    blockCheck w150D6Packet0357 w150D6Samples0357 MeshSide.shared 20000000 w150D6Charge0357 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0357_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0357 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0357 b :=
  blockPrices_sound w150D6Charge0357_checked w150D6Charge0357_columns hb

theorem w150D6Charge0357_peak :
    packetPeaks w150D6Packet0357 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0357_checked w150D6Charge0357_columns (by decide)

def w150D6Charge0358 : Component → Lanes × Lanes
  | .rough => (⟨10652914509367920000000, 0⟩, ⟨10652925331828700000000, 0⟩)
  | .score .first => (⟨0, 87354037789744399594890⟩, ⟨0, 87353949045515138029224⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 127835103981944400000000⟩, ⟨0, 127834974112415040000000⟩)
  | .residual .second => (⟨127834974112415040000000, 0⟩, ⟨127835103981944400000000, 0⟩)
  | .score .third => (⟨0, 33761633401650928690330⟩, ⟨0, 33761599102719698372328⟩)
  | .residual .third => (⟨33761599102719698372328, 0⟩, ⟨33761633401650928690330, 0⟩)
  | .score .fourth => (⟨58946180926602671464128, 0⟩, ⟨58946240810940487932080, 0⟩)
  | .residual .fourth => (⟨68888793185812368535872, 0⟩, ⟨68888863171003912067920, 0⟩)
  | .score .fifth => (⟨35844284370376262330424, 0⟩, ⟨35844320785139700489390, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0358_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0358 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0358_first hr
  · exact w150D6Samples0358_second hr
  · exact w150D6Samples0358_third hr
  · exact w150D6Samples0358_fourth hr
  · exact w150D6Samples0358_fifth hr

theorem w150D6Charge0358_checked :
    blockCheck w150D6Packet0358 w150D6Samples0358 MeshSide.shared 20000000 w150D6Charge0358 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0358_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0358 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0358 b :=
  blockPrices_sound w150D6Charge0358_checked w150D6Charge0358_columns hb

theorem w150D6Charge0358_peak :
    packetPeaks w150D6Packet0358 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0358_checked w150D6Charge0358_columns (by decide)

def w150D6Charge0359 : Component → Lanes × Lanes
  | .rough => (⟨8431256971199300000000, 0⟩, ⟨8431257771195300000000, 0⟩)
  | .score .first => (⟨0, 61580652189654117339360⟩, ⟨0, 61580646346602372744160⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 80940074603474880000000⟩, ⟨0, 80940066923513280000000⟩)
  | .residual .second => (⟨80940066923513280000000, 0⟩, ⟨80940074603474880000000, 0⟩)
  | .score .third => (⟨0, 32730617347592672895390⟩, ⟨0, 32730614241963161120590⟩)
  | .residual .third => (⟨32730614241963161120590, 0⟩, ⟨32730617347592672895390, 0⟩)
  | .score .fourth => (⟨74195105189090090236360, 0⟩, ⟨74195112229059050215560, 0⟩)
  | .residual .fourth => (⟨6744961734423189763640, 0⟩, ⟨6744962374415829784440, 0⟩)
  | .score .fifth => (⟨34063326168886692072990, 0⟩, ⟨34063329400969971575790, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0359_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0359 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0359_first hr
  · exact w150D6Samples0359_second hr
  · exact w150D6Samples0359_third hr
  · exact w150D6Samples0359_fourth hr
  · exact w150D6Samples0359_fifth hr

theorem w150D6Charge0359_checked :
    blockCheck w150D6Packet0359 w150D6Samples0359 MeshSide.shared 20000000 w150D6Charge0359 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0359_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0359 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0359 b :=
  blockPrices_sound w150D6Charge0359_checked w150D6Charge0359_columns hb

theorem w150D6Charge0359_peak :
    packetPeaks w150D6Packet0359 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0359_checked w150D6Charge0359_columns (by decide)

def w150D6Charge0360 : Component → Lanes × Lanes
  | .rough => (⟨204312112670799380000000, 0⟩, ⟨204312174240392240000000, 0⟩)
  | .score .first => (⟨0, 1738226092279679763110504⟩, ⟨0, 1738225568464233139907798⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2451746090884706880000000⟩, ⟨0, 2451745352049592560000000⟩)
  | .residual .second => (⟨2451745352049592560000000, 0⟩, ⟨2451746090884706880000000, 0⟩)
  | .score .third => (⟨0, 949266826725349145366936⟩, ⟨0, 949266540663237309501482⟩)
  | .residual .third => (⟨949266540663237309501482, 0⟩, ⟨949266826725349145366936, 0⟩)
  | .score .fourth => (⟨1314408980461391477130130, 0⟩, ⟨1314409376559423652693240, 0⟩)
  | .residual .fourth => (⟨1137336371588201082869870, 0⟩, ⟨1137336714325283227306760, 0⟩)
  | .score .fifth => (⟨977034579465114386157344, 0⟩, ⟨977034873895143430666112, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0360_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0360 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0360_first hr
  · exact w150D6Samples0360_second hr
  · exact w150D6Samples0360_third hr
  · exact w150D6Samples0360_fourth hr
  · exact w150D6Samples0360_fifth hr

theorem w150D6Charge0360_checked :
    blockCheck w150D6Packet0360 w150D6Samples0360 MeshSide.shared 20000000 w150D6Charge0360 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0360_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0360 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0360 b :=
  blockPrices_sound w150D6Charge0360_checked w150D6Charge0360_columns hb

theorem w150D6Charge0360_peak :
    packetPeaks w150D6Packet0360 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0360_checked w150D6Charge0360_columns (by decide)

def w150D6Charge0361 : Component → Lanes × Lanes
  | .rough => (⟨57551525265669760000000, 0⟩, ⟨57551550441566080000000, 0⟩)
  | .score .first => (⟨0, 489631158792215458274368⟩, ⟨0, 489630944603315346709696⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 690618605298792960000000⟩, ⟨0, 690618303188037120000000⟩)
  | .residual .second => (⟨690618303188037120000000, 0⟩, ⟨690618605298792960000000, 0⟩)
  | .score .third => (⟨0, 254997930621644639015744⟩, ⟨0, 254997819072930244895168⟩)
  | .residual .third => (⟨254997819072930244895168, 0⟩, ⟨254997930621644639015744, 0⟩)
  | .score .fourth => (⟨370248443225355995293760, 0⟩, ⟨370248605190419062758080, 0⟩)
  | .residual .fourth => (⟨320369859962681124706240, 0⟩, ⟨320370000108373897241920, 0⟩)
  | .score .fifth => (⟨258649612985002681908544, 0⟩, ⟨258649726131193154863552, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0361_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0361 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0361_first hr
  · exact w150D6Samples0361_second hr
  · exact w150D6Samples0361_third hr
  · exact w150D6Samples0361_fourth hr
  · exact w150D6Samples0361_fifth hr

theorem w150D6Charge0361_checked :
    blockCheck w150D6Packet0361 w150D6Samples0361 MeshSide.shared 20000000 w150D6Charge0361 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0361_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0361 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0361 b :=
  blockPrices_sound w150D6Charge0361_checked w150D6Charge0361_columns hb

theorem w150D6Charge0361_peak :
    packetPeaks w150D6Packet0361 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0361_checked w150D6Charge0361_columns (by decide)

def w150D6Charge0362 : Component → Lanes × Lanes
  | .rough => (⟨77020329017691060000000, 0⟩, ⟨77020444457768260000000, 0⟩)
  | .score .first => (⟨0, 653489211157314179938026⟩, ⟨0, 653488231692114823266306⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 924245333493219120000000⟩, ⟨0, 924243948212292720000000⟩)
  | .residual .second => (⟨924243948212292720000000, 0⟩, ⟨924245333493219120000000, 0⟩)
  | .score .third => (⟨0, 318746536905629054550116⟩, ⟨0, 318746059160725260928596⟩)
  | .residual .third => (⟨318746059160725260928596, 0⟩, ⟨318746536905629054550116, 0⟩)
  | .score .fourth => (⟨428746893569502524814108, 0⟩, ⟨428747536186524863877068, 0⟩)
  | .residual .fourth => (⟨495497054642790195185892, 0⟩, ⟨495497797306694256122932, 0⟩)
  | .score .fifth => (⟨332304571542374461517982, 0⟩, ⟨332305069609130109280822, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0362_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0362 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0362_first hr
  · exact w150D6Samples0362_second hr
  · exact w150D6Samples0362_third hr
  · exact w150D6Samples0362_fourth hr
  · exact w150D6Samples0362_fifth hr

theorem w150D6Charge0362_checked :
    blockCheck w150D6Packet0362 w150D6Samples0362 MeshSide.shared 20000000 w150D6Charge0362 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0362_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0362 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0362 b :=
  blockPrices_sound w150D6Charge0362_checked w150D6Charge0362_columns hb

theorem w150D6Charge0362_peak :
    packetPeaks w150D6Packet0362 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0362_checked w150D6Charge0362_columns (by decide)

def w150D6Charge0363 : Component → Lanes × Lanes
  | .rough => (⟨33169589344990260000000, 0⟩, ⟨33169603075877600000000, 0⟩)
  | .score .first => (⟨0, 281431480966612910099760⟩, ⟨0, 281431364465250194300226⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 398035236910531200000000⟩, ⟨0, 398035072139883120000000⟩)
  | .residual .second => (⟨398035072139883120000000, 0⟩, ⟨398035236910531200000000, 0⟩)
  | .score .third => (⟨0, 130127072774120046763200⟩, ⟨0, 130127018906723079181320⟩)
  | .residual .third => (⟨130127018906723079181320, 0⟩, ⟨130127072774120046763200, 0⟩)
  | .score .fourth => (⟨184644217624337751616668, 0⟩, ⟨184644294059681096171680, 0⟩)
  | .residual .fourth => (⟨213390854515545368383332, 0⟩, ⟨213390942850850103828320, 0⟩)
  | .score .fifth => (⟨133562751506748646304328, 0⟩, ⟨133562806796401909273280, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0363_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0363 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0363_first hr
  · exact w150D6Samples0363_second hr
  · exact w150D6Samples0363_third hr
  · exact w150D6Samples0363_fourth hr
  · exact w150D6Samples0363_fifth hr

theorem w150D6Charge0363_checked :
    blockCheck w150D6Packet0363 w150D6Samples0363 MeshSide.shared 20000000 w150D6Charge0363 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0363_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0363 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0363 b :=
  blockPrices_sound w150D6Charge0363_checked w150D6Charge0363_columns hb

theorem w150D6Charge0363_peak :
    packetPeaks w150D6Packet0363 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0363_checked w150D6Charge0363_columns (by decide)

def w150D6Charge0364 : Component → Lanes × Lanes
  | .rough => (⟨131093608156680000000, 0⟩, ⟨131093611666560000000, 0⟩)
  | .score .first => (⟨0, 1109254245251260268736⟩, ⟨0, 1109254215552259372908⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1573123339998720000000⟩, ⟨0, 1573123297880160000000⟩)
  | .residual .second => (⟨1573123297880160000000, 0⟩, ⟨1573123339998720000000, 0⟩)
  | .score .third => (⟨0, 475971316133126217408⟩, ⟨0, 475971303389544117324⟩)
  | .residual .third => (⟨475971303389544117324, 0⟩, ⟨475971316133126217408, 0⟩)
  | .score .fourth => (⟨616140626913797599068, 0⟩, ⟨616140643410251499456, 0⟩)
  | .residual .fourth => (⟨956982670966362400932, 0⟩, ⟨956982696588468500544, 0⟩)
  | .score .fifth => (⟨504309323618423453208, 0⟩, ⟨504309337120723326336, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0364_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0364 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0364_first hr
  · exact w150D6Samples0364_second hr
  · exact w150D6Samples0364_third hr
  · exact w150D6Samples0364_fourth hr
  · exact w150D6Samples0364_fifth hr

theorem w150D6Charge0364_checked :
    blockCheck w150D6Packet0364 w150D6Samples0364 MeshSide.shared 20000000 w150D6Charge0364 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0364_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0364 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0364 b :=
  blockPrices_sound w150D6Charge0364_checked w150D6Charge0364_columns hb

theorem w150D6Charge0364_peak :
    packetPeaks w150D6Packet0364 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0364_checked w150D6Charge0364_columns (by decide)

def w150D6Charge0365 : Component → Lanes × Lanes
  | .rough => (⟨901947669172780000000, 0⟩, ⟨901947706197460000000, 0⟩)
  | .score .first => (⟨0, 7631869389935944900526⟩, ⟨0, 7631869076650019316818⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10823372474369520000000⟩, ⟨0, 10823372030073360000000⟩)
  | .residual .second => (⟨10823372030073360000000, 0⟩, ⟨10823372474369520000000, 0⟩)
  | .score .third => (⟨0, 3080502905685431050162⟩, ⟨0, 3080502779231720332366⟩)
  | .residual .third => (⟨3080502779231720332366, 0⟩, ⟨3080502905685431050162, 0⟩)
  | .score .fourth => (⟨4239158645045178781178, 0⟩, ⟨4239158819061363607046, 0⟩)
  | .residual .fourth => (⟨6584213385028181218822, 0⟩, ⟨6584213655308156392954, 0⟩)
  | .score .fifth => (⟨3210120776820871373386, 0⟩, ⟨3210120908595361829302, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0365_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0365 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0365_first hr
  · exact w150D6Samples0365_second hr
  · exact w150D6Samples0365_third hr
  · exact w150D6Samples0365_fourth hr
  · exact w150D6Samples0365_fifth hr

theorem w150D6Charge0365_checked :
    blockCheck w150D6Packet0365 w150D6Samples0365 MeshSide.shared 20000000 w150D6Charge0365 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0365_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0365 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0365 b :=
  blockPrices_sound w150D6Charge0365_checked w150D6Charge0365_columns hb

theorem w150D6Charge0365_peak :
    packetPeaks w150D6Packet0365 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0365_checked w150D6Charge0365_columns (by decide)

def w150D6Charge0366 : Component → Lanes × Lanes
  | .rough => (⟨51542159494976020000000, 0⟩, ⟨51542198242062780000000, 0⟩)
  | .score .first => (⟨0, 450796235263502440830630⟩, ⟨0, 450795896375340224619170⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 618506378904753360000000⟩, ⟨0, 618505913939712240000000⟩)
  | .residual .second => (⟨618505913939712240000000, 0⟩, ⟨618506378904753360000000, 0⟩)
  | .score .third => (⟨0, 237094369624479998313900⟩, ⟨0, 237094191387687166880100⟩)
  | .residual .third => (⟨237094191387687166880100, 0⟩, ⟨237094369624479998313900, 0⟩)
  | .score .fourth => (⟨243966487910710552042770, 0⟩, ⟨243966671313788075991030, 0⟩)
  | .residual .fourth => (⟨374539426029001687957230, 0⟩, ⟨374539707590965284008970, 0⟩)
  | .score .fifth => (⟨247232565085644646999712, 0⟩, ⟨247232750944012692377568, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0366_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0366 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0366_first hr
  · exact w150D6Samples0366_second hr
  · exact w150D6Samples0366_third hr
  · exact w150D6Samples0366_fourth hr
  · exact w150D6Samples0366_fifth hr

theorem w150D6Charge0366_checked :
    blockCheck w150D6Packet0366 w150D6Samples0366 MeshSide.shared 20000000 w150D6Charge0366 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0366_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0366 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0366 b :=
  blockPrices_sound w150D6Charge0366_checked w150D6Charge0366_columns hb

theorem w150D6Charge0366_peak :
    packetPeaks w150D6Packet0366 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0366_checked w150D6Charge0366_columns (by decide)

def w150D6Charge0367 : Component → Lanes × Lanes
  | .rough => (⟨52601564490589640000000, 0⟩, ⟨52601646020581180000000, 0⟩)
  | .score .first => (⟨0, 460062333456897262397030⟩, ⟨0, 460061620382668749897940⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 631219752246974160000000⟩, ⟨0, 631218773887075680000000⟩)
  | .residual .second => (⟨631218773887075680000000, 0⟩, ⟨631219752246974160000000, 0⟩)
  | .score .third => (⟨0, 230638250215419061684072⟩, ⟨0, 230637892737354943572656⟩)
  | .residual .third => (⟨230637892737354943572656, 0⟩, ⟨230638250215419061684072, 0⟩)
  | .score .fourth => (⟨248981010363540830713140, 0⟩, ⟨248981396272588691669430, 0⟩)
  | .residual .fourth => (⟨382237763523534849286860, 0⟩, ⟨382238355974385468330570, 0⟩)
  | .score .fifth => (⟨237173284694828619392068, 0⟩, ⟨237173652302447935405166, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0367_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0367 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0367_first hr
  · exact w150D6Samples0367_second hr
  · exact w150D6Samples0367_third hr
  · exact w150D6Samples0367_fourth hr
  · exact w150D6Samples0367_fifth hr

theorem w150D6Charge0367_checked :
    blockCheck w150D6Packet0367 w150D6Samples0367 MeshSide.shared 20000000 w150D6Charge0367 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0367_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0367 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0367 b :=
  blockPrices_sound w150D6Charge0367_checked w150D6Charge0367_columns hb

theorem w150D6Charge0367_peak :
    packetPeaks w150D6Packet0367 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0367_checked w150D6Charge0367_columns (by decide)

def w150D6Charge0368 : Component → Lanes × Lanes
  | .rough => (⟨9033336240896440000000, 0⟩, ⟨9033347669769620000000, 0⟩)
  | .score .first => (⟨0, 79007090505410755004770⟩, ⟨0, 79006990546674446325740⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 108400172037235440000000⟩, ⟨0, 108400034890757280000000⟩)
  | .residual .second => (⟨108400034890757280000000, 0⟩, ⟨108400172037235440000000, 0⟩)
  | .score .third => (⟨0, 37662156498650077456396⟩, ⟨0, 37662108848982861740552⟩)
  | .residual .third => (⟨37662108848982861740552, 0⟩, ⟨37662156498650077456396, 0⟩)
  | .score .fourth => (⟨42757838212480393964940, 0⟩, ⟨42757892309205828476370, 0⟩)
  | .residual .fourth => (⟨65642196678276886035060, 0⟩, ⟨65642279728029611523630, 0⟩)
  | .score .fifth => (⟨38129909199553924782392, 0⟩, ⟨38129957441076766997716, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0368_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0368 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0368_first hr
  · exact w150D6Samples0368_second hr
  · exact w150D6Samples0368_third hr
  · exact w150D6Samples0368_fourth hr
  · exact w150D6Samples0368_fifth hr

theorem w150D6Charge0368_checked :
    blockCheck w150D6Packet0368 w150D6Samples0368 MeshSide.shared 20000000 w150D6Charge0368 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0368_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0368 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0368 b :=
  blockPrices_sound w150D6Charge0368_checked w150D6Charge0368_columns hb

theorem w150D6Charge0368_peak :
    packetPeaks w150D6Packet0368 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0368_checked w150D6Charge0368_columns (by decide)

def w150D6ChargePage023 : Component → Lanes × Lanes
  | .rough => (⟨890379116065826720000000, 0⟩, ⟨890379555274119580000000, 0⟩)
  | .score .first => (⟨0, 7490435527847079589644380⟩, ⟨0, 7490431786982312192118014⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10664319644638566240000000⟩, ⟨0, 10664314376059042320000000⟩)
  | .residual .second => (⟨10664314376059042320000000, 0⟩, ⟨10664319644638566240000000, 0⟩)
  | .score .third => (⟨0, 3951234175642420784069808⟩, ⟨0, 3951232269410248879867680⟩)
  | .residual .third => (⟨3951232269410248879867680, 0⟩, ⟨3951234175642420784069808, 0⟩)
  | .score .fourth => (⟨5959783598305422204102664, 0⟩, ⟨5959786183676056198515202, 0⟩)
  | .residual .fourth => (⟨4704530777753620115897336, 0⟩, ⟨4704533460962510041484798, 0⟩)
  | .score .fifth => (⟨4055932015447877571543888, 0⟩, ⟨4055933981480620833643036, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D6ChargePage023_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page023.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage023 b := by
  have h1 := w150D6Charge0353_price hb
  have h2 := w150D6Charge0354_price hb
  have h3 := w150D6Charge0355_price hb
  have h4 := w150D6Charge0356_price hb
  have h5 := w150D6Charge0357_price hb
  have h6 := w150D6Charge0358_price hb
  have h7 := w150D6Charge0359_price hb
  have h8 := w150D6Charge0360_price hb
  have h9 := w150D6Charge0361_price hb
  have h10 := w150D6Charge0362_price hb
  have h11 := w150D6Charge0363_price hb
  have h12 := w150D6Charge0364_price hb
  have h13 := w150D6Charge0365_price hb
  have h14 := w150D6Charge0366_price hb
  have h15 := w150D6Charge0367_price hb
  have h16 := w150D6Charge0368_price hb
  simp only [w150D6Page023, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage023_peak :
    packetPeaks (w150D6Page023.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page023, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0353_peak, w150D6Charge0354_peak, w150D6Charge0355_peak, w150D6Charge0356_peak, w150D6Charge0357_peak, w150D6Charge0358_peak, w150D6Charge0359_peak, w150D6Charge0360_peak, w150D6Charge0361_peak, w150D6Charge0362_peak, w150D6Charge0363_peak, w150D6Charge0364_peak, w150D6Charge0365_peak, w150D6Charge0366_peak, w150D6Charge0367_peak, w150D6Charge0368_peak]


end Goldbach.DS7.Finite
