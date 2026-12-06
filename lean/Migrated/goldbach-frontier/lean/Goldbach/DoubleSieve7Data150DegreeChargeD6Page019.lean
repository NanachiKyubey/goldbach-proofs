import Goldbach.DoubleSieve7Data150DegreeD6Page019
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0069
import Goldbach.DoubleSieve7Data150SamplesD6Part0070
import Goldbach.DoubleSieve7Data150SamplesD6Part0071
import Goldbach.DoubleSieve7Data150SamplesD6Part0072

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0289 : Component → Lanes × Lanes
  | .rough => (⟨135101568698340000000, 0⟩, ⟨135101587474200000000, 0⟩)
  | .score .first => (⟨0, 1213836411342288056580⟩, ⟨0, 1213836242648322660966⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1621219049690400000000⟩, ⟨0, 1621218824380080000000⟩)
  | .residual .second => (⟨1621218824380080000000, 0⟩, ⟨1621219049690400000000, 0⟩)
  | .score .third => (⟨0, 557034909976140736980⟩, ⟨0, 557034832561732214046⟩)
  | .residual .third => (⟨557034832561732214046, 0⟩, ⟨557034909976140736980, 0⟩)
  | .score .fourth => (⟨409808587090716560580, 0⟩, ⟨409808644044227405400, 0⟩)
  | .residual .fourth => (⟨1211410237289363439420, 0⟩, ⟨1211410405646172594600, 0⟩)
  | .score .fifth => (⟨582469256537234749956, 0⟩, ⟨582469337486414840280, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0289_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0289 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0289_first hr
  · exact w150D6Samples0289_second hr
  · exact w150D6Samples0289_third hr
  · exact w150D6Samples0289_fourth hr
  · exact w150D6Samples0289_fifth hr

theorem w150D6Charge0289_checked :
    blockCheck w150D6Packet0289 w150D6Samples0289 MeshSide.shared 20000000 w150D6Charge0289 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0289_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0289 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0289 b :=
  blockPrices_sound w150D6Charge0289_checked w150D6Charge0289_columns hb

theorem w150D6Charge0289_peak :
    packetPeaks w150D6Packet0289 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0289_checked w150D6Charge0289_columns (by decide)

def w150D6Charge0290 : Component → Lanes × Lanes
  | .rough => (⟨585398840522300000000, 0⟩, ⟨585398954062520000000, 0⟩)
  | .score .first => (⟨0, 5259587092109303036148⟩, ⟨0, 5259586071993582973770⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7024787448750240000000⟩, ⟨0, 7024786086267600000000⟩)
  | .residual .second => (⟨7024786086267600000000, 0⟩, ⟨7024787448750240000000, 0⟩)
  | .score .third => (⟨0, 2287561912212933435196⟩, ⟨0, 2287561468532122299790⟩)
  | .residual .third => (⟨2287561468532122299790, 0⟩, ⟨2287561912212933435196, 0⟩)
  | .score .fourth => (⟨1775711962713391915100, 0⟩, ⟨1775712307119142229240, 0⟩)
  | .residual .fourth => (⟨5249074123554208084900, 0⟩, ⟨5249075141631097770760, 0⟩)
  | .score .fifth => (⟨2320635742003139570800, 0⟩, ⟨2320636192098825533920, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0290_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0290 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0290_first hr
  · exact w150D6Samples0290_second hr
  · exact w150D6Samples0290_third hr
  · exact w150D6Samples0290_fourth hr
  · exact w150D6Samples0290_fifth hr

theorem w150D6Charge0290_checked :
    blockCheck w150D6Packet0290 w150D6Samples0290 MeshSide.shared 20000000 w150D6Charge0290 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0290_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0290 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0290 b :=
  blockPrices_sound w150D6Charge0290_checked w150D6Charge0290_columns hb

theorem w150D6Charge0290_peak :
    packetPeaks w150D6Packet0290 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0290_checked w150D6Charge0290_columns (by decide)

def w150D6Charge0291 : Component → Lanes × Lanes
  | .rough => (⟨64974840406536640000000, 0⟩, ⟨64974857258106660000000, 0⟩)
  | .score .first => (⟨0, 585273820301789861151354⟩, ⟨0, 585273668507954831864416⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 779698287097279920000000⟩, ⟨0, 779698084878439680000000⟩)
  | .residual .second => (⟨779698084878439680000000, 0⟩, ⟨779698287097279920000000, 0⟩)
  | .score .third => (⟨0, 314878476280117461697608⟩, ⟨0, 314878394614733115458432⟩)
  | .residual .third => (⟨314878394614733115458432, 0⟩, ⟨314878476280117461697608, 0⟩)
  | .score .fourth => (⟨253402117992402400185568, 0⟩, ⟨253402183713587828994642, 0⟩)
  | .residual .fourth => (⟨526295966886037279814432, 0⟩, ⟨526296103383692091005358, 0⟩)
  | .score .fifth => (⟨332000428111498797104288, 0⟩, ⟨332000514217573486716822, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0291_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0291 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0291_first hr
  · exact w150D6Samples0291_second hr
  · exact w150D6Samples0291_third hr
  · exact w150D6Samples0291_fourth hr
  · exact w150D6Samples0291_fifth hr

theorem w150D6Charge0291_checked :
    blockCheck w150D6Packet0291 w150D6Samples0291 MeshSide.shared 20000000 w150D6Charge0291 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0291_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0291 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0291 b :=
  blockPrices_sound w150D6Charge0291_checked w150D6Charge0291_columns hb

theorem w150D6Charge0291_peak :
    packetPeaks w150D6Packet0291 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0291_checked w150D6Charge0291_columns (by decide)

def w150D6Charge0292 : Component → Lanes × Lanes
  | .rough => (⟨14524611007176980000000, 0⟩, ⟨14524623622320060000000, 0⟩)
  | .score .first => (⟨0, 130833407176439175269814⟩, ⟨0, 130833293543053960497362⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 174295483467840720000000⟩, ⟨0, 174295332086123760000000⟩)
  | .residual .second => (⟨174295332086123760000000, 0⟩, ⟨174295483467840720000000, 0⟩)
  | .score .third => (⟨0, 73517012833038192380604⟩, ⟨0, 73516948980943995750932⟩)
  | .residual .third => (⟨73516948980943995750932, 0⟩, ⟨73517012833038192380604, 0⟩)
  | .score .fourth => (⟨56646036669050948554826, 0⟩, ⟨56646085868155636584222, 0⟩)
  | .residual .fourth => (⟨117649295417072811445174, 0⟩, ⟨117649397599685083415778, 0⟩)
  | .score .fifth => (⟨79258247387088617429218, 0⟩, ⟨79258316225705401321446, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0292_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0292 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0292_first hr
  · exact w150D6Samples0292_second hr
  · exact w150D6Samples0292_third hr
  · exact w150D6Samples0292_fourth hr
  · exact w150D6Samples0292_fifth hr

theorem w150D6Charge0292_checked :
    blockCheck w150D6Packet0292 w150D6Samples0292 MeshSide.shared 20000000 w150D6Charge0292 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0292_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0292 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0292 b :=
  blockPrices_sound w150D6Charge0292_checked w150D6Charge0292_columns hb

theorem w150D6Charge0292_peak :
    packetPeaks w150D6Packet0292 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0292_checked w150D6Charge0292_columns (by decide)

def w150D6Charge0293 : Component → Lanes × Lanes
  | .rough => (⟨60617113586407340000000, 0⟩, ⟨60617135613505540000000, 0⟩)
  | .score .first => (⟨0, 546020784552653450790826⟩, ⟨0, 546020586139229278655246⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 727405627362066480000000⟩, ⟨0, 727405363036888080000000⟩)
  | .residual .second => (⟨727405363036888080000000, 0⟩, ⟨727405627362066480000000, 0⟩)
  | .score .third => (⟨0, 280704267676922626189068⟩, ⟨0, 280704165674404580762628⟩)
  | .residual .third => (⟨280704165674404580762628, 0⟩, ⟨280704267676922626189068, 0⟩)
  | .score .fourth => (⟨236406967270308895707158, 0⟩, ⟨236407053176073375970498, 0⟩)
  | .residual .fourth => (⟨490998395766579184292842, 0⟩, ⟨490998574185993104029502, 0⟩)
  | .score .fifth => (⟨288690779536693038485062, 0⟩, ⟨288690884441393609962322, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0293_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0293 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0293_first hr
  · exact w150D6Samples0293_second hr
  · exact w150D6Samples0293_third hr
  · exact w150D6Samples0293_fourth hr
  · exact w150D6Samples0293_fifth hr

theorem w150D6Charge0293_checked :
    blockCheck w150D6Packet0293 w150D6Samples0293 MeshSide.shared 20000000 w150D6Charge0293 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0293_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0293 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0293 b :=
  blockPrices_sound w150D6Charge0293_checked w150D6Charge0293_columns hb

theorem w150D6Charge0293_peak :
    packetPeaks w150D6Packet0293 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0293_checked w150D6Charge0293_columns (by decide)

def w150D6Charge0294 : Component → Lanes × Lanes
  | .rough => (⟨10468600667109540000000, 0⟩, ⟨10468601570999060000000, 0⟩)
  | .score .first => (⟨0, 94297989918423362664914⟩, ⟨0, 94297981776460535418426⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 125623218851988720000000⟩, ⟨0, 125623208005314480000000⟩)
  | .residual .second => (⟨125623208005314480000000, 0⟩, ⟨125623218851988720000000, 0⟩)
  | .score .third => (⟨0, 46222954503132911133776⟩, ⟨0, 46222950512108524976784⟩)
  | .residual .third => (⟨46222950512108524976784, 0⟩, ⟨46222954503132911133776, 0⟩)
  | .score .fourth => (⟨40827581335549674305298, 0⟩, ⟨40827584860722146696522, 0⟩)
  | .residual .fourth => (⟨84795626669764805694702, 0⟩, ⟨84795633991266573303478, 0⟩)
  | .score .fifth => (⟨46222869903883388233326, 0⟩, ⟨46222873894900814441014, 0⟩)
  | .residual .fifth => (⟨80608225136743458, 0⟩, ⟨80608232096692762, 0⟩)

private theorem w150D6Charge0294_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0294 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0294_first hr
  · exact w150D6Samples0294_second hr
  · exact w150D6Samples0294_third hr
  · exact w150D6Samples0294_fourth hr
  · exact w150D6Samples0294_fifth hr

theorem w150D6Charge0294_checked :
    blockCheck w150D6Packet0294 w150D6Samples0294 MeshSide.shared 20000000 w150D6Charge0294 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0294_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0294 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0294 b :=
  blockPrices_sound w150D6Charge0294_checked w150D6Charge0294_columns hb

theorem w150D6Charge0294_peak :
    packetPeaks w150D6Packet0294 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0294_checked w150D6Charge0294_columns (by decide)

def w150D6Charge0295 : Component → Lanes × Lanes
  | .rough => (⟨15713266035632540000000, 0⟩, ⟨15713275972694080000000, 0⟩)
  | .score .first => (⟨0, 96576276825781501344640⟩, ⟨0, 96576215751031220781320⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 150847449337863168000000⟩, ⟨0, 150847353942072384000000⟩)
  | .residual .second => (⟨150847353942072384000000, 0⟩, ⟨150847449337863168000000, 0⟩)
  | .score .third => (⟨0, 40371101736359869167616⟩, ⟨0, 40371076205711576033408⟩)
  | .residual .third => (⟨40371076205711576033408, 0⟩, ⟨40371101736359869167616, 0⟩)
  | .score .fourth => (⟨108945368795694407985980, 0⟩, ⟨108945437692690854544960, 0⟩)
  | .residual .fourth => (⟨41901985146377976014020, 0⟩, ⟨41902011645172313455040, 0⟩)
  | .score .fifth => (⟨77516220465634395168070, 0⟩, ⟨77516269486853240980640, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0295_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0295 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0295_first hr
  · exact w150D6Samples0295_second hr
  · exact w150D6Samples0295_third hr
  · exact w150D6Samples0295_fourth hr
  · exact w150D6Samples0295_fifth hr

theorem w150D6Charge0295_checked :
    blockCheck w150D6Packet0295 w150D6Samples0295 MeshSide.shared 20000000 w150D6Charge0295 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0295_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0295 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0295 b :=
  blockPrices_sound w150D6Charge0295_checked w150D6Charge0295_columns hb

theorem w150D6Charge0295_peak :
    packetPeaks w150D6Packet0295 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0295_checked w150D6Charge0295_columns (by decide)

def w150D6Charge0296 : Component → Lanes × Lanes
  | .rough => (⟨64805142415435100000000, 0⟩, ⟨64805158160182000000000, 0⟩)
  | .score .first => (⟨0, 399798249902330400770000⟩, ⟨0, 399798152769286759148500⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 622129518337747200000000⟩, ⟨0, 622129367188176960000000⟩)
  | .residual .second => (⟨622129367188176960000000, 0⟩, ⟨622129518337747200000000, 0⟩)
  | .score .third => (⟨0, 199400773284913400805000⟩, ⟨0, 199400724839468683655250⟩)
  | .residual .third => (⟨199400724839468683655250, 0⟩, ⟨199400773284913400805000, 0⟩)
  | .score .fourth => (⟨479558293653246677109870, 0⟩, ⟨479558410164431992673400, 0⟩)
  | .residual .fourth => (⟨142571073534930282890130, 0⟩, ⟨142571108173315207326600, 0⟩)
  | .score .fifth => (⟨348933983317459439469640, 0⟩, ⟨348934068092788176864800, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0296_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0296 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0296_first hr
  · exact w150D6Samples0296_second hr
  · exact w150D6Samples0296_third hr
  · exact w150D6Samples0296_fourth hr
  · exact w150D6Samples0296_fifth hr

theorem w150D6Charge0296_checked :
    blockCheck w150D6Packet0296 w150D6Samples0296 MeshSide.shared 20000000 w150D6Charge0296 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0296_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0296 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0296 b :=
  blockPrices_sound w150D6Charge0296_checked w150D6Charge0296_columns hb

theorem w150D6Charge0296_peak :
    packetPeaks w150D6Packet0296 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0296_checked w150D6Charge0296_columns (by decide)

def w150D6Charge0297 : Component → Lanes × Lanes
  | .rough => (⟨756816853904940000000, 0⟩, ⟨756817100048880000000, 0⟩)
  | .score .first => (⟨0, 4633827204312338974140⟩, ⟨0, 4633825697163747807560⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7265444160469248000000⟩, ⟨0, 7265441797487424000000⟩)
  | .residual .second => (⟨7265441797487424000000, 0⟩, ⟨7265444160469248000000, 0⟩)
  | .score .third => (⟨0, 1555256503408885739466⟩, ⟨0, 1555255996207797543184⟩)
  | .residual .third => (⟨1555255996207797543184, 0⟩, ⟨1555256503408885739466, 0⟩)
  | .score .fourth => (⟨4889531012544905939164, 0⟩, ⟨4889532604060414913370, 0⟩)
  | .residual .fourth => (⟨2375910784942518060836, 0⟩, ⟨2375911556408833086630, 0⟩)
  | .score .fifth => (⟨3387638497524475931838, 0⟩, ⟨3387639600528798991410, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0297_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0297 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0297_first hr
  · exact w150D6Samples0297_second hr
  · exact w150D6Samples0297_third hr
  · exact w150D6Samples0297_fourth hr
  · exact w150D6Samples0297_fifth hr

theorem w150D6Charge0297_checked :
    blockCheck w150D6Packet0297 w150D6Samples0297 MeshSide.shared 20000000 w150D6Charge0297 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0297_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0297 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0297 b :=
  blockPrices_sound w150D6Charge0297_checked w150D6Charge0297_columns hb

theorem w150D6Charge0297_peak :
    packetPeaks w150D6Packet0297 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0297_checked w150D6Charge0297_columns (by decide)

def w150D6Charge0298 : Component → Lanes × Lanes
  | .rough => (⟨73297052469450960000000, 0⟩, ⟨73297094106502460000000, 0⟩)
  | .score .first => (⟨0, 379735642773974122452810⟩, ⟨0, 379735427061841093117560⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 527739077566817712000000⟩, ⟨0, 527738777780046912000000⟩)
  | .residual .second => (⟨527738777780046912000000, 0⟩, ⟨527739077566817712000000, 0⟩)
  | .score .third => (⟨0, 128928027305233358637602⟩, ⟨0, 128927954066546639334552⟩)
  | .residual .third => (⟨128927954066546639334552, 0⟩, ⟨128928027305233358637602, 0⟩)
  | .score .fourth => (⟨527739048979141048968552, 0⟩, ⟨527739348766065906059102, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨297510668996621808122928, 0⟩, ⟨297510838000239681770628, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0298_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0298 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0298_first hr
  · exact w150D6Samples0298_second hr
  · exact w150D6Samples0298_third hr
  · exact w150D6Samples0298_fourth hr
  · exact w150D6Samples0298_fifth hr

theorem w150D6Charge0298_checked :
    blockCheck w150D6Packet0298 w150D6Samples0298 MeshSide.shared 20000000 w150D6Charge0298 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0298_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0298 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0298 b :=
  blockPrices_sound w150D6Charge0298_checked w150D6Charge0298_columns hb

theorem w150D6Charge0298_peak :
    packetPeaks w150D6Packet0298 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0298_checked w150D6Charge0298_columns (by decide)

def w150D6Charge0299 : Component → Lanes × Lanes
  | .rough => (⟨787482105557900000000, 0⟩, ⟨787482177657640000000, 0⟩)
  | .score .first => (⟨0, 5029884260196334062324⟩, ⟨0, 5029883799842265655732⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7559828905513344000000⟩, ⟨0, 7559828213355840000000⟩)
  | .residual .second => (⟨7559828213355840000000, 0⟩, ⟨7559828905513344000000, 0⟩)
  | .score .third => (⟨0, 1809740808233665883070⟩, ⟨0, 1809740641937451663890⟩)
  | .residual .third => (⟨1809740641937451663890, 0⟩, ⟨1809740808233665883070, 0⟩)
  | .score .fourth => (⟨4418851125205567379310, 0⟩, ⟨4418851531165337074538, 0⟩)
  | .residual .fourth => (⟨3140977088150272620690, 0⟩, ⟨3140977374348006925462, 0⟩)
  | .score .fifth => (⟨3671850229354003651840, 0⟩, ⟨3671850566095811751026, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0299_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0299 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0299_first hr
  · exact w150D6Samples0299_second hr
  · exact w150D6Samples0299_third hr
  · exact w150D6Samples0299_fourth hr
  · exact w150D6Samples0299_fifth hr

theorem w150D6Charge0299_checked :
    blockCheck w150D6Packet0299 w150D6Samples0299 MeshSide.shared 20000000 w150D6Charge0299 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0299_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0299 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0299 b :=
  blockPrices_sound w150D6Charge0299_checked w150D6Charge0299_columns hb

theorem w150D6Charge0299_peak :
    packetPeaks w150D6Packet0299 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0299_checked w150D6Charge0299_columns (by decide)

def w150D6Charge0300 : Component → Lanes × Lanes
  | .rough => (⟨3269648343600000000, 0⟩, ⟨3269648355380000000, 0⟩)
  | .score .first => (⟨0, 22510283844697571296⟩, ⟨0, 22510283763596757120⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 31388624211648000000⟩, ⟨0, 31388624098560000000⟩)
  | .residual .second => (⟨31388624098560000000, 0⟩, ⟨31388624211648000000, 0⟩)
  | .score .third => (⟨0, 7495054160817838560⟩, ⟨0, 7495054133814403200⟩)
  | .residual .third => (⟨7495054133814403200, 0⟩, ⟨7495054160817838560, 0⟩)
  | .score .fourth => (⟨11443781300298871320, 0⟩, ⟨11443781341528914906, 0⟩)
  | .residual .fourth => (⟨19944842798261128680, 0⟩, ⟨19944842870119085094, 0⟩)
  | .score .fifth => (⟨15039535214674173240, 0⟩, ⟨15039535268859121042, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0300_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0300 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0300_first hr
  · exact w150D6Samples0300_second hr
  · exact w150D6Samples0300_third hr
  · exact w150D6Samples0300_fourth hr
  · exact w150D6Samples0300_fifth hr

theorem w150D6Charge0300_checked :
    blockCheck w150D6Packet0300 w150D6Samples0300 MeshSide.shared 20000000 w150D6Charge0300 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0300_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0300 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0300 b :=
  blockPrices_sound w150D6Charge0300_checked w150D6Charge0300_columns hb

theorem w150D6Charge0300_peak :
    packetPeaks w150D6Packet0300 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0300_checked w150D6Charge0300_columns (by decide)

def w150D6Charge0301 : Component → Lanes × Lanes
  | .rough => (⟨572976299382062140000000, 0⟩, ⟨572976589996249520000000, 0⟩)
  | .score .first => (⟨0, 2968461933572934612603720⟩, ⟨0, 2968460427966653910265290⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4125431447972996544000000⟩, ⟨0, 4125429355550847408000000⟩)
  | .residual .second => (⟨4125429355550847408000000, 0⟩, ⟨4125431447972996544000000, 0⟩)
  | .score .third => (⟨0, 1007853617402035985565224⟩, ⟨0, 1007853106217870466336418⟩)
  | .residual .third => (⟨1007853106217870466336418, 0⟩, ⟨1007853617402035985565224, 0⟩)
  | .score .fourth => (⟨4125431475563155121629918, 0⟩, ⟨4125433567986379530123224, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨2325694641260147652107652, 0⟩, ⟨2325695820854938907443536, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0301_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0301 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0301_first hr
  · exact w150D6Samples0301_second hr
  · exact w150D6Samples0301_third hr
  · exact w150D6Samples0301_fourth hr
  · exact w150D6Samples0301_fifth hr

theorem w150D6Charge0301_checked :
    blockCheck w150D6Packet0301 w150D6Samples0301 MeshSide.shared 20000000 w150D6Charge0301 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0301_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0301 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0301 b :=
  blockPrices_sound w150D6Charge0301_checked w150D6Charge0301_columns hb

theorem w150D6Charge0301_peak :
    packetPeaks w150D6Packet0301 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0301_checked w150D6Charge0301_columns (by decide)

def w150D6Charge0302 : Component → Lanes × Lanes
  | .rough => (⟨36675219682564040000000, 0⟩, ⟨36675223248534240000000, 0⟩)
  | .score .first => (⟨0, 190006024712590104434640⟩, ⟨0, 190006006238106190484940⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 264061607389446528000000⟩, ⟨0, 264061581714461088000000⟩)
  | .residual .second => (⟨264061581714461088000000, 0⟩, ⟨264061607389446528000000, 0⟩)
  | .score .third => (⟨0, 64510936511916534380688⟩, ⟨0, 64510930239450907745948⟩)
  | .residual .third => (⟨64510930239450907745948, 0⟩, ⟨64510936511916534380688, 0⟩)
  | .score .fourth => (⟨264061717412773913486948, 0⟩, ⟨264061743087772547576688, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨148863682450332390054072, 0⟩, ⟨148863696924504871494432, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0302_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0302 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0302_first hr
  · exact w150D6Samples0302_second hr
  · exact w150D6Samples0302_third hr
  · exact w150D6Samples0302_fourth hr
  · exact w150D6Samples0302_fifth hr

theorem w150D6Charge0302_checked :
    blockCheck w150D6Packet0302 w150D6Samples0302 MeshSide.shared 20000000 w150D6Charge0302 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0302_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0302 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0302 b :=
  blockPrices_sound w150D6Charge0302_checked w150D6Charge0302_columns hb

theorem w150D6Charge0302_peak :
    packetPeaks w150D6Packet0302 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0302_checked w150D6Charge0302_columns (by decide)

def w150D6Charge0303 : Component → Lanes × Lanes
  | .rough => (⟨11162475462299980000000, 0⟩, ⟨11162484892109620000000, 0⟩)
  | .score .first => (⟨0, 100290683895097444833438⟩, ⟨0, 100290599171842100077602⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 133949818705315440000000⟩, ⟨0, 133949705547599760000000⟩)
  | .residual .second => (⟨133949705547599760000000, 0⟩, ⟨133949818705315440000000, 0⟩)
  | .score .third => (⟨0, 50832294104666774357582⟩, ⟨0, 50832251162717772452978⟩)
  | .residual .third => (⟨50832251162717772452978, 0⟩, ⟨50832294104666774357582, 0⟩)
  | .score .fourth => (⟨54324106783062368266560, 0⟩, ⟨54324152674852908584640, 0⟩)
  | .residual .fourth => (⟨79625598764537391733440, 0⟩, ⟨79625666030462531415360, 0⟩)
  | .score .fifth => (⟨56993925339184352883000, 0⟩, ⟨56993973486377903277000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0303_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0303 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0303_first hr
  · exact w150D6Samples0303_second hr
  · exact w150D6Samples0303_third hr
  · exact w150D6Samples0303_fourth hr
  · exact w150D6Samples0303_fifth hr

theorem w150D6Charge0303_checked :
    blockCheck w150D6Packet0303 w150D6Samples0303 MeshSide.shared 20000000 w150D6Charge0303 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0303_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0303 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0303 b :=
  blockPrices_sound w150D6Charge0303_checked w150D6Charge0303_columns hb

theorem w150D6Charge0303_peak :
    packetPeaks w150D6Packet0303 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0303_checked w150D6Charge0303_columns (by decide)

def w150D6Charge0304 : Component → Lanes × Lanes
  | .rough => (⟨7871822672673580000000, 0⟩, ⟨7871827170895760000000, 0⟩)
  | .score .first => (⟨0, 70725375048990746121624⟩, ⟨0, 70725334634174233072242⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 94461926050749120000000⟩, ⟨0, 94461872072082960000000⟩)
  | .residual .second => (⟨94461872072082960000000, 0⟩, ⟨94461926050749120000000, 0⟩)
  | .score .third => (⟨0, 35847128821193544661336⟩, ⟨0, 35847108336959522223938⟩)
  | .residual .third => (⟨35847108336959522223938, 0⟩, ⟨35847128821193544661336, 0⟩)
  | .score .fourth => (⟨38309578990065676925760, 0⟩, ⟨38309600881437610110720, 0⟩)
  | .residual .fourth => (⟨56152293082017283074240, 0⟩, ⟨56152325169311509889280, 0⟩)
  | .score .fifth => (⟨40192345793270398443000, 0⟩, ⟨40192368760518116196000, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0304_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0304 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0304_first hr
  · exact w150D6Samples0304_second hr
  · exact w150D6Samples0304_third hr
  · exact w150D6Samples0304_fourth hr
  · exact w150D6Samples0304_fifth hr

theorem w150D6Charge0304_checked :
    blockCheck w150D6Packet0304 w150D6Samples0304 MeshSide.shared 20000000 w150D6Charge0304 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0304_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0304 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0304 b :=
  blockPrices_sound w150D6Charge0304_checked w150D6Charge0304_columns hb

theorem w150D6Charge0304_peak :
    packetPeaks w150D6Packet0304 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0304_checked w150D6Charge0304_columns (by decide)

def w150D6ChargePage019 : Component → Lanes × Lanes
  | .rough => (⟨935354512804375920000000, 0⟩, ⟨935354941079697620000000, 0⟩)
  | .score .first => (⟨0, 5578179833932809744138268⟩, ⟨0, 5578177335655045629238052⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 7749146130328746432000000⟩, ⟨0, 7749142665347642976000000⟩)
  | .residual .second => (⟨7749142665347642976000000, 0⟩, ⟨7749146130328746432000000, 0⟩)
  | .score .third => (⟨0, 2249283679647523102609376⟩, ⟨0, 2249282698844288702855378⟩)
  | .residual .third => (⟨2249282698844288702855378, 0⟩, ⟨2249283679647523102609376, 0⟩)
  | .score .fourth => (⟨6197157639913306013791912, 0⟩, ⟨6197160517739900988456072, 0⟩)
  | .residual .fourth => (⟨1551987552344051638293506, 0⟩, ⟨1551988139499802643302942, 0⟩)
  | .score .fifth => (⟨4051855425822447805577930, 0⟩, ⟨4051857259617272920706318, 0⟩)
  | .residual .fifth => (⟨80608225136743458, 0⟩, ⟨80608232096692762, 0⟩)

theorem w150D6ChargePage019_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page019.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage019 b := by
  have h1 := w150D6Charge0289_price hb
  have h2 := w150D6Charge0290_price hb
  have h3 := w150D6Charge0291_price hb
  have h4 := w150D6Charge0292_price hb
  have h5 := w150D6Charge0293_price hb
  have h6 := w150D6Charge0294_price hb
  have h7 := w150D6Charge0295_price hb
  have h8 := w150D6Charge0296_price hb
  have h9 := w150D6Charge0297_price hb
  have h10 := w150D6Charge0298_price hb
  have h11 := w150D6Charge0299_price hb
  have h12 := w150D6Charge0300_price hb
  have h13 := w150D6Charge0301_price hb
  have h14 := w150D6Charge0302_price hb
  have h15 := w150D6Charge0303_price hb
  have h16 := w150D6Charge0304_price hb
  simp only [w150D6Page019, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage019_peak :
    packetPeaks (w150D6Page019.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page019, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0289_peak, w150D6Charge0290_peak, w150D6Charge0291_peak, w150D6Charge0292_peak, w150D6Charge0293_peak, w150D6Charge0294_peak, w150D6Charge0295_peak, w150D6Charge0296_peak, w150D6Charge0297_peak, w150D6Charge0298_peak, w150D6Charge0299_peak, w150D6Charge0300_peak, w150D6Charge0301_peak, w150D6Charge0302_peak, w150D6Charge0303_peak, w150D6Charge0304_peak]


end Goldbach.DS7.Finite
