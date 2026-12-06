import Goldbach.DoubleSieve7Data150DegreeD6Page034
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD6Part0122
import Goldbach.DoubleSieve7Data150SamplesD6Part0123
import Goldbach.DoubleSieve7Data150SamplesD6Part0124
import Goldbach.DoubleSieve7Data150SamplesD6Part0125

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D6Charge0529 : Component → Lanes × Lanes
  | .rough => (⟨22987802731960000000, 0⟩, ⟨22987803163580000000, 0⟩)
  | .score .first => (⟨0, 221567150011737002848⟩, ⟨0, 221567145851582480576⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 275853637962960000000⟩, ⟨0, 275853632783520000000⟩)
  | .residual .second => (⟨275853632783520000000, 0⟩, ⟨275853637962960000000, 0⟩)
  | .score .third => (⟨0, 166964031233751716368⟩, ⟨0, 166964029108555989156⟩)
  | .residual .third => (⟨166964029108555989156, 0⟩, ⟨166964031233751716368, 0⟩)
  | .score .fourth => (⟨43199606988386200800, 71031629202614651988⟩, ⟨43199607136765382400, 71031627595011175716⟩)
  | .residual .fourth => (⟨303685653390144974916, 0⟩, ⟨303685660028809269588, 0⟩)
  | .score .fifth => (⟨187168079154360130608, 0⟩, ⟨187168081567427298534, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0529_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0529 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0529_first hr
  · exact w150D6Samples0529_second hr
  · exact w150D6Samples0529_third hr
  · exact w150D6Samples0529_fourth hr
  · exact w150D6Samples0529_fifth hr

theorem w150D6Charge0529_checked :
    blockCheck w150D6Packet0529 w150D6Samples0529 MeshSide.shared 20000000 w150D6Charge0529 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0529_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0529 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0529 b :=
  blockPrices_sound w150D6Charge0529_checked w150D6Charge0529_columns hb

theorem w150D6Charge0529_peak :
    packetPeaks w150D6Packet0529 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0529_checked w150D6Charge0529_columns (by decide)

def w150D6Charge0530 : Component → Lanes × Lanes
  | .rough => (⟨3490728118373840000000, 0⟩, ⟨3490728399973740000000, 0⟩)
  | .score .first => (⟨0, 32812861620812435889708⟩, ⟨0, 32812858973772193170128⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 41888740799684880000000⟩, ⟨0, 41888737420486080000000⟩)
  | .residual .second => (⟨41888737420486080000000, 0⟩, ⟨41888740799684880000000, 0⟩)
  | .score .third => (⟨0, 42707734798741038884052⟩, ⟨0, 42707731353473326666032⟩)
  | .residual .third => (⟨42707731353473326666032, 0⟩, ⟨42707734798741038884052, 0⟩)
  | .score .fourth => (⟨37816234430792512541464, 0⟩, ⟨37816237481459156567754, 0⟩)
  | .residual .fourth => (⟨4072502989693567458536, 0⟩, ⟨4072503318225723432246, 0⟩)
  | .score .fifth => (⟨45665058063573428370064, 0⟩, ⟨45665061747411111548604, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0530_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0530 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0530_first hr
  · exact w150D6Samples0530_second hr
  · exact w150D6Samples0530_third hr
  · exact w150D6Samples0530_fourth hr
  · exact w150D6Samples0530_fifth hr

theorem w150D6Charge0530_checked :
    blockCheck w150D6Packet0530 w150D6Samples0530 MeshSide.shared 20000000 w150D6Charge0530 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0530_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0530 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0530 b :=
  blockPrices_sound w150D6Charge0530_checked w150D6Charge0530_columns hb

theorem w150D6Charge0530_peak :
    packetPeaks w150D6Packet0530 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0530_checked w150D6Charge0530_columns (by decide)

def w150D6Charge0531 : Component → Lanes × Lanes
  | .rough => (⟨170728137303183380000000, 0⟩, ⟨170728185670823040000000, 0⟩)
  | .score .first => (⟨0, 1604845662364116393456768⟩, ⟨0, 1604845207708100445370196⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 2048738228049876480000000⟩, ⟨0, 2048737647638200560000000⟩)
  | .residual .second => (⟨2048737647638200560000000, 0⟩, ⟨2048738228049876480000000, 0⟩)
  | .score .third => (⟨0, 901576895666380599903744⟩, ⟨0, 901576640247825989062768⟩)
  | .residual .third => (⟨901576640247825989062768, 0⟩, ⟨901576895666380599903744, 0⟩)
  | .score .fourth => (⟨665840384249336934096844, 0⟩, ⟨665840572883315405127552, 0⟩)
  | .residual .fourth => (⟨1382897263388863625903156, 0⟩, ⟨1382897655166561074872448, 0⟩)
  | .score .fifth => (⟨935978428205672361406120, 0⟩, ⟨935978693370325710792960, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0531_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0531 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0531_first hr
  · exact w150D6Samples0531_second hr
  · exact w150D6Samples0531_third hr
  · exact w150D6Samples0531_fourth hr
  · exact w150D6Samples0531_fifth hr

theorem w150D6Charge0531_checked :
    blockCheck w150D6Packet0531 w150D6Samples0531 MeshSide.shared 20000000 w150D6Charge0531 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0531_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0531 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0531 b :=
  blockPrices_sound w150D6Charge0531_checked w150D6Charge0531_columns hb

theorem w150D6Charge0531_peak :
    packetPeaks w150D6Packet0531 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0531_checked w150D6Charge0531_columns (by decide)

def w150D6Charge0532 : Component → Lanes × Lanes
  | .rough => (⟨304086384626140000000, 0⟩, ⟨304086408190600000000, 0⟩)
  | .score .first => (⟨0, 2858413514154554400520⟩, ⟨0, 2858413292648531429788⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3649036898287200000000⟩, ⟨0, 3649036615513680000000⟩)
  | .residual .second => (⟨3649036615513680000000, 0⟩, ⟨3649036898287200000000, 0⟩)
  | .score .third => (⟨0, 5870680668558666297624⟩, ⟨0, 5870680216191582470236⟩)
  | .residual .third => (⟨5870680216191582470236, 0⟩, ⟨5870680668558666297624, 0⟩)
  | .score .fourth => (⟨5438226136929277448870, 0⟩, ⟨5438226555791922088556, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨6327965082961093015076, 0⟩, ⟨6327965570525991076232, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0532_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0532 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0532_first hr
  · exact w150D6Samples0532_second hr
  · exact w150D6Samples0532_third hr
  · exact w150D6Samples0532_fourth hr
  · exact w150D6Samples0532_fifth hr

theorem w150D6Charge0532_checked :
    blockCheck w150D6Packet0532 w150D6Samples0532 MeshSide.shared 20000000 w150D6Charge0532 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0532_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0532 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0532 b :=
  blockPrices_sound w150D6Charge0532_checked w150D6Charge0532_columns hb

theorem w150D6Charge0532_peak :
    packetPeaks w150D6Packet0532 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0532_checked w150D6Charge0532_columns (by decide)

def w150D6Charge0533 : Component → Lanes × Lanes
  | .rough => (⟨535529027301280000000, 0⟩, ⟨535529323706980000000, 0⟩)
  | .score .first => (⟨0, 1528320521119961985094⟩, ⟨0, 1528319675222466118384⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 3106070077500484000000⟩, ⟨0, 3106068358347424000000⟩)
  | .residual .second => (⟨3106068358347424000000, 0⟩, ⟨3106070077500484000000, 0⟩)
  | .score .third => (⟨963949625050070223728, 0⟩, ⟨963950158578877835798, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 249911238812679071458⟩, ⟨0, 249911100491372657488⟩)
  | .residual .fourth => (⟨3355979458838796657488, 0⟩, ⟨3355981316313163071458, 0⟩)
  | .score .fifth => (⟨2904212205380293481520, 0⟩, ⟨2904213812809597589070, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0533_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0533 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0533_first hr
  · exact w150D6Samples0533_second hr
  · exact w150D6Samples0533_third hr
  · exact w150D6Samples0533_fourth hr
  · exact w150D6Samples0533_fifth hr

theorem w150D6Charge0533_checked :
    blockCheck w150D6Packet0533 w150D6Samples0533 MeshSide.shared 20000000 w150D6Charge0533 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0533_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0533 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0533 b :=
  blockPrices_sound w150D6Charge0533_checked w150D6Charge0533_columns hb

theorem w150D6Charge0533_peak :
    packetPeaks w150D6Packet0533 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0533_checked w150D6Charge0533_columns (by decide)

def w150D6Charge0534 : Component → Lanes × Lanes
  | .rough => (⟨102606816607320000000, 0⟩, ⟨102606842155980000000, 0⟩)
  | .score .first => (⟨0, 306242381932159949610⟩, ⟨0, 306242305679131114740⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 595119684504684000000⟩, ⟨0, 595119536322456000000⟩)
  | .residual .second => (⟨595119536322456000000, 0⟩, ⟨595119684504684000000, 0⟩)
  | .score .third => (⟨168116826135934723044, 0⟩, ⟨168116867996307876066, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 184691854149974298090⟩, ⟨0, 184691808162501267060⟩)
  | .residual .fourth => (⟨779811344484957267060, 0⟩, ⟨779811538654658298090, 0⟩)
  | .score .fifth => (⟨575163280043456814900, 0⟩, ⟨575163423256662059850, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0534_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0534 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0534_first hr
  · exact w150D6Samples0534_second hr
  · exact w150D6Samples0534_third hr
  · exact w150D6Samples0534_fourth hr
  · exact w150D6Samples0534_fifth hr

theorem w150D6Charge0534_checked :
    blockCheck w150D6Packet0534 w150D6Samples0534 MeshSide.shared 20000000 w150D6Charge0534 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0534_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0534 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0534 b :=
  blockPrices_sound w150D6Charge0534_checked w150D6Charge0534_columns hb

theorem w150D6Charge0534_peak :
    packetPeaks w150D6Packet0534 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0534_checked w150D6Charge0534_columns (by decide)

def w150D6Charge0535 : Component → Lanes × Lanes
  | .rough => (⟨1799623199420000000, 0⟩, ⟨1799624076480000000, 0⟩)
  | .score .first => (⟨0, 5606528512113727776⟩, ⟨0, 5606525779730914554⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10437819643584000000⟩, ⟨0, 10437814556636000000⟩)
  | .residual .second => (⟨10437814556636000000, 0⟩, ⟨10437819643584000000, 0⟩)
  | .score .third => (⟨2657896436327947386, 0⟩, ⟨2657897731673911584, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 5638814127970594272⟩, ⟨0, 5638811379853149238⟩)
  | .residual .fourth => (⟨16076625936489149238, 0⟩, ⟨16076633771554594272, 0⟩)
  | .score .fifth => (⟨10416117399532192770, 0⟩, ⟨10416122475905918880, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0535_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0535 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0535_first hr
  · exact w150D6Samples0535_second hr
  · exact w150D6Samples0535_third hr
  · exact w150D6Samples0535_fourth hr
  · exact w150D6Samples0535_fifth hr

theorem w150D6Charge0535_checked :
    blockCheck w150D6Packet0535 w150D6Samples0535 MeshSide.shared 20000000 w150D6Charge0535 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0535_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0535 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0535 b :=
  blockPrices_sound w150D6Charge0535_checked w150D6Charge0535_columns hb

theorem w150D6Charge0535_peak :
    packetPeaks w150D6Packet0535 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0535_checked w150D6Charge0535_columns (by decide)

def w150D6Charge0536 : Component → Lanes × Lanes
  | .rough => (⟨28018271441973260000000, 0⟩, ⟨28018302994075080000000, 0⟩)
  | .score .first => (⟨0, 263372165821178327115336⟩, ⟨0, 263371869231288700287692⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 336219635928900960000000⟩, ⟨0, 336219257303679120000000⟩)
  | .residual .second => (⟨336219257303679120000000, 0⟩, ⟨336219635928900960000000, 0⟩)
  | .score .third => (⟨0, 138259672716962172454584⟩, ⟨0, 138259517019335799866548⟩)
  | .residual .third => (⟨138259517019335799866548, 0⟩, ⟨138259672716962172454584, 0⟩)
  | .score .fourth => (⟨149430934190407936120488, 0⟩, ⟨149431102468456794277104, 0⟩)
  | .residual .fourth => (⟨186788323113271183879512, 0⟩, ⟨186788533460444165722896, 0⟩)
  | .score .fifth => (⟨170103722652290527282112, 0⟩, ⟨170103914210502396333696, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0536_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0536 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0536_first hr
  · exact w150D6Samples0536_second hr
  · exact w150D6Samples0536_third hr
  · exact w150D6Samples0536_fourth hr
  · exact w150D6Samples0536_fifth hr

theorem w150D6Charge0536_checked :
    blockCheck w150D6Packet0536 w150D6Samples0536 MeshSide.shared 20000000 w150D6Charge0536 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0536_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0536 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0536 b :=
  blockPrices_sound w150D6Charge0536_checked w150D6Charge0536_columns hb

theorem w150D6Charge0536_peak :
    packetPeaks w150D6Packet0536 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0536_checked w150D6Charge0536_columns (by decide)

def w150D6Charge0537 : Component → Lanes × Lanes
  | .rough => (⟨1735567134835320000000, 0⟩, ⟨1735568397093080000000, 0⟩)
  | .score .first => (⟨0, 4953052390714605485924⟩, ⟨0, 4953048788419918432596⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 10066296703139864000000⟩, ⟨0, 10066289382044856000000⟩)
  | .residual .second => (⟨10066289382044856000000, 0⟩, ⟨10066296703139864000000, 0⟩)
  | .score .third => (⟨2823626626769003528484, 0⟩, ⟨2823628680359757492596, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 3355422804458330460932⟩, ⟨0, 3355420364100186061428⟩)
  | .residual .fourth => (⟨13421709746145042061428, 0⟩, ⟨13421719507598194460932, 0⟩)
  | .score .fifth => (⟨9771606917551026566604, 0⟩, ⟨9771614024326910818876, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0537_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0537 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0537_first hr
  · exact w150D6Samples0537_second hr
  · exact w150D6Samples0537_third hr
  · exact w150D6Samples0537_fourth hr
  · exact w150D6Samples0537_fifth hr

theorem w150D6Charge0537_checked :
    blockCheck w150D6Packet0537 w150D6Samples0537 MeshSide.shared 20000000 w150D6Charge0537 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0537_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0537 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0537 b :=
  blockPrices_sound w150D6Charge0537_checked w150D6Charge0537_columns hb

theorem w150D6Charge0537_peak :
    packetPeaks w150D6Packet0537 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0537_checked w150D6Charge0537_columns (by decide)

def w150D6Charge0538 : Component → Lanes × Lanes
  | .rough => (⟨122971144962620000000, 0⟩, ⟨122971156384240000000, 0⟩)
  | .score .first => (⟨0, 367022111281952196680⟩, ⟨0, 367022077192762423090⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 713232707028592000000⟩, ⟨0, 713232640783196000000⟩)
  | .residual .second => (⟨713232640783196000000, 0⟩, ⟨713232707028592000000, 0⟩)
  | .score .third => (⟨196280331546513431690, 0⟩, ⟨196280349777126483880, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 356615689470051525104⟩, ⟨0, 356615656347415201852⟩)
  | .residual .fourth => (⟨1069848297130611201852, 0⟩, ⟨1069848396498643525104, 0⟩)
  | .score .fifth => (⟨705141815785952898410, 0⟩, ⟨705141881279869121320, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0538_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0538 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0538_first hr
  · exact w150D6Samples0538_second hr
  · exact w150D6Samples0538_third hr
  · exact w150D6Samples0538_fourth hr
  · exact w150D6Samples0538_fifth hr

theorem w150D6Charge0538_checked :
    blockCheck w150D6Packet0538 w150D6Samples0538 MeshSide.shared 20000000 w150D6Charge0538 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0538_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0538 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0538 b :=
  blockPrices_sound w150D6Charge0538_checked w150D6Charge0538_columns hb

theorem w150D6Charge0538_peak :
    packetPeaks w150D6Packet0538 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0538_checked w150D6Charge0538_columns (by decide)

def w150D6Charge0539 : Component → Lanes × Lanes
  | .rough => (⟨1082788661880000000, 0⟩, ⟨1082788706420000000, 0⟩)
  | .score .first => (⟨0, 3373307700468485454⟩, ⟨0, 3373307561709072756⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 6280174497236000000⟩, ⟨0, 6280174238904000000⟩)
  | .residual .second => (⟨6280174238904000000, 0⟩, ⟨6280174497236000000, 0⟩)
  | .score .third => (⟨1694976040370312964, 0⟩, ⟨1694976110092351526, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 4186777187191275546⟩, ⟨0, 4186777014970181244⟩)
  | .residual .fourth => (⟨10466951253874181244, 0⟩, ⟨10466951684427275546, 0⟩)
  | .score .fifth => (⟨6321538173413076444, 0⟩, ⟨6321538433446562346, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0539_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0539 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0539_first hr
  · exact w150D6Samples0539_second hr
  · exact w150D6Samples0539_third hr
  · exact w150D6Samples0539_fourth hr
  · exact w150D6Samples0539_fifth hr

theorem w150D6Charge0539_checked :
    blockCheck w150D6Packet0539 w150D6Samples0539 MeshSide.shared 20000000 w150D6Charge0539 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0539_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0539 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0539 b :=
  blockPrices_sound w150D6Charge0539_checked w150D6Charge0539_columns hb

theorem w150D6Charge0539_peak :
    packetPeaks w150D6Packet0539 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0539_checked w150D6Charge0539_columns (by decide)

def w150D6Charge0540 : Component → Lanes × Lanes
  | .rough => (⟨3699683760419680000000, 0⟩, ⟨3699684101851820000000, 0⟩)
  | .score .first => (⟨0, 34777046096080335777644⟩, ⟨0, 34777042886616785762656⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 44396209222221840000000⟩, ⟨0, 44396205125036160000000⟩)
  | .residual .second => (⟨44396205125036160000000, 0⟩, ⟨44396209222221840000000, 0⟩)
  | .score .third => (⟨0, 18896866127913055828904⟩, ⟨0, 18896864383981070360896⟩)
  | .residual .third => (⟨18896864383981070360896, 0⟩, ⟨18896866127913055828904, 0⟩)
  | .score .fourth => (⟨17141884245230271165936, 0⟩, ⟨17141885827200677419614, 0⟩)
  | .residual .fourth => (⟨27254320879805888834064, 0⟩, ⟨27254323395021162580386, 0⟩)
  | .score .fifth => (⟨19948868351351278242992, 0⟩, ⟨19948870192369390290358, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0540_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0540 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0540_first hr
  · exact w150D6Samples0540_second hr
  · exact w150D6Samples0540_third hr
  · exact w150D6Samples0540_fourth hr
  · exact w150D6Samples0540_fifth hr

theorem w150D6Charge0540_checked :
    blockCheck w150D6Packet0540 w150D6Samples0540 MeshSide.shared 20000000 w150D6Charge0540 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0540_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0540 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0540 b :=
  blockPrices_sound w150D6Charge0540_checked w150D6Charge0540_columns hb

theorem w150D6Charge0540_peak :
    packetPeaks w150D6Packet0540 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0540_checked w150D6Charge0540_columns (by decide)

def w150D6Charge0541 : Component → Lanes × Lanes
  | .rough => (⟨384131253513923160000000, 0⟩, ⟨384132251654247760000000, 0⟩)
  | .score .first => (⟨0, 3610844778905385891840592⟩, ⟨0, 3610835396382142462477272⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 4609587019850973120000000⟩, ⟨0, 4609575042167077920000000⟩)
  | .residual .second => (⟨4609575042167077920000000, 0⟩, ⟨4609587019850973120000000, 0⟩)
  | .score .third => (⟨0, 1962030880485070163035288⟩, ⟨0, 1962025782287427322816308⟩)
  | .residual .third => (⟨1962025782287427322816308, 0⟩, ⟨1962030880485070163035288, 0⟩)
  | .score .fourth => (⟨1767006070951567619538960, 0⟩, ⟨1767010662403049621486560, 0⟩)
  | .residual .fourth => (⟨2842568971215510300461040, 0⟩, ⟨2842576357447923498513440, 0⟩)
  | .score .fifth => (⟨2250794723525878245692088, 0⟩, ⟨2250800572071018472500368, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0541_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0541 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0541_first hr
  · exact w150D6Samples0541_second hr
  · exact w150D6Samples0541_third hr
  · exact w150D6Samples0541_fourth hr
  · exact w150D6Samples0541_fifth hr

theorem w150D6Charge0541_checked :
    blockCheck w150D6Packet0541 w150D6Samples0541 MeshSide.shared 20000000 w150D6Charge0541 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0541_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0541 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0541 b :=
  blockPrices_sound w150D6Charge0541_checked w150D6Charge0541_columns hb

theorem w150D6Charge0541_peak :
    packetPeaks w150D6Packet0541 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0541_checked w150D6Charge0541_columns (by decide)

def w150D6Charge0542 : Component → Lanes × Lanes
  | .rough => (⟨297250379309400000000, 0⟩, ⟨297250596107440000000, 0⟩)
  | .score .first => (⟨0, 848308702876396476232⟩, ⟨0, 848308084167244982820⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1724053457423152000000⟩, ⟨0, 1724052199994520000000⟩)
  | .residual .second => (⟨1724052199994520000000, 0⟩, ⟨1724053457423152000000, 0⟩)
  | .score .third => (⟨432155145406012576680, 0⟩, ⟨432155460596152005968, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 792666482691283225608⟩, ⟨0, 792665904564470120580⟩)
  | .residual .fourth => (⟨2516718104558990120580, 0⟩, ⟨2516719940114435225608, 0⟩)
  | .score .fifth => (⟨1615790044845484807200, 0⟩, ⟨1615791223313669062720, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0542_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0542 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0542_first hr
  · exact w150D6Samples0542_second hr
  · exact w150D6Samples0542_third hr
  · exact w150D6Samples0542_fourth hr
  · exact w150D6Samples0542_fifth hr

theorem w150D6Charge0542_checked :
    blockCheck w150D6Packet0542 w150D6Samples0542 MeshSide.shared 20000000 w150D6Charge0542 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0542_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0542 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0542 b :=
  blockPrices_sound w150D6Charge0542_checked w150D6Charge0542_columns hb

theorem w150D6Charge0542_peak :
    packetPeaks w150D6Packet0542 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0542_checked w150D6Charge0542_columns (by decide)

def w150D6Charge0543 : Component → Lanes × Lanes
  | .rough => (⟨8951887961720000000, 0⟩, ⟨8951888696060000000, 0⟩)
  | .score .first => (⟨0, 26722710662184750714⟩, ⟨0, 26722708469114959708⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 51920954437148000000⟩, ⟨0, 51920950177976000000⟩)
  | .residual .second => (⟨51920950177976000000, 0⟩, ⟨51920954437148000000, 0⟩)
  | .score .third => (⟨13913437653546520584, 0⟩, ⟨13913438795623001732, 0⟩)
  | .residual .third => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fourth => (⟨0, 29264481214085446842⟩, ⟨0, 29264478809077828404⟩)
  | .residual .fourth => (⟨81185428987053828404, 0⟩, ⟨81185435651233446842, 0⟩)
  | .score .fifth => (⟨48890260212440975416, 0⟩, ⟨48890264223186746208, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D6Charge0543_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0543 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0543_first hr
  · exact w150D6Samples0543_second hr
  · exact w150D6Samples0543_third hr
  · exact w150D6Samples0543_fourth hr
  · exact w150D6Samples0543_fifth hr

theorem w150D6Charge0543_checked :
    blockCheck w150D6Packet0543 w150D6Samples0543 MeshSide.shared 20000000 w150D6Charge0543 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0543_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0543 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0543 b :=
  blockPrices_sound w150D6Charge0543_checked w150D6Charge0543_columns hb

theorem w150D6Charge0543_peak :
    packetPeaks w150D6Packet0543 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0543_checked w150D6Charge0543_columns (by decide)

def w150D6Charge0544 : Component → Lanes × Lanes
  | .rough => (⟨1359850182631851040000000, 0⟩, ⟨1359855184569966420000000, 0⟩)
  | .score .first => (⟨0, 12782644446349459541858964⟩, ⟨0, 12782597428110166829774368⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 16318262214839597040000000⟩, ⟨0, 16318202191582212480000000⟩)
  | .residual .second => (⟨16318202191582212480000000, 0⟩, ⟨16318262214839597040000000, 0⟩)
  | .score .third => (⟨0, 7181086436060144934007206⟩, ⟨0, 7181060021960892667999642⟩)
  | .residual .third => (⟨7181060021960892667999642, 0⟩, ⟨7181086436060144934007206, 0⟩)
  | .score .fourth => (⟨6225860670283220965165386, 0⟩, ⟨6225883674139326822898848, 0⟩)
  | .residual .fourth => (⟨10092341521298991514834614, 0⟩, ⟨10092378540700270217101152, 0⟩)
  | .score .fifth => (⟨7195128675621701458651490, 0⟩, ⟨7195155092128082279373330, 0⟩)
  | .residual .fifth => (⟨6588832605879749300, 0⟩, ⟨6588857579211537900, 0⟩)

private theorem w150D6Charge0544_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D6Samples0544 := by
  intro row hr i hi
  cases i
  · exact w150D6Samples0544_first hr
  · exact w150D6Samples0544_second hr
  · exact w150D6Samples0544_third hr
  · exact w150D6Samples0544_fourth hr
  · exact w150D6Samples0544_fifth hr

theorem w150D6Charge0544_checked :
    blockCheck w150D6Packet0544 w150D6Samples0544 MeshSide.shared 20000000 w150D6Charge0544 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D6Charge0544_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D6Packet0544 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6Charge0544 b :=
  blockPrices_sound w150D6Charge0544_checked w150D6Charge0544_columns hb

theorem w150D6Charge0544_peak :
    packetPeaks w150D6Packet0544 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D6Charge0544_checked w150D6Charge0544_columns (by decide)

def w150D6ChargePage034 : Component → Lanes × Lanes
  | .rough => (⟨1953051089759921420000000, 0⟩, ⟨1953057172219218720000000, 0⟩)
  | .score .first => (⟨0, 18340415590475999060399864⟩, ⟨0, 18340358427203079608771324⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 23419290350805679224000000⟩, ⟨0, 23419217372541455488000000⟩)
  | .residual .second => (⟨23419217372541455488000000, 0⟩, ⟨23419290350805679224000000, 0⟩)
  | .score .third => (⟨4602394865037779264560, 10250596130555004382127770⟩, ⟨4602397829945610959150, 10250564201498236315231586⟩)
  | .residual .third => (⟨10250564201498236315231586, 0⟩, ⟨10250596130555004382127770, 0⟩)
  | .score .fourth => (⟨8868577604094473902278748, 5049429771314180549840⟩, ⟨8868605561365737165248388, 5049426528464857643010⟩)
  | .residual .fourth => (⟨14557478384496862040813132, 0⟩, ⟨14557523408868760961390008, 0⟩)
  | .score .fifth => (⟨10639772151761974353603814, 0⟩, ⟨10639804889661922027093352, 0⟩)
  | .residual .fifth => (⟨6588832605879749300, 0⟩, ⟨6588857579211537900, 0⟩)

theorem w150D6ChargePage034_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D6Page034.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D6ChargePage034 b := by
  have h1 := w150D6Charge0529_price hb
  have h2 := w150D6Charge0530_price hb
  have h3 := w150D6Charge0531_price hb
  have h4 := w150D6Charge0532_price hb
  have h5 := w150D6Charge0533_price hb
  have h6 := w150D6Charge0534_price hb
  have h7 := w150D6Charge0535_price hb
  have h8 := w150D6Charge0536_price hb
  have h9 := w150D6Charge0537_price hb
  have h10 := w150D6Charge0538_price hb
  have h11 := w150D6Charge0539_price hb
  have h12 := w150D6Charge0540_price hb
  have h13 := w150D6Charge0541_price hb
  have h14 := w150D6Charge0542_price hb
  have h15 := w150D6Charge0543_price hb
  have h16 := w150D6Charge0544_price hb
  simp only [w150D6Page034, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D6ChargePage034_peak :
    packetPeaks (w150D6Page034.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D6Page034, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D6Charge0529_peak, w150D6Charge0530_peak, w150D6Charge0531_peak, w150D6Charge0532_peak, w150D6Charge0533_peak, w150D6Charge0534_peak, w150D6Charge0535_peak, w150D6Charge0536_peak, w150D6Charge0537_peak, w150D6Charge0538_peak, w150D6Charge0539_peak, w150D6Charge0540_peak, w150D6Charge0541_peak, w150D6Charge0542_peak, w150D6Charge0543_peak, w150D6Charge0544_peak]


end Goldbach.DS7.Finite
