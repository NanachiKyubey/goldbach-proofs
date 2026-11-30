import GBLinnikShortQ0Scalar
import GBLinnikPolygonCasesAll
namespace GBLinnikShortQ0Targets
open GBLinnikPolygon.Batch GBLinnikShortQ0Scalar
def tilts : Array ℚ := #[133/100,36/25,159/100,54/25]
def tilt (i : Fin 4) : ℚ := tilts[i.val]!
theorem tilt_range (i : Fin 4) : 0<tilt i ∧ tilt i≤54/25 := by
  have h : ∀ k : Fin 4, 0<tilt k ∧ tilt k≤54/25 := by decide +kernel
  exact h i

def numerators : Array (Array ℕ) := #[#[3045736529452739220788121964240326560214151658,5833361252415180611733620297645120122638528150,11247906223737281436696274138914331534259630580,21742039630988131303872709206811354194727987270,42048886383181254627120754215502395825231393240,121935955622925347011873472116989206337506466444,235127242064084228052606060281882379616059700340,454497103584684270158148513176096163635827335916,878989970447417873642807800172806502270732062242,1700081357006274837844003031728064996059190212056,3288222274812885127070421331348370624253579753634,6359928976903038177022249720885047658932798062848,12301055453718082956600178323757532217545580938800,23792055621295770691268417488969797281718457959216,46017328776392326530468158056491727789581218624566],#[1841694796196590656141374936083084235614172608228,3901312390741616027659884528723310336628174130684,8334979966180395351064292219367121456328403311810,17857636628117200534164224614177423564066893562396,38280732092060585118365494297500613332292156628012,138072963020494300580353269114695822376295309728880,294854262541303201767046922928941847283885459656016,631661731255954521365999824988788987967148813703432,1354045323205819858170905877372871179151870811097048,2902809387456344984205842688706882720935058529131044,6223141485131277983796546989025077635023244856760650,13341363235601766446920415919991988559874332814746684,28601551127117217177709026829268246840126291583913582,61316646802022893671660224625400557762645140151172906,131451956469497265489601542862412865663117518834074332],#[13535909259076488995511908249676363688499948079983614,33029842733793943298971839767798165638393803391733030,81461268457180544198483906039271585092642852855484486,201516316320117840817154326020473804659577206387653182,498761717555651443603390465144293756033345990713559766,2505084947636994721347232303545048792147141840814576678,6170456277789559731006447597595897803682643509000047268,15260762330615600451599240751000499755807158715821901810,37769783345916813512539311332759255980658936598061856776,93486583971476276911193998716407140131164755271267919338,231397745782125253142983887489499136777141734687989998572,572753777280491116407304930387668476709579871327248292510,1417671273770631073860024210542802902783697948554537391770,3508993445737348410458166982803615415542086554923966271142,8685392342675193581809781945990656656709227133080325157896],#[15770643005238058793759416551451726534241095988854030669863823020928,67229893335585838355330278370673019897192645617807060471538983053546,291127539449275580847477033743330460014581833977674093745849168865474,1263648928285355283238042714840944997954374463255182148258808169311714,5486143759336958470477707117162311704744125796835271462145985069663762,154474942816793248889882489398780489482817865454827229529120429856905124,667505760662812770079769412390598092710968794649424442439594170212917546,2896595609631141245478119702555828288300772171572756863444637435623747814,12575194663676525131106041760565957823392270381994060588548633610222217002,54595132405049438983855447925077712219484229592391408071589503504087249586,237024751659692522996297459181918259061627495766198545324526311900504480644,1029040725789244924544066335484292047410177291827401802588424726854066568176,4467564320406308965178812393308292608813354807947812546291191385457361564202,19395852654299530867187694539436508070691457910952313725857586332266676844548,84206751358030481335710095924212642925788527613499330617691127550500445819036]]
def num (L : ℕ) (w : Fin 4) : ℕ := (numerators[w.val]!)[L-71]!
def moment (L : ℕ) (w : Fin 4) : ℚ := (num L w:ℚ)/2^89
def ScalarOK {i : Fin 104} (b : CertifiedCase i) (L j : ℕ) (q : Fin 4) : Prop :=
  let e := b.eps[j]! * probabilityWeightQ 0
  let x := tilt q * ((L-2:ℕ):ℚ) * (b.layers[j]!.hs 0).c
  0≤e ∧ 0≤x ∧ moment L q≤e*expLo x

instance {i : Fin 104} (b : CertifiedCase i) (L j : ℕ) (q : Fin 4) :
    Decidable (ScalarOK b L j q) := by unfold ScalarOK; infer_instance

def picks71_0 : Array (Fin 4) := #[0,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_0 : ∀ j : Fin 24, ScalarOK certified71_0 71 j.val (picks71_0[j.val]!) := by
  decide +kernel

def picks71_1 : Array (Fin 4) := #[0,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_1 : ∀ j : Fin 24, ScalarOK certified71_1 71 j.val (picks71_1[j.val]!) := by
  decide +kernel

def picks71_2 : Array (Fin 4) := #[1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_2 : ∀ j : Fin 24, ScalarOK certified71_2 71 j.val (picks71_2[j.val]!) := by
  decide +kernel

def picks71_3 : Array (Fin 4) := #[1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_3 : ∀ j : Fin 24, ScalarOK certified71_3 71 j.val (picks71_3[j.val]!) := by
  decide +kernel

def picks71_4 : Array (Fin 4) := #[1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_4 : ∀ j : Fin 24, ScalarOK certified71_4 71 j.val (picks71_4[j.val]!) := by
  decide +kernel

def picks71_5 : Array (Fin 4) := #[1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_5 : ∀ j : Fin 24, ScalarOK certified71_5 71 j.val (picks71_5[j.val]!) := by
  decide +kernel

def picks72_0 : Array (Fin 4) := #[0,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_0 : ∀ j : Fin 24, ScalarOK certified72_0 72 j.val (picks72_0[j.val]!) := by
  decide +kernel

def picks72_1 : Array (Fin 4) := #[0,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_1 : ∀ j : Fin 24, ScalarOK certified72_1 72 j.val (picks72_1[j.val]!) := by
  decide +kernel

def picks72_2 : Array (Fin 4) := #[0,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_2 : ∀ j : Fin 24, ScalarOK certified72_2 72 j.val (picks72_2[j.val]!) := by
  decide +kernel

def picks72_3 : Array (Fin 4) := #[1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_3 : ∀ j : Fin 24, ScalarOK certified72_3 72 j.val (picks72_3[j.val]!) := by
  decide +kernel

def picks73_0 : Array (Fin 4) := #[0,0,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_0 : ∀ j : Fin 24, ScalarOK certified73_0 73 j.val (picks73_0[j.val]!) := by
  decide +kernel

def picks73_1 : Array (Fin 4) := #[0,0,1,1,1,1,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_1 : ∀ j : Fin 24, ScalarOK certified73_1 73 j.val (picks73_1[j.val]!) := by
  decide +kernel

def picks73_2 : Array (Fin 4) := #[0,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_2 : ∀ j : Fin 24, ScalarOK certified73_2 73 j.val (picks73_2[j.val]!) := by
  decide +kernel

def picks73_3 : Array (Fin 4) := #[0,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_3 : ∀ j : Fin 24, ScalarOK certified73_3 73 j.val (picks73_3[j.val]!) := by
  decide +kernel

def picks74_0 : Array (Fin 4) := #[0,0,1,1,1,1,1,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_0 : ∀ j : Fin 24, ScalarOK certified74_0 74 j.val (picks74_0[j.val]!) := by
  decide +kernel

def picks74_1 : Array (Fin 4) := #[0,0,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_1 : ∀ j : Fin 24, ScalarOK certified74_1 74 j.val (picks74_1[j.val]!) := by
  decide +kernel

def picks74_2 : Array (Fin 4) := #[0,0,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_2 : ∀ j : Fin 24, ScalarOK certified74_2 74 j.val (picks74_2[j.val]!) := by
  decide +kernel

def picks74_3 : Array (Fin 4) := #[0,0,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_3 : ∀ j : Fin 24, ScalarOK certified74_3 74 j.val (picks74_3[j.val]!) := by
  decide +kernel

def picks75_0 : Array (Fin 4) := #[0,0,0,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar75_0 : ∀ j : Fin 24, ScalarOK certified75_0 75 j.val (picks75_0[j.val]!) := by
  decide +kernel

def picks75_1 : Array (Fin 4) := #[0,0,1,1,1,1,1,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar75_1 : ∀ j : Fin 24, ScalarOK certified75_1 75 j.val (picks75_1[j.val]!) := by
  decide +kernel

def picks76_0 : Array (Fin 4) := #[0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar76_0 : ∀ j : Fin 24, ScalarOK certified76_0 76 j.val (picks76_0[j.val]!) := by
  decide +kernel

def picks76_1 : Array (Fin 4) := #[0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar76_1 : ∀ j : Fin 24, ScalarOK certified76_1 76 j.val (picks76_1[j.val]!) := by
  decide +kernel

def picks77_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar77_0 : ∀ j : Fin 24, ScalarOK certified77_0 77 j.val (picks77_0[j.val]!) := by
  decide +kernel

def picks77_1 : Array (Fin 4) := #[0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar77_1 : ∀ j : Fin 24, ScalarOK certified77_1 77 j.val (picks77_1[j.val]!) := by
  decide +kernel

def picks78_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar78_0 : ∀ j : Fin 24, ScalarOK certified78_0 78 j.val (picks78_0[j.val]!) := by
  decide +kernel

def picks78_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar78_1 : ∀ j : Fin 24, ScalarOK certified78_1 78 j.val (picks78_1[j.val]!) := by
  decide +kernel

def picks79_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar79_0 : ∀ j : Fin 24, ScalarOK certified79_0 79 j.val (picks79_0[j.val]!) := by
  decide +kernel

def picks79_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar79_1 : ∀ j : Fin 24, ScalarOK certified79_1 79 j.val (picks79_1[j.val]!) := by
  decide +kernel

def picks80_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar80_0 : ∀ j : Fin 24, ScalarOK certified80_0 80 j.val (picks80_0[j.val]!) := by
  decide +kernel

def picks80_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar80_1 : ∀ j : Fin 24, ScalarOK certified80_1 80 j.val (picks80_1[j.val]!) := by
  decide +kernel

def picks81_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar81_0 : ∀ j : Fin 24, ScalarOK certified81_0 81 j.val (picks81_0[j.val]!) := by
  decide +kernel

def picks81_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar81_1 : ∀ j : Fin 24, ScalarOK certified81_1 81 j.val (picks81_1[j.val]!) := by
  decide +kernel

def picks82_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar82_0 : ∀ j : Fin 24, ScalarOK certified82_0 82 j.val (picks82_0[j.val]!) := by
  decide +kernel

def picks82_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar82_1 : ∀ j : Fin 24, ScalarOK certified82_1 82 j.val (picks82_1[j.val]!) := by
  decide +kernel

def picks83_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar83_0 : ∀ j : Fin 24, ScalarOK certified83_0 83 j.val (picks83_0[j.val]!) := by
  decide +kernel

def picks83_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar83_1 : ∀ j : Fin 24, ScalarOK certified83_1 83 j.val (picks83_1[j.val]!) := by
  decide +kernel

def picks84_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar84_0 : ∀ j : Fin 24, ScalarOK certified84_0 84 j.val (picks84_0[j.val]!) := by
  decide +kernel

def picks84_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar84_1 : ∀ j : Fin 24, ScalarOK certified84_1 84 j.val (picks84_1[j.val]!) := by
  decide +kernel

def picks85_0 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar85_0 : ∀ j : Fin 24, ScalarOK certified85_0 85 j.val (picks85_0[j.val]!) := by
  decide +kernel

def picks85_1 : Array (Fin 4) := #[0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar85_1 : ∀ j : Fin 24, ScalarOK certified85_1 85 j.val (picks85_1[j.val]!) := by
  decide +kernel

end GBLinnikShortQ0Targets
