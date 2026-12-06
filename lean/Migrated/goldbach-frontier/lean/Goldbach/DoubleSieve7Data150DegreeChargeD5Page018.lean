import Goldbach.DoubleSieve7Data150DegreeD5Page018
import Goldbach.DoubleSieve7FiniteCharges
import Goldbach.DoubleSieve7Data150SamplesD5Part0055
import Goldbach.DoubleSieve7Data150SamplesD5Part0056
import Goldbach.DoubleSieve7Data150SamplesD5Part0057

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D5Charge0273 : Component → Lanes × Lanes
  | .rough => (⟨2168148558756897900000000, 0⟩, ⟨2168149782248234720000000, 0⟩)
  | .score .first => (⟨1471604994552361770408808, 0⟩, ⟨1471605834503855531999912, 0⟩)
  | .residual .first => (⟨1471604994552361770408808, 0⟩, ⟨1471605834503855531999912, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 3041328627558305003643796⟩, ⟨0, 3041326891652963543580890⟩)
  | .residual .third => (⟨4512931886205325313989698, 0⟩, ⟨4512934462062160535643708, 0⟩)
  | .score .fourth => (⟨4897618612473138447381712, 560889228308911421674608⟩, ⟨4897621475232734716262384, 560889093337897649863392⟩)
  | .residual .fourth => (⟨560889093337897649863392, 0⟩, ⟨560889228308911421674608, 0⟩)
  | .score .fifth => (⟨4661848043051350877752588, 0⟩, ⟨4661850695836631947550338, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0273_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0273 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0273_first hr
  · exact w150D5Samples0273_second hr
  · exact w150D5Samples0273_third hr
  · exact w150D5Samples0273_fourth hr
  · exact w150D5Samples0273_fifth hr

theorem w150D5Charge0273_checked :
    blockCheck w150D5Packet0273 w150D5Samples0273 MeshSide.shared 20000000 w150D5Charge0273 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0273_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0273 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0273 b :=
  blockPrices_sound w150D5Charge0273_checked w150D5Charge0273_columns hb

theorem w150D5Charge0273_peak :
    packetPeaks w150D5Packet0273 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0273_checked w150D5Charge0273_columns (by decide)

def w150D5Charge0274 : Component → Lanes × Lanes
  | .rough => (⟨7801412132382680000000, 0⟩, ⟨7801413711901220000000, 0⟩)
  | .score .first => (⟨1788914919103731336208, 3967994214172392⟩, ⟨1788915014289648048728, 3967992372350712⟩)
  | .residual .first => (⟨1788914919103731336208, 0⟩, ⟨1788915014289648048728, 0⟩)
  | .score .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨0, 3697118295185360627686⟩, ⟨0, 3697118098465296890826⟩)
  | .residual .third => (⟨5486033017569028227034, 0⟩, ⟨5486033309475008676414, 0⟩)
  | .score .fourth => (⟨0, 86322914798604648946552⟩, ⟨0, 86322888287723751759312⟩)
  | .residual .fourth => (⟨86322888287723751759312, 0⟩, ⟨86322914798604648946552, 0⟩)
  | .score .fifth => (⟨8147828131261898043068, 0⟩, ⟨8147829374740261744108, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0274_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0274 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0274_first hr
  · exact w150D5Samples0274_second hr
  · exact w150D5Samples0274_third hr
  · exact w150D5Samples0274_fourth hr
  · exact w150D5Samples0274_fifth hr

theorem w150D5Charge0274_checked :
    blockCheck w150D5Packet0274 w150D5Samples0274 MeshSide.shared 20000000 w150D5Charge0274 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0274_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0274 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0274 b :=
  blockPrices_sound w150D5Charge0274_checked w150D5Charge0274_columns hb

theorem w150D5Charge0274_peak :
    packetPeaks w150D5Packet0274 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0274_checked w150D5Charge0274_columns (by decide)

def w150D5Charge0275 : Component → Lanes × Lanes
  | .rough => (⟨4415804055650740000000, 0⟩, ⟨4415805121442940000000, 0⟩)
  | .score .first => (⟨33041697546153001078628, 0⟩, ⟨33041705461978616095198, 0⟩)
  | .residual .first => (⟨33041697546153001078628, 0⟩, ⟨33041705461978616095198, 0⟩)
  | .score .second => (⟨29544737824007016000000, 0⟩, ⟨29544744896677972000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨24802942307780852723990, 0⟩, ⟨24802948232873540481618, 0⟩)
  | .residual .third => (⟨8238755238372148354638, 0⟩, ⟨8238757229105075613580, 0⟩)
  | .score .fourth => (⟨0, 15597095426639440281136⟩, ⟨0, 15597091724733937472384⟩)
  | .residual .fourth => (⟨15597091724733937472384, 0⟩, ⟨15597095426639440281136, 0⟩)
  | .score .fifth => (⟨14892822728692023109660, 0⟩, ⟨14892826327966226047678, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0275_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0275 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0275_first hr
  · exact w150D5Samples0275_second hr
  · exact w150D5Samples0275_third hr
  · exact w150D5Samples0275_fourth hr
  · exact w150D5Samples0275_fifth hr

theorem w150D5Charge0275_checked :
    blockCheck w150D5Packet0275 w150D5Samples0275 MeshSide.shared 20000000 w150D5Charge0275 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0275_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0275 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0275 b :=
  blockPrices_sound w150D5Charge0275_checked w150D5Charge0275_columns hb

theorem w150D5Charge0275_peak :
    packetPeaks w150D5Packet0275 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0275_checked w150D5Charge0275_columns (by decide)

def w150D5Charge0276 : Component → Lanes × Lanes
  | .rough => (⟨113239157699343860000000, 0⟩, ⟨113239196249871500000000, 0⟩)
  | .score .first => (⟨81400048477301996177848, 0⟩, ⟨81400075861438723447738, 0⟩)
  | .residual .first => (⟨81400048477301996177848, 0⟩, ⟨81400075861438723447738, 0⟩)
  | .score .second => (⟨2959833133238752000000, 0⟩, ⟨2959833818412780000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨2817247781129770395184, 161718803718790688932088⟩, ⟨2817248429815323714474, 161718748634877315353222⟩)
  | .residual .third => (⟨240301549331049541135886, 0⟩, ⟨240301631150414088665352, 0⟩)
  | .score .fourth => (⟨286449890936288301449866, 2458419456805685728620⟩, ⟨286449988467058794762904, 2458418900519015831008⟩)
  | .residual .fourth => (⟨2458418900519015831008, 0⟩, ⟨2458419456805685728620, 0⟩)
  | .score .fifth => (⟨437965933938990163038672, 0⟩, ⟨437966083109984520532468, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0276_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0276 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0276_first hr
  · exact w150D5Samples0276_second hr
  · exact w150D5Samples0276_third hr
  · exact w150D5Samples0276_fourth hr
  · exact w150D5Samples0276_fifth hr

theorem w150D5Charge0276_checked :
    blockCheck w150D5Packet0276 w150D5Samples0276 MeshSide.shared 20000000 w150D5Charge0276 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0276_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0276 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0276 b :=
  blockPrices_sound w150D5Charge0276_checked w150D5Charge0276_columns hb

theorem w150D5Charge0276_peak :
    packetPeaks w150D5Packet0276 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0276_checked w150D5Charge0276_columns (by decide)

def w150D5Charge0277 : Component → Lanes × Lanes
  | .rough => (⟨13089551498980940000000, 0⟩, ⟨13089554593100960000000, 0⟩)
  | .score .first => (⟨93750553888229516741634, 0⟩, ⟨93750576336683459705750, 0⟩)
  | .residual .first => (⟨93750553888229516741634, 0⟩, ⟨93750576336683459705750, 0⟩)
  | .score .second => (⟨83446203502285436000000, 0⟩, ⟨83446223510768452000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨69169903560209791555732, 0⟩, ⟨69169920209167147333914, 0⟩)
  | .residual .third => (⟨24580650328019725185902, 0⟩, ⟨24580656127516312371836, 0⟩)
  | .score .fourth => (⟨0, 55755868996473756048880⟩, ⟨0, 55755855508384049855570⟩)
  | .residual .fourth => (⟨55755855508384049855570, 0⟩, ⟨55755868996473756048880, 0⟩)
  | .score .fifth => (⟨40871346267740002573900, 0⟩, ⟨40871355902928395001016, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0277_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0277 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0277_first hr
  · exact w150D5Samples0277_second hr
  · exact w150D5Samples0277_third hr
  · exact w150D5Samples0277_fourth hr
  · exact w150D5Samples0277_fifth hr

theorem w150D5Charge0277_checked :
    blockCheck w150D5Packet0277 w150D5Samples0277 MeshSide.shared 20000000 w150D5Charge0277 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0277_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0277 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0277 b :=
  blockPrices_sound w150D5Charge0277_checked w150D5Charge0277_columns hb

theorem w150D5Charge0277_peak :
    packetPeaks w150D5Packet0277 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0277_checked w150D5Charge0277_columns (by decide)

def w150D5Charge0278 : Component → Lanes × Lanes
  | .rough => (⟨1139567989703158560000000, 0⟩, ⟨1139568338470138540000000, 0⟩)
  | .score .first => (⟨789816657686484879251844, 0⟩, ⟨789816899380498172349014, 0⟩)
  | .residual .first => (⟨789816657686484879251844, 0⟩, ⟨789816899380498172349014, 0⟩)
  | .score .second => (⟨873890233262104000000, 0⟩, ⟨873890470273844000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨718844980451835565620, 1630258810993173738219700⟩, ⟨718845175413048224070, 1630258312042435654933818⟩)
  | .residual .third => (⟨2419356124748468698620042, 0⟩, ⟨2419356865198258862344644, 0⟩)
  | .score .fourth => (⟨2292003292942691659412482, 460436820478641432920⟩, ⟨2292004102412267313527108, 460436695601513584720⟩)
  | .residual .fourth => (⟨460436695601513584720, 0⟩, ⟨460436820478641432920, 0⟩)
  | .score .fifth => (⟨3712601353147336023261414, 0⟩, ⟨3712602433159992314372226, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0278_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0278 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0278_first hr
  · exact w150D5Samples0278_second hr
  · exact w150D5Samples0278_third hr
  · exact w150D5Samples0278_fourth hr
  · exact w150D5Samples0278_fifth hr

theorem w150D5Charge0278_checked :
    blockCheck w150D5Packet0278 w150D5Samples0278 MeshSide.shared 20000000 w150D5Charge0278 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0278_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0278 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0278 b :=
  blockPrices_sound w150D5Charge0278_checked w150D5Charge0278_columns hb

theorem w150D5Charge0278_peak :
    packetPeaks w150D5Packet0278 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0278_checked w150D5Charge0278_columns (by decide)

def w150D5Charge0279 : Component → Lanes × Lanes
  | .rough => (⟨3047237863732257060000000, 0⟩, ⟨3047239025336850080000000, 0⟩)
  | .score .first => (⟨2123707362329542780485690, 0⟩, ⟨2123708169653763563318782, 0⟩)
  | .residual .first => (⟨2123707362329542780485690, 0⟩, ⟨2123708169653763563318782, 0⟩)
  | .score .second => (⟨13879660750095980000000, 0⟩, ⟨13879663842447412000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨11461181625665944427798, 4356739832005493408785548⟩, ⟨11461184172207357856086, 4356738170727044051372532⟩)
  | .residual .third => (⟨6468984351430920887430424, 0⟩, ⟨6468986817487049614248244, 0⟩)
  | .score .fourth => (⟨6854625913980033016414984, 9915909444341011107006⟩, ⟨6854628861151416273628364, 9915907245386700100948⟩)
  | .residual .fourth => (⟨9915907245386700100948, 0⟩, ⟨9915909444341011107006, 0⟩)
  | .score .fifth => (⟨6655213123954396936131530, 0⟩, ⟨6655215623937020528499318, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

private theorem w150D5Charge0279_columns : verifiedColumns witness150Grid witness150Tables MeshSide.shared w150D5Samples0279 := by
  intro row hr i hi
  cases i
  · exact w150D5Samples0279_first hr
  · exact w150D5Samples0279_second hr
  · exact w150D5Samples0279_third hr
  · exact w150D5Samples0279_fourth hr
  · exact w150D5Samples0279_fifth hr

theorem w150D5Charge0279_checked :
    blockCheck w150D5Packet0279 w150D5Samples0279 MeshSide.shared 20000000 w150D5Charge0279 (some ((.residual .fifth), 180)) = true := by
  decide +kernel

theorem w150D5Charge0279_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices w150D5Packet0279 (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5Charge0279 b :=
  blockPrices_sound w150D5Charge0279_checked w150D5Charge0279_columns hb

theorem w150D5Charge0279_peak :
    packetPeaks w150D5Packet0279 witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true :=
  blockPeaks_sound w150D5Charge0279_checked w150D5Charge0279_columns (by decide)

def w150D5ChargePage018 : Component → Lanes × Lanes
  | .rough => (⟨6493500337578671740000000, 0⟩, ⟨6493503115731539960000000, 0⟩)
  | .score .first => (⟨4595110229399177675480660, 3967994214172392⟩, ⟨4595112176212507714965122, 3967992372350712⟩)
  | .residual .first => (⟨4595110229399177675480660, 0⟩, ⟨4595112176212507714965122, 0⟩)
  | .score .second => (⟨130704325442889288000000, 0⟩, ⟨130704356538580460000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨108970120255238194668324, 9193743192570948200208818⟩, ⟨108970146219476417610162, 9193739241155785862131288⟩)
  | .residual .third => (⟨13679879350299725342943624, 0⟩, ⟨13679885222563979497563778, 0⟩)
  | .score .fourth => (⟨14330697710332151424659044, 731399873252254605219722⟩, ⟨14330704427263477098180760, 731399691700246618467334⟩)
  | .residual .fourth => (⟨731399691700246618467334, 0⟩, ⟨731399873252254605219722, 0⟩)
  | .score .fifth => (⟨15531540451219767923910832, 0⟩, ⟨15531546847649264193747152, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)

theorem w150D5ChargePage018_price {b : Component} (hb : b ∈ MeshSide.shared.components) :
    packetPrices (w150D5Page018.flatMap Prod.fst) (packetNumerator witness150Grid witness150Tables 20000000 b) = w150D5ChargePage018 b := by
  have h1 := w150D5Charge0273_price hb
  have h2 := w150D5Charge0274_price hb
  have h3 := w150D5Charge0275_price hb
  have h4 := w150D5Charge0276_price hb
  have h5 := w150D5Charge0277_price hb
  have h6 := w150D5Charge0278_price hb
  have h7 := w150D5Charge0279_price hb
  simp only [w150D5Page018, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPrices_append, h1, h2, h3, h4, h5, h6, h7]
  cases b with
  | rough => rfl
  | score i => cases i <;> rfl
  | residual i => cases i <;> rfl

theorem w150D5ChargePage018_peak :
    packetPeaks (w150D5Page018.flatMap Prod.fst) witness150Grid witness150Tables 20000000 (.residual .fifth) 180 = true := by
  simp only [w150D5Page018, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, packetPeaks_append, Bool.and_self, w150D5Charge0273_peak, w150D5Charge0274_peak, w150D5Charge0275_peak, w150D5Charge0276_peak, w150D5Charge0277_peak, w150D5Charge0278_peak, w150D5Charge0279_peak]


end Goldbach.DS7.Finite
