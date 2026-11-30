import GBLinnikShortQ2Classifier
import GBLinnikPolygonCasesAll
namespace GBLinnikShortQ2Core
open GBLinnikPolygon.Batch
def momentCaps : Array (Array ℕ) := #[#[2947648003171010317642,6224332791586368438548,13250234380766164765047,28284111669921684433987,60405765479607326940738,207498417232548586699162,441581273711226366462264,942525880532615833099999,2012906842317958780041389,4299039220091810988813871,9181495307770998136828793,19608678150813220849705297,41877305581833089942795614,89434905871888707744722050,191000624505685168363447990],#[338548107550891595936836254584090732,1193843682995508689240421678761840549,4272605132711499077076314355395085867,15334074889950833191535227789026950253,55047069958530638908275973870233207848,687812073846468373675478308542517018835,2455499531761227542858305746168997020595,8809321057157351356094956796681215246953,31623600817843802622967203474593009013068,113523017802299646912134664957312348608682,407518256730857361887122580648324667989725,1462859713119506180482264292946125076527507,5251147094717859773555109818138265484391988,18849683339416246526951818091064182800911769,67663383365072361713748137063559830312460747],#[47157956733072911716376939819454009987488340149696334969645280896,480860698153287689296258099161984920392760775088931493087543870590,5049025811470017486766368734330668586265864847588110926687851433376,53099196045945999749184388837990296156968837294878383012056326259304,558374325447987272241354675617281592894656354817861826769911117611440,361940402086336238935237300676874534285136870807859684034765402707231691,3799543184801308670010976111587857233352710455420190445161152686168550410,39948850156060414878521725757847981262900679468365460720516233412851236444,420059512712491680315163297005734359677345183670814827133270598040785988490,4416894879343133258467390723403582296063118110171711450353585294253747668597,46443273657809740325748972939146696727661049781515976771037102831606680519754,488347014772635512974191496415324291505930391502010354343658625369842448893712,5134930523788066563668149765787366752534335762052215920510374283664134920367698,53993459993317664008964845920261556653926679248627818247646503384150417540871784,567738588275031665621783477563058432775624639956824645365705562309053069376604820]]
def momentCap (L : ℕ) (q : Fin 3) : ℕ := (momentCaps[q.val]!)[L-71]!
def pick71_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_0 : ∀ j : Fin 24, ScalarOK certified71_0 71 j.val
    (pick71_0[j.val]!) (momentCap 71 (pick71_0[j.val]!)) := by decide +kernel
def pick71_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_1 : ∀ j : Fin 24, ScalarOK certified71_1 71 j.val
    (pick71_1[j.val]!) (momentCap 71 (pick71_1[j.val]!)) := by decide +kernel
def pick71_2 : Array (Fin 3) := #[0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_2 : ∀ j : Fin 24, ScalarOK certified71_2 71 j.val
    (pick71_2[j.val]!) (momentCap 71 (pick71_2[j.val]!)) := by decide +kernel
def pick71_3 : Array (Fin 3) := #[0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_3 : ∀ j : Fin 24, ScalarOK certified71_3 71 j.val
    (pick71_3[j.val]!) (momentCap 71 (pick71_3[j.val]!)) := by decide +kernel
def pick71_4 : Array (Fin 3) := #[0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_4 : ∀ j : Fin 24, ScalarOK certified71_4 71 j.val
    (pick71_4[j.val]!) (momentCap 71 (pick71_4[j.val]!)) := by decide +kernel
def pick71_5 : Array (Fin 3) := #[0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar71_5 : ∀ j : Fin 24, ScalarOK certified71_5 71 j.val
    (pick71_5[j.val]!) (momentCap 71 (pick71_5[j.val]!)) := by decide +kernel
def pick72_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_0 : ∀ j : Fin 24, ScalarOK certified72_0 72 j.val
    (pick72_0[j.val]!) (momentCap 72 (pick72_0[j.val]!)) := by decide +kernel
def pick72_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_1 : ∀ j : Fin 24, ScalarOK certified72_1 72 j.val
    (pick72_1[j.val]!) (momentCap 72 (pick72_1[j.val]!)) := by decide +kernel
def pick72_2 : Array (Fin 3) := #[0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_2 : ∀ j : Fin 24, ScalarOK certified72_2 72 j.val
    (pick72_2[j.val]!) (momentCap 72 (pick72_2[j.val]!)) := by decide +kernel
def pick72_3 : Array (Fin 3) := #[0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar72_3 : ∀ j : Fin 24, ScalarOK certified72_3 72 j.val
    (pick72_3[j.val]!) (momentCap 72 (pick72_3[j.val]!)) := by decide +kernel
def pick73_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_0 : ∀ j : Fin 24, ScalarOK certified73_0 73 j.val
    (pick73_0[j.val]!) (momentCap 73 (pick73_0[j.val]!)) := by decide +kernel
def pick73_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_1 : ∀ j : Fin 24, ScalarOK certified73_1 73 j.val
    (pick73_1[j.val]!) (momentCap 73 (pick73_1[j.val]!)) := by decide +kernel
def pick73_2 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_2 : ∀ j : Fin 24, ScalarOK certified73_2 73 j.val
    (pick73_2[j.val]!) (momentCap 73 (pick73_2[j.val]!)) := by decide +kernel
def pick73_3 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar73_3 : ∀ j : Fin 24, ScalarOK certified73_3 73 j.val
    (pick73_3[j.val]!) (momentCap 73 (pick73_3[j.val]!)) := by decide +kernel
def pick74_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_0 : ∀ j : Fin 24, ScalarOK certified74_0 74 j.val
    (pick74_0[j.val]!) (momentCap 74 (pick74_0[j.val]!)) := by decide +kernel
def pick74_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_1 : ∀ j : Fin 24, ScalarOK certified74_1 74 j.val
    (pick74_1[j.val]!) (momentCap 74 (pick74_1[j.val]!)) := by decide +kernel
def pick74_2 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_2 : ∀ j : Fin 24, ScalarOK certified74_2 74 j.val
    (pick74_2[j.val]!) (momentCap 74 (pick74_2[j.val]!)) := by decide +kernel
def pick74_3 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar74_3 : ∀ j : Fin 24, ScalarOK certified74_3 74 j.val
    (pick74_3[j.val]!) (momentCap 74 (pick74_3[j.val]!)) := by decide +kernel
def pick75_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar75_0 : ∀ j : Fin 24, ScalarOK certified75_0 75 j.val
    (pick75_0[j.val]!) (momentCap 75 (pick75_0[j.val]!)) := by decide +kernel
def pick75_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar75_1 : ∀ j : Fin 24, ScalarOK certified75_1 75 j.val
    (pick75_1[j.val]!) (momentCap 75 (pick75_1[j.val]!)) := by decide +kernel
def pick76_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar76_0 : ∀ j : Fin 24, ScalarOK certified76_0 76 j.val
    (pick76_0[j.val]!) (momentCap 76 (pick76_0[j.val]!)) := by decide +kernel
def pick76_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar76_1 : ∀ j : Fin 24, ScalarOK certified76_1 76 j.val
    (pick76_1[j.val]!) (momentCap 76 (pick76_1[j.val]!)) := by decide +kernel
def pick77_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar77_0 : ∀ j : Fin 24, ScalarOK certified77_0 77 j.val
    (pick77_0[j.val]!) (momentCap 77 (pick77_0[j.val]!)) := by decide +kernel
def pick77_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar77_1 : ∀ j : Fin 24, ScalarOK certified77_1 77 j.val
    (pick77_1[j.val]!) (momentCap 77 (pick77_1[j.val]!)) := by decide +kernel
def pick78_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar78_0 : ∀ j : Fin 24, ScalarOK certified78_0 78 j.val
    (pick78_0[j.val]!) (momentCap 78 (pick78_0[j.val]!)) := by decide +kernel
def pick78_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar78_1 : ∀ j : Fin 24, ScalarOK certified78_1 78 j.val
    (pick78_1[j.val]!) (momentCap 78 (pick78_1[j.val]!)) := by decide +kernel
def pick79_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar79_0 : ∀ j : Fin 24, ScalarOK certified79_0 79 j.val
    (pick79_0[j.val]!) (momentCap 79 (pick79_0[j.val]!)) := by decide +kernel
def pick79_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar79_1 : ∀ j : Fin 24, ScalarOK certified79_1 79 j.val
    (pick79_1[j.val]!) (momentCap 79 (pick79_1[j.val]!)) := by decide +kernel
def pick80_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar80_0 : ∀ j : Fin 24, ScalarOK certified80_0 80 j.val
    (pick80_0[j.val]!) (momentCap 80 (pick80_0[j.val]!)) := by decide +kernel
def pick80_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar80_1 : ∀ j : Fin 24, ScalarOK certified80_1 80 j.val
    (pick80_1[j.val]!) (momentCap 80 (pick80_1[j.val]!)) := by decide +kernel
def pick81_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar81_0 : ∀ j : Fin 24, ScalarOK certified81_0 81 j.val
    (pick81_0[j.val]!) (momentCap 81 (pick81_0[j.val]!)) := by decide +kernel
def pick81_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar81_1 : ∀ j : Fin 24, ScalarOK certified81_1 81 j.val
    (pick81_1[j.val]!) (momentCap 81 (pick81_1[j.val]!)) := by decide +kernel
def pick82_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar82_0 : ∀ j : Fin 24, ScalarOK certified82_0 82 j.val
    (pick82_0[j.val]!) (momentCap 82 (pick82_0[j.val]!)) := by decide +kernel
def pick82_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar82_1 : ∀ j : Fin 24, ScalarOK certified82_1 82 j.val
    (pick82_1[j.val]!) (momentCap 82 (pick82_1[j.val]!)) := by decide +kernel
def pick83_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar83_0 : ∀ j : Fin 24, ScalarOK certified83_0 83 j.val
    (pick83_0[j.val]!) (momentCap 83 (pick83_0[j.val]!)) := by decide +kernel
def pick83_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar83_1 : ∀ j : Fin 24, ScalarOK certified83_1 83 j.val
    (pick83_1[j.val]!) (momentCap 83 (pick83_1[j.val]!)) := by decide +kernel
def pick84_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar84_0 : ∀ j : Fin 24, ScalarOK certified84_0 84 j.val
    (pick84_0[j.val]!) (momentCap 84 (pick84_0[j.val]!)) := by decide +kernel
def pick84_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar84_1 : ∀ j : Fin 24, ScalarOK certified84_1 84 j.val
    (pick84_1[j.val]!) (momentCap 84 (pick84_1[j.val]!)) := by decide +kernel
def pick85_0 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar85_0 : ∀ j : Fin 24, ScalarOK certified85_0 85 j.val
    (pick85_0[j.val]!) (momentCap 85 (pick85_0[j.val]!)) := by decide +kernel
def pick85_1 : Array (Fin 3) := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem scalar85_1 : ∀ j : Fin 24, ScalarOK certified85_1 85 j.val
    (pick85_1[j.val]!) (momentCap 85 (pick85_1[j.val]!)) := by decide +kernel
end GBLinnikShortQ2Core
