import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_293_0 : evalWideMassSeg 4 19 42154535 524288 = ⟨675982537121203440000159284333841, 2033762370915301962964387231⟩ := by decide +kernel
private theorem seg18_293_1 : evalWideMassSeg 4 19 42678823 524288 = ⟨668314739915411373816815460906820, 1984997297359245969194440993⟩ := by decide +kernel
private theorem seg18_293_2 : evalWideMassSeg 4 19 43203111 524288 = ⟨659348329256722081416150750767559, 1932571812223642592799986361⟩ := by decide +kernel
private theorem seg18_293_3 : evalWideMassSeg 4 19 43727399 524288 = ⟨652721430509286644316289360509116, 1893184056593119867966630753⟩ := by decide +kernel
private theorem seg18_293_4 : evalWideMassSeg 4 19 44251687 524288 = ⟨642519071224214595468939001349229, 1842365940162222528455513954⟩ := by decide +kernel
private theorem seg18_293_5 : evalWideMassSeg 4 19 44775975 97294 = ⟨117570216363998782409294839301981, 333356018291820438185045959⟩ := by decide +kernel
private theorem bin18_293 : certMass36 293 = 3416446304153341372074289131163295 := by
  refine certMass36_wide_eq (kFold := 4) (logW := 19) (fuel := 7) (L0 := 42154535) (L1 := 44873269) (ma := ⟨3416456324390836917427648697168546, 10020237495545353359566005251⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_293_0]
  change runWideMassSegs 4 19 6 42678823 44873269 ⟨675982537121203440000159284333841, 2033762370915301962964387231⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_293_1]
  change runWideMassSegs 4 19 5 43203111 44873269 ⟨1344297277036614813816974745240661, 4018759668274547932158828224⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_293_2]
  change runWideMassSegs 4 19 4 43727399 44873269 ⟨2003645606293336895233125496008220, 5951331480498190524958814585⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_293_3]
  change runWideMassSegs 4 19 3 44251687 44873269 ⟨2656367036802623539549414856517336, 7844515537091310392925445338⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_293_4]
  change runWideMassSegs 4 19 2 44775975 44873269 ⟨3298886108026838135018353857866565, 9686881477253532921380959292⟩ = _
  rw [runWideMassSegs_step (W := 97294) (by decide +kernel) (by decide +kernel) seg18_293_5]
  change runWideMassSegs 4 19 1 44873269 44873269 ⟨3416456324390836917427648697168546, 10020237495545353359566005251⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_294_0 : evalWideMassSeg 5 20 44873269 1048576 = ⟨1261440648631027998471280820223226, 7089213597976986096981309947⟩ := by decide +kernel
private theorem seg18_294_1 : evalWideMassSeg 5 20 45921845 1048576 = ⟨1229828987507202875376308629548098, 6757887029054812177247347401⟩ := by decide +kernel
private theorem seg18_294_2 : evalWideMassSeg 5 20 46970421 796925 = ⟨917933311614686897262366169956846, 4947320734967814314463601611⟩ := by decide +kernel
private theorem bin18_294 : certMass36 294 = 3409184153331555771497366927469211 := by
  refine certMass36_wide_eq (kFold := 5) (logW := 20) (fuel := 4) (L0 := 44873269) (L1 := 47767346) (ma := ⟨3409202947752917771109955619728170, 18794421361999612588692258959⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_294_0]
  change runWideMassSegs 5 20 3 45921845 47767346 ⟨1261440648631027998471280820223226, 7089213597976986096981309947⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_294_1]
  change runWideMassSegs 5 20 2 46970421 47767346 ⟨2491269636138230873847589449771324, 13847100627031798274228657348⟩ = _
  rw [runWideMassSegs_step (W := 796925) (by decide +kernel) (by decide +kernel) seg18_294_2]
  change runWideMassSegs 5 20 1 47767346 47767346 ⟨3409202947752917771109955619728170, 18794421361999612588692258959⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_295_0 : evalWideMassSeg 5 20 47767346 1048576 = ⟨1181255920933984558057487199921324, 6247485373332003444321796113⟩ := by decide +kernel
private theorem seg18_295_1 : evalWideMassSeg 5 20 48815922 1048576 = ⟨1153082672589472744516224440662490, 5965739371769564608193385973⟩ := by decide +kernel
private theorem seg18_295_2 : evalWideMassSeg 5 20 49864498 983577 = ⟨1059646295168354190686450755600059, 5372925566172003482222363753⟩ := by decide +kernel
private theorem bin18_295 : certMass36 295 = 3393967302541500219688627658638034 := by
  refine certMass36_wide_eq (kFold := 5) (logW := 20) (fuel := 4) (L0 := 47767346) (L1 := 50848075) (ma := ⟨3393984888691811493260162396183873, 17586150311273571534737545839⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_295_0]
  change runWideMassSegs 5 20 3 48815922 50848075 ⟨1181255920933984558057487199921324, 6247485373332003444321796113⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_295_1]
  change runWideMassSegs 5 20 2 49864498 50848075 ⟨2334338593523457302573711640583814, 12213224745101568052515182086⟩ = _
  rw [runWideMassSegs_step (W := 983577) (by decide +kernel) (by decide +kernel) seg18_295_2]
  change runWideMassSegs 5 20 1 50848075 50848075 ⟨3393984888691811493260162396183873, 17586150311273571534737545839⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_296_0 : evalWideMassSeg 5 20 50848075 1048576 = ⟨1107479603153642382988214484482970, 5509212144774678643231935889⟩ := by decide +kernel
private theorem seg18_296_1 : evalWideMassSeg 5 20 51896651 1048576 = ⟨1083676389104721744203925111602408, 5290183050345493115235671737⟩ := by decide +kernel
private theorem seg18_296_2 : evalWideMassSeg 5 20 52945227 1048576 = ⟨1060756649528820971309397035714619, 5057344823180653228729403886⟩ := by decide +kernel
private theorem seg18_296_3 : evalWideMassSeg 5 20 53993803 133691 = ⟨134081074508532394853332256338481, 635818391446910479770271714⟩ := by decide +kernel
private theorem bin18_296 : certMass36 296 = 3385977223737307745619401920855252 := by
  refine certMass36_wide_eq (kFold := 5) (logW := 20) (fuel := 5) (L0 := 50848075) (L1 := 54127494) (ma := ⟨3385993716295717493354868888138478, 16492558409747735466967283226⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_296_0]
  change runWideMassSegs 5 20 4 51896651 54127494 ⟨1107479603153642382988214484482970, 5509212144774678643231935889⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_296_1]
  change runWideMassSegs 5 20 3 52945227 54127494 ⟨2191155992258364127192139596085378, 10799395195120171758467607626⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_296_2]
  change runWideMassSegs 5 20 2 53993803 54127494 ⟨3251912641787185098501536631799997, 15856740018300824987197011512⟩ = _
  rw [runWideMassSegs_step (W := 133691) (by decide +kernel) (by decide +kernel) seg18_296_3]
  change runWideMassSegs 5 20 1 54127494 54127494 ⟨3385993716295717493354868888138478, 16492558409747735466967283226⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_297_0 : evalWideMassSeg 5 20 54127494 1048576 = ⟨1037734788339707499849005862840416, 4853293739299248528800034745⟩ := by decide +kernel
private theorem seg18_297_1 : evalWideMassSeg 5 20 55176070 1048576 = ⟨1015789602358616234416541072590939, 4655114074517917475616286704⟩ := by decide +kernel
private theorem seg18_297_2 : evalWideMassSeg 5 20 56224646 1048576 = ⟨994458460797688003820415511695590, 4481996953471905429934101468⟩ := by decide +kernel
private theorem seg18_297_3 : evalWideMassSeg 5 20 57273222 345195 = ⟨323985562213417587367852989317297, 1445876743091996284689179457⟩ := by decide +kernel
private theorem bin18_297 : certMass36 297 = 3371952977427918944386096396841868 := by
  refine certMass36_wide_eq (kFold := 5) (logW := 20) (fuel := 5) (L0 := 54127494) (L1 := 57618417) (ma := ⟨3371968413709429325453815436444242, 15436281510381067719039602374⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_297_0]
  change runWideMassSegs 5 20 4 55176070 57618417 ⟨1037734788339707499849005862840416, 4853293739299248528800034745⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_297_1]
  change runWideMassSegs 5 20 3 56224646 57618417 ⟨2053524390698323734265546935431355, 9508407813817166004416321449⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_297_2]
  change runWideMassSegs 5 20 2 57273222 57618417 ⟨3047982851496011738085962447126945, 13990404767289071434350422917⟩ = _
  rw [runWideMassSegs_step (W := 345195) (by decide +kernel) (by decide +kernel) seg18_297_3]
  change runWideMassSegs 5 20 1 57618417 57618417 ⟨3371968413709429325453815436444242, 15436281510381067719039602374⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

def expectedMassS09 : List Nat := [
  3416446304153341372074289131163295,
  3409184153331555771497366927469211,
  3393967302541500219688627658638034,
  3385977223737307745619401920855252,
  3371952977427918944386096396841868
]

theorem cert_MassS09 : evalMassShardRange 293 297 = expectedMassS09 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 293 5 = _
  unfold expectedMassS09
  refine evalMassShardRange_go_cons bin18_293 ?_
  refine evalMassShardRange_go_cons bin18_294 ?_
  refine evalMassShardRange_go_cons bin18_295 ?_
  refine evalMassShardRange_go_cons bin18_296 ?_
  refine evalMassShardRange_go_cons bin18_297 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
