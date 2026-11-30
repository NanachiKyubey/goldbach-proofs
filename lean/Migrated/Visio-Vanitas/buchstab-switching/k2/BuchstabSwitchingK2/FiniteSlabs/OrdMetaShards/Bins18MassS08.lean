import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_288_0 : evalWideMassSeg 4 19 30840916 524288 = ⟨938988968851589334911360427260813, 3842482440386232985657227677⟩ := by decide +kernel
private theorem seg18_288_1 : evalWideMassSeg 4 19 31365204 524288 = ⟨923450906021907295894188736788329, 3726936148941843931198739735⟩ := by decide +kernel
private theorem seg18_288_2 : evalWideMassSeg 4 19 31889492 524288 = ⟨906267518981476398384391831592014, 3585840809523459532373279482⟩ := by decide +kernel
private theorem seg18_288_3 : evalWideMassSeg 4 19 32413780 416205 = ⟨708358213063519700962748658485834, 2769656607380801692991829031⟩ := by decide +kernel
private theorem bin18_288 : certMass36 288 = 3477051682002486497814547433051065 := by
  refine certMass36_wide_eq (kFold := 4) (logW := 19) (fuel := 5) (L0 := 30840916) (L1 := 32829985) (ma := ⟨3477065606918492730152689654126990, 13924916006232338142221075925⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_288_0]
  change runWideMassSegs 4 19 4 31365204 32829985 ⟨938988968851589334911360427260813, 3842482440386232985657227677⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_288_1]
  change runWideMassSegs 4 19 3 31889492 32829985 ⟨1862439874873496630805549164049142, 7569418589328076916855967412⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_288_2]
  change runWideMassSegs 4 19 2 32413780 32829985 ⟨2768707393854973029189940995641156, 11155259398851536449229246894⟩ = _
  rw [runWideMassSegs_step (W := 416205) (by decide +kernel) (by decide +kernel) seg18_288_3]
  change runWideMassSegs 4 19 1 32829985 32829985 ⟨3477065606918492730152689654126990, 13924916006232338142221075925⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_289_0 : evalWideMassSeg 4 19 32829985 524288 = ⟨883265993590824399535268956351759, 3399371983550758705291630462⟩ := by decide +kernel
private theorem seg18_289_1 : evalWideMassSeg 4 19 33354273 524288 = ⟨866089705812643019702491988971965, 3288806831631715153599180226⟩ := by decide +kernel
private theorem seg18_289_2 : evalWideMassSeg 4 19 33878561 524288 = ⟨849903698983973180424776392034941, 3178598876552400943802639823⟩ := by decide +kernel
private theorem seg18_289_3 : evalWideMassSeg 4 19 34402849 524288 = ⟨839156816184998041006083887637975, 3084908632409127573242890418⟩ := by decide +kernel
private theorem seg18_289_4 : evalWideMassSeg 4 19 34927137 20200 = ⟨31413546831614760045447396457500, 115631590869359012630670386⟩ := by decide +kernel
private theorem bin18_289 : certMass36 289 = 3469816694086138387352680054442825 := by
  refine certMass36_wide_eq (kFold := 4) (logW := 19) (fuel := 6) (L0 := 32829985) (L1 := 34947337) (ma := ⟨3469829761404053400714068621454140, 13067317915013361388567011315⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_289_0]
  change runWideMassSegs 4 19 5 33354273 34947337 ⟨883265993590824399535268956351759, 3399371983550758705291630462⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_289_1]
  change runWideMassSegs 4 19 4 33878561 34947337 ⟨1749355699403467419237760945323724, 6688178815182473858890810688⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_289_2]
  change runWideMassSegs 4 19 3 34402849 34947337 ⟨2599259398387440599662537337358665, 9866777691734874802693450511⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_289_3]
  change runWideMassSegs 4 19 2 34927137 34947337 ⟨3438416214572438640668621224996640, 12951686324144002375936340929⟩ = _
  rw [runWideMassSegs_step (W := 20200) (by decide +kernel) (by decide +kernel) seg18_289_4]
  change runWideMassSegs 4 19 1 34947337 34947337 ⟨3469829761404053400714068621454140, 13067317915013361388567011315⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_290_0 : evalWideMassSeg 4 19 34947337 524288 = ⟨823136292972994186953067508462874, 2982779922663246678228107066⟩ := by decide +kernel
private theorem seg18_290_1 : evalWideMassSeg 4 19 35471625 524288 = ⟨811147823136115173641649547677806, 2893616957751305992683246710⟩ := by decide +kernel
private theorem seg18_290_2 : evalWideMassSeg 4 19 35995913 524288 = ⟨801417622362436374260259141719724, 2824471213368141760677157111⟩ := by decide +kernel
private theorem seg18_290_3 : evalWideMassSeg 4 19 36520201 524288 = ⟨784839235239255741122212985251881, 2719698778451675670145597941⟩ := by decide +kernel
private theorem seg18_290_4 : evalWideMassSeg 4 19 37044489 156757 = ⟨233280376568351127045516794729239, 799178033174744046881327796⟩ := by decide +kernel
private theorem bin18_290 : certMass36 290 = 3453809130534247193908557362404900 := by
  refine certMass36_wide_eq (kFold := 4) (logW := 19) (fuel := 6) (L0 := 34947337) (L1 := 37201246) (ma := ⟨3453821350279152603022705977841524, 12219744905409114148615436624⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_290_0]
  change runWideMassSegs 4 19 5 35471625 37201246 ⟨823136292972994186953067508462874, 2982779922663246678228107066⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_290_1]
  change runWideMassSegs 4 19 4 35995913 37201246 ⟨1634284116109109360594717056140680, 5876396880414552670911353776⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_290_2]
  change runWideMassSegs 4 19 3 36520201 37201246 ⟨2435701738471545734854976197860404, 8700868093782694431588510887⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_290_3]
  change runWideMassSegs 4 19 2 37044489 37201246 ⟨3220540973710801475977189183112285, 11420566872234370101734108828⟩ = _
  rw [runWideMassSegs_step (W := 156757) (by decide +kernel) (by decide +kernel) seg18_290_4]
  change runWideMassSegs 4 19 1 37201246 37201246 ⟨3453821350279152603022705977841524, 12219744905409114148615436624⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_291_0 : evalWideMassSeg 4 19 37201246 524288 = ⟨772600624514759884214670569159185, 2631399740076311853848710457⟩ := by decide +kernel
private theorem seg18_291_1 : evalWideMassSeg 4 19 37725534 524288 = ⟨760085260505394074318250573062044, 2552475521950310221638113019⟩ := by decide +kernel
private theorem seg18_291_2 : evalWideMassSeg 4 19 38249822 524288 = ⟨749065186997263788664179104168519, 2476889302268310981179213901⟩ := by decide +kernel
private theorem seg18_291_3 : evalWideMassSeg 4 19 38774110 524288 = ⟨738159645399142980668911788839298, 2410188052180316069812760756⟩ := by decide +kernel
private theorem seg18_291_4 : evalWideMassSeg 4 19 39298398 302122 = ⟨420730003329862517137330493862420, 1353758537795351925804408358⟩ := by decide +kernel
private theorem bin18_291 : certMass36 291 = 3440629296035268974402290245884975 := by
  refine certMass36_wide_eq (kFold := 4) (logW := 19) (fuel := 6) (L0 := 37201246) (L1 := 39600520) (ma := ⟨3440640720746423245003342529091466, 11424711154270601052283206491⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_291_0]
  change runWideMassSegs 4 19 5 37725534 39600520 ⟨772600624514759884214670569159185, 2631399740076311853848710457⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_291_1]
  change runWideMassSegs 4 19 4 38249822 39600520 ⟨1532685885020153958532921142221229, 5183875262026622075486823476⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_291_2]
  change runWideMassSegs 4 19 3 38774110 39600520 ⟨2281751072017417747197100246389748, 7660764564294933056666037377⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_291_3]
  change runWideMassSegs 4 19 2 39298398 39600520 ⟨3019910717416560727866012035229046, 10070952616475249126478798133⟩ = _
  rw [runWideMassSegs_step (W := 302122) (by decide +kernel) (by decide +kernel) seg18_291_4]
  change runWideMassSegs 4 19 1 39600520 39600520 ⟨3440640720746423245003342529091466, 11424711154270601052283206491⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_292_0 : evalWideMassSeg 4 19 39600520 524288 = ⟨721829742336760478411737802608009, 2314455895942648172947455597⟩ := by decide +kernel
private theorem seg18_292_1 : evalWideMassSeg 4 19 40124808 524288 = ⟨715676122458482116250362212331172, 2263260540800573810945771256⟩ := by decide +kernel
private theorem seg18_292_2 : evalWideMassSeg 4 19 40649096 524288 = ⟨702842989837270001838902754451022, 2193788388322755485199001581⟩ := by decide +kernel
private theorem seg18_292_3 : evalWideMassSeg 4 19 41173384 524288 = ⟨693469693869467619320299016984209, 2131638124060238997082712441⟩ := by decide +kernel
private theorem seg18_292_4 : evalWideMassSeg 4 19 41697672 456863 = ⟨597312400714698856161241428949742, 1810966353524009609383492038⟩ := by decide +kernel
private theorem bin18_292 : certMass36 292 = 3431120235107376421756467656891241 := by
  refine certMass36_wide_eq (kFold := 4) (logW := 19) (fuel := 6) (L0 := 39600520) (L1 := 42154535) (ma := ⟨3431130949216679071982543215324154, 10714109302650226075558432913⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_292_0]
  change runWideMassSegs 4 19 5 40124808 42154535 ⟨721829742336760478411737802608009, 2314455895942648172947455597⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_292_1]
  change runWideMassSegs 4 19 4 40649096 42154535 ⟨1437505864795242594662100014939181, 4577716436743221983893226853⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_292_2]
  change runWideMassSegs 4 19 3 41173384 42154535 ⟨2140348854632512596501002769390203, 6771504825065977469092228434⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_292_3]
  change runWideMassSegs 4 19 2 41697672 42154535 ⟨2833818548501980215821301786374412, 8903142949126216466174940875⟩ = _
  rw [runWideMassSegs_step (W := 456863) (by decide +kernel) (by decide +kernel) seg18_292_4]
  change runWideMassSegs 4 19 1 42154535 42154535 ⟨3431130949216679071982543215324154, 10714109302650226075558432913⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

def expectedMassS08 : List Nat := [
  3477051682002486497814547433051065,
  3469816694086138387352680054442825,
  3453809130534247193908557362404900,
  3440629296035268974402290245884975,
  3431120235107376421756467656891241
]

theorem cert_MassS08 : evalMassShardRange 288 292 = expectedMassS08 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 288 5 = _
  unfold expectedMassS08
  refine evalMassShardRange_go_cons bin18_288 ?_
  refine evalMassShardRange_go_cons bin18_289 ?_
  refine evalMassShardRange_go_cons bin18_290 ?_
  refine evalMassShardRange_go_cons bin18_291 ?_
  refine evalMassShardRange_go_cons bin18_292 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
