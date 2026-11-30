import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_273_0 : evalWideMassSeg 2 19 12077476 524288 = ⟨2497250885258431119149216056220264, 6393492871480225613394918289⟩ := by decide +kernel
private theorem seg18_273_1 : evalWideMassSeg 2 19 12601764 254643 = ⟨1170372254027368708608163151487640, 2892106980445589794143656892⟩ := by decide +kernel
private theorem bin18_273 : certMass36 273 = 3667613853685947901941971669132723 := by
  refine certMass36_wide_eq (kFold := 2) (logW := 19) (fuel := 3) (L0 := 12077476) (L1 := 12856407) (ma := ⟨3667623139285799827757379207707904, 9285599851925815407538575181⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_273_0]
  change runWideMassSegs 2 19 2 12601764 12856407 ⟨2497250885258431119149216056220264, 6393492871480225613394918289⟩ = _
  rw [runWideMassSegs_step (W := 254643) (by decide +kernel) (by decide +kernel) seg18_273_1]
  change runWideMassSegs 2 19 1 12856407 12856407 ⟨3667623139285799827757379207707904, 9285599851925815407538575181⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_274_0 : evalWideMassSeg 3 19 12856407 524288 = ⟨2341043522029981107911388620472456, 11318294635635184989997373347⟩ := by decide +kernel
private theorem seg18_274_1 : evalWideMassSeg 3 19 13380695 304879 = ⟨1316683716850430532025674613328169, 6162614239817419117029240528⟩ := by decide +kernel
private theorem bin18_274 : certMass36 274 = 3657709757971536187332956207186750 := by
  refine certMass36_wide_eq (kFold := 3) (logW := 19) (fuel := 3) (L0 := 12856407) (L1 := 13685574) (ma := ⟨3657727238880411639937063233800625, 17480908875452604107026613875⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_274_0]
  change runWideMassSegs 3 19 2 13380695 13685574 ⟨2341043522029981107911388620472456, 11318294635635184989997373347⟩ = _
  rw [runWideMassSegs_step (W := 304879) (by decide +kernel) (by decide +kernel) seg18_274_1]
  change runWideMassSegs 3 19 1 13685574 13685574 ⟨3657727238880411639937063233800625, 17480908875452604107026613875⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_275_0 : evalWideMassSeg 3 19 13685574 524288 = ⟨2193735877760910800237406182579097, 10002254356526903524767240801⟩ := by decide +kernel
private theorem seg18_275_1 : evalWideMassSeg 3 19 14209862 358355 = ⟨1449483896162617076343583049702207, 6399984899328499655131191037⟩ := by decide +kernel
private theorem bin18_275 : certMass36 275 = 3643203371684272021177809333849466 := by
  refine certMass36_wide_eq (kFold := 3) (logW := 19) (fuel := 3) (L0 := 13685574) (L1 := 14568217) (ma := ⟨3643219773923527876580989232281304, 16402239255855403179898431838⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_275_0]
  change runWideMassSegs 3 19 2 14209862 14568217 ⟨2193735877760910800237406182579097, 10002254356526903524767240801⟩ = _
  rw [runWideMassSegs_step (W := 358355) (by decide +kernel) (by decide +kernel) seg18_275_1]
  change runWideMassSegs 3 19 1 14568217 14568217 ⟨3643219773923527876580989232281304, 16402239255855403179898431838⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_276_0 : evalWideMassSeg 3 19 14568217 524288 = ⟨2058857128738672701594543344084264, 8789759211553737158975666682⟩ := by decide +kernel
private theorem seg18_276_1 : evalWideMassSeg 3 19 15092505 415282 = ⟨1576715984652972573500735877604937, 6528912821594632452005881141⟩ := by decide +kernel
private theorem bin18_276 : certMass36 276 = 3635557794719612126725668240141378 := by
  refine certMass36_wide_eq (kFold := 3) (logW := 19) (fuel := 3) (L0 := 14568217) (L1 := 15507787) (ma := ⟨3635573113391645275095279221689201, 15318672033148369610981547823⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_276_0]
  change runWideMassSegs 3 19 2 15092505 15507787 ⟨2058857128738672701594543344084264, 8789759211553737158975666682⟩ = _
  rw [runWideMassSegs_step (W := 415282) (by decide +kernel) (by decide +kernel) seg18_276_1]
  change runWideMassSegs 3 19 1 15507787 15507787 ⟨3635573113391645275095279221689201, 15318672033148369610981547823⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_277_0 : evalWideMassSeg 3 19 15507787 524288 = ⟨1921533385430362464152971886113537, 7762000846476749122618050617⟩ := by decide +kernel
private theorem seg18_277_1 : evalWideMassSeg 3 19 16032075 475878 = ⟨1692886116199852989487309276177135, 6622692730420612277017084704⟩ := by decide +kernel
private theorem bin18_277 : certMass36 277 = 3614405116936638556278881527155351 := by
  refine certMass36_wide_eq (kFold := 3) (logW := 19) (fuel := 3) (L0 := 15507787) (L1 := 16507953) (ma := ⟨3614419501630215453640281162290672, 14384693576897361399635135321⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_277_0]
  change runWideMassSegs 3 19 2 16032075 16507953 ⟨1921533385430362464152971886113537, 7762000846476749122618050617⟩ = _
  rw [runWideMassSegs_step (W := 475878) (by decide +kernel) (by decide +kernel) seg18_277_1]
  change runWideMassSegs 3 19 1 16507953 16507953 ⟨3614419501630215453640281162290672, 14384693576897361399635135321⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_278_0 : evalWideMassSeg 3 19 16507953 524288 = ⟨1803255645707282252633482824732485, 6828000373419806496095787461⟩ := by decide +kernel
private theorem seg18_278_1 : evalWideMassSeg 3 19 17032241 524288 = ⟨1740558253038211427546697471518941, 6387558205245794414819130391⟩ := by decide +kernel
private theorem seg18_278_2 : evalWideMassSeg 3 19 17556529 16095 = ⟨51865807613620718703237464352589, 185553846093983578744558565⟩ := by decide +kernel
private theorem bin18_278 : certMass36 278 = 3595666305246689639298928101127598 := by
  refine certMass36_wide_eq (kFold := 3) (logW := 19) (fuel := 4) (L0 := 16507953) (L1 := 17572624) (ma := ⟨3595679706359114398883417760604015, 13401112424759584489659476417⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_278_0]
  change runWideMassSegs 3 19 3 17032241 17572624 ⟨1803255645707282252633482824732485, 6828000373419806496095787461⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_278_1]
  change runWideMassSegs 3 19 2 17556529 17572624 ⟨3543813898745493680180180296251426, 13215558578665600910914917852⟩ = _
  rw [runWideMassSegs_step (W := 16095) (by decide +kernel) (by decide +kernel) seg18_278_2]
  change runWideMassSegs 3 19 1 17572624 17572624 ⟨3595679706359114398883417760604015, 13401112424759584489659476417⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_279_0 : evalWideMassSeg 3 19 17572624 524288 = ⟨1690682670358539059562393341148357, 6019312905856103381572179728⟩ := by decide +kernel
private theorem seg18_279_1 : evalWideMassSeg 3 19 18096912 524288 = ⟨1640172345132433667714106382632000, 5673021138265530628271749276⟩ := by decide +kernel
private theorem seg18_279_2 : evalWideMassSeg 3 19 18621200 84761 = ⟨260746887511036767649369050881307, 887478707974270178839663534⟩ := by decide +kernel
private theorem bin18_279 : certMass36 279 = 3591589323189257399021680091069126 := by
  refine certMass36_wide_eq (kFold := 3) (logW := 19) (fuel := 4) (L0 := 17572624) (L1 := 18705961) (ma := ⟨3591601903002009494925868774661664, 12579812752095904188683592538⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_279_0]
  change runWideMassSegs 3 19 3 18096912 18705961 ⟨1690682670358539059562393341148357, 6019312905856103381572179728⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_279_1]
  change runWideMassSegs 3 19 2 18621200 18705961 ⟨3330855015490972727276499723780357, 11692334044121634009843929004⟩ = _
  rw [runWideMassSegs_step (W := 84761) (by decide +kernel) (by decide +kernel) seg18_279_2]
  change runWideMassSegs 3 19 1 18705961 18705961 ⟨3591601903002009494925868774661664, 12579812752095904188683592538⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_280_0 : evalWideMassSeg 3 19 18705961 524288 = ⟨1585485550715593209288783161948311, 5312764954381492631672539140⟩ := by decide +kernel
private theorem seg18_280_1 : evalWideMassSeg 3 19 19230249 524288 = ⟨1543147859831513358652802048436733, 5028424139581480253941964687⟩ := by decide +kernel
private theorem seg18_280_2 : evalWideMassSeg 3 19 19754537 157855 = ⟨455352184552078720470431504089947, 1457732991043140936415159497⟩ := by decide +kernel
private theorem bin18_280 : certMass36 280 = 3583973796177100282298194684811667 := by
  refine certMass36_wide_eq (kFold := 3) (logW := 19) (fuel := 4) (L0 := 18705961) (L1 := 19912392) (ma := ⟨3583985595099185288412016714474991, 11798922085006113822029663324⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_280_0]
  change runWideMassSegs 3 19 3 19230249 19912392 ⟨1585485550715593209288783161948311, 5312764954381492631672539140⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_280_1]
  change runWideMassSegs 3 19 2 19754537 19912392 ⟨3128633410547106567941585210385044, 10341189093962972885614503827⟩ = _
  rw [runWideMassSegs_step (W := 157855) (by decide +kernel) (by decide +kernel) seg18_280_2]
  change runWideMassSegs 3 19 1 19912392 19912392 ⟨3583985595099185288412016714474991, 11798922085006113822029663324⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_281_0 : evalWideMassSeg 3 19 19912392 524288 = ⟨1485226007873016288010158314001564, 4666427520769526250492948861⟩ := by decide +kernel
private theorem seg18_281_1 : evalWideMassSeg 3 19 20436680 524288 = ⟨1440293969681027621688622323486098, 4411033896982460785202041426⟩ := by decide +kernel
private theorem seg18_281_2 : evalWideMassSeg 3 19 20960968 235663 = ⟨637296849792203046409411390023860, 1927242632755951856016400162⟩ := by decide +kernel
private theorem bin18_281 : certMass36 281 = 3562805822642196448169300316121073 := by
  refine certMass36_wide_eq (kFold := 3) (logW := 19) (fuel := 4) (L0 := 19912392) (L1 := 21196631) (ma := ⟨3562816827346246956108192027511522, 11004704050507938891711390449⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_281_0]
  change runWideMassSegs 3 19 3 20436680 21196631 ⟨1485226007873016288010158314001564, 4666427520769526250492948861⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_281_1]
  change runWideMassSegs 3 19 2 20960968 21196631 ⟨2925519977554043909698780637487662, 9077461417751987035694990287⟩ = _
  rw [runWideMassSegs_step (W := 235663) (by decide +kernel) (by decide +kernel) seg18_281_2]
  change runWideMassSegs 3 19 1 21196631 21196631 ⟨3562816827346246956108192027511522, 11004704050507938891711390449⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

def expectedMassS06 : List Nat := [
  3667613853685947901941971669132723,
  3657709757971536187332956207186750,
  3643203371684272021177809333849466,
  3635557794719612126725668240141378,
  3614405116936638556278881527155351,
  3595666305246689639298928101127598,
  3591589323189257399021680091069126,
  3583973796177100282298194684811667,
  3562805822642196448169300316121073
]

theorem cert_MassS06 : evalMassShardRange 273 281 = expectedMassS06 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 273 9 = _
  unfold expectedMassS06
  refine evalMassShardRange_go_cons bin18_273 ?_
  refine evalMassShardRange_go_cons bin18_274 ?_
  refine evalMassShardRange_go_cons bin18_275 ?_
  refine evalMassShardRange_go_cons bin18_276 ?_
  refine evalMassShardRange_go_cons bin18_277 ?_
  refine evalMassShardRange_go_cons bin18_278 ?_
  refine evalMassShardRange_go_cons bin18_279 ?_
  refine evalMassShardRange_go_cons bin18_280 ?_
  refine evalMassShardRange_go_cons bin18_281 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
