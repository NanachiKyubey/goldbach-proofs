import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_245_0 : evalExactMassSeg 2098751 65536 = 2002770795929519557692627466687839 := by decide +kernel
private theorem seg18_245_1 : evalExactMassSeg 2164287 65536 = 1957612239553931654634806908561567 := by decide +kernel
private theorem seg18_245_2 : evalExactMassSeg 2229823 4285 = 126794567878879451774102483086658 := by decide +kernel
private theorem bin18_245 : certMass36 245 = 4087177603362330664101536858336064 := by
  refine certMass36_exact_eq (fuel := 4) (L0 := 2098751) (L1 := 2234108) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_245_0]
  change runExactMassSegs 3 2164287 2234108 2002770795929519557692627466687839 = _
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_245_1]
  change runExactMassSegs 2 2229823 2234108 3960383035483451212327434375249406 = _
  rw [runExactMassSegs_step (W := 4285) (by decide +kernel) (by decide +kernel) seg18_245_2]
  change runExactMassSegs 1 2234108 2234108 4087177603362330664101536858336064 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_246_0 : evalWideMassSeg 0 18 2234108 144088 = ⟨4068580886235515154536148221625230, 13275130737380002429695211541⟩ := by decide +kernel
private theorem bin18_246 : certMass36 246 = 4068567611104777774533718526413689 := by
  refine certMass36_wide_eq (kFold := 0) (logW := 18) (fuel := 2) (L0 := 2234108) (L1 := 2378196) (ma := ⟨4068580886235515154536148221625230, 13275130737380002429695211541⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 144088) (by decide +kernel) (by decide +kernel) seg18_246_0]
  change runWideMassSegs 0 18 1 2378196 2378196 ⟨4068580886235515154536148221625230, 13275130737380002429695211541⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_247_0 : evalWideMassSeg 0 18 2378196 153381 = ⟨4068169087625505330427769304398363, 12468755370588293850225023559⟩ := by decide +kernel
private theorem bin18_247 : certMass36 247 = 4068156618870134742133919079374804 := by
  refine certMass36_wide_eq (kFold := 0) (logW := 18) (fuel := 2) (L0 := 2378196) (L1 := 2531577) (ma := ⟨4068169087625505330427769304398363, 12468755370588293850225023559⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 153381) (by decide +kernel) (by decide +kernel) seg18_247_0]
  change runWideMassSegs 0 18 1 2531577 2531577 ⟨4068169087625505330427769304398363, 12468755370588293850225023559⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_248_0 : evalWideMassSeg 0 18 2531577 163272 = ⟨4041848434431901557295237457046354, 11613297873427341878876696805⟩ := by decide +kernel
private theorem bin18_248 : certMass36 248 = 4041836821134028129953358580349549 := by
  refine certMass36_wide_eq (kFold := 0) (logW := 18) (fuel := 2) (L0 := 2531577) (L1 := 2694849) (ma := ⟨4041848434431901557295237457046354, 11613297873427341878876696805⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 163272) (by decide +kernel) (by decide +kernel) seg18_248_0]
  change runWideMassSegs 0 18 1 2694849 2694849 ⟨4041848434431901557295237457046354, 11613297873427341878876696805⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_249_0 : evalWideMassSeg 0 18 2694849 173803 = ⟨4007258034854326092612140624037513, 10843990855458092144682955136⟩ := by decide +kernel
private theorem bin18_249 : certMass36 249 = 4007247190863470634519995941082377 := by
  refine certMass36_wide_eq (kFold := 0) (logW := 18) (fuel := 2) (L0 := 2694849) (L1 := 2868652) (ma := ⟨4007258034854326092612140624037513, 10843990855458092144682955136⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 173803) (by decide +kernel) (by decide +kernel) seg18_249_0]
  change runWideMassSegs 0 18 1 2868652 2868652 ⟨4007258034854326092612140624037513, 10843990855458092144682955136⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_250_0 : evalWideMassSeg 0 18 2868652 185012 = ⟨4007588633839028192282088300275316, 10158184421431149807881281891⟩ := by decide +kernel
private theorem bin18_250 : certMass36 250 = 4007578475654606761132280418993425 := by
  refine certMass36_wide_eq (kFold := 0) (logW := 18) (fuel := 2) (L0 := 2868652) (L1 := 3053664) (ma := ⟨4007588633839028192282088300275316, 10158184421431149807881281891⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 185012) (by decide +kernel) (by decide +kernel) seg18_250_0]
  change runWideMassSegs 0 18 1 3053664 3053664 ⟨4007588633839028192282088300275316, 10158184421431149807881281891⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_251_0 : evalWideMassSeg 0 18 3053664 196945 = ⟨3986602717481823017488023678121745, 9504895810420460998548543382⟩ := by decide +kernel
private theorem bin18_251 : certMass36 251 = 3986593212586012597027025129578363 := by
  refine certMass36_wide_eq (kFold := 0) (logW := 18) (fuel := 2) (L0 := 3053664) (L1 := 3250609) (ma := ⟨3986602717481823017488023678121745, 9504895810420460998548543382⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 196945) (by decide +kernel) (by decide +kernel) seg18_251_0]
  change runWideMassSegs 0 18 1 3250609 3250609 ⟨3986602717481823017488023678121745, 9504895810420460998548543382⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_252_0 : evalWideMassSeg 0 18 3250609 209646 = ⟨3987621065656677918761198805631216, 8900434262539961017911770135⟩ := by decide +kernel
private theorem bin18_252 : certMass36 252 = 3987612165222415378800180893861081 := by
  refine certMass36_wide_eq (kFold := 0) (logW := 18) (fuel := 2) (L0 := 3250609) (L1 := 3460255) (ma := ⟨3987621065656677918761198805631216, 8900434262539961017911770135⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 209646) (by decide +kernel) (by decide +kernel) seg18_252_0]
  change runWideMassSegs 0 18 1 3460255 3460255 ⟨3987621065656677918761198805631216, 8900434262539961017911770135⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_253_0 : evalWideMassSeg 0 18 3460255 223167 = ⟨3960383731185257188495616252835760, 8307685606014667975559837301⟩ := by decide +kernel
private theorem bin18_253 : certMass36 253 = 3960375423499651173827640692998459 := by
  refine certMass36_wide_eq (kFold := 0) (logW := 18) (fuel := 2) (L0 := 3460255) (L1 := 3683422) (ma := ⟨3960383731185257188495616252835760, 8307685606014667975559837301⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 223167) (by decide +kernel) (by decide +kernel) seg18_253_0]
  change runWideMassSegs 0 18 1 3683422 3683422 ⟨3960383731185257188495616252835760, 8307685606014667975559837301⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_254_0 : evalWideMassSeg 1 19 3683422 237561 = ⟨3937769223214409959852175573510172, 16116557439935557192193935951⟩ := by decide +kernel
private theorem bin18_254 : certMass36 254 = 3937753106656970024294983379574221 := by
  refine certMass36_wide_eq (kFold := 1) (logW := 19) (fuel := 2) (L0 := 3683422) (L1 := 3920983) (ma := ⟨3937769223214409959852175573510172, 16116557439935557192193935951⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 237561) (by decide +kernel) (by decide +kernel) seg18_254_0]
  change runWideMassSegs 1 19 1 3920983 3920983 ⟨3937769223214409959852175573510172, 16116557439935557192193935951⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_255_0 : evalWideMassSeg 1 19 3920983 252881 = ⟨3930553119590459564805882463290527, 15025923475978902373759919362⟩ := by decide +kernel
private theorem bin18_255 : certMass36 255 = 3930538093666983585903508703371165 := by
  refine certMass36_wide_eq (kFold := 1) (logW := 19) (fuel := 2) (L0 := 3920983) (L1 := 4173864) (ma := ⟨3930553119590459564805882463290527, 15025923475978902373759919362⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 252881) (by decide +kernel) (by decide +kernel) seg18_255_0]
  change runWideMassSegs 1 19 1 4173864 4173864 ⟨3930553119590459564805882463290527, 15025923475978902373759919362⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_256_0 : evalWideMassSeg 1 19 4173864 269191 = ⟨3915308492679129627583149738828057, 14083239777552031423766810183⟩ := by decide +kernel
private theorem bin18_256 : certMass36 256 = 3915294409439352075551725972017874 := by
  refine certMass36_wide_eq (kFold := 1) (logW := 19) (fuel := 2) (L0 := 4173864) (L1 := 4443055) (ma := ⟨3915308492679129627583149738828057, 14083239777552031423766810183⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 269191) (by decide +kernel) (by decide +kernel) seg18_256_0]
  change runWideMassSegs 1 19 1 4443055 4443055 ⟨3915308492679129627583149738828057, 14083239777552031423766810183⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_257_0 : evalWideMassSeg 1 19 4443055 286553 = ⟨3893448341515874529232963228908495, 13203181112485924808285104383⟩ := by decide +kernel
private theorem bin18_257 : certMass36 257 = 3893435138334762043308154943804112 := by
  refine certMass36_wide_eq (kFold := 1) (logW := 19) (fuel := 2) (L0 := 4443055) (L1 := 4729608) (ma := ⟨3893448341515874529232963228908495, 13203181112485924808285104383⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 286553) (by decide +kernel) (by decide +kernel) seg18_257_0]
  change runWideMassSegs 1 19 1 4729608 4729608 ⟨3893448341515874529232963228908495, 13203181112485924808285104383⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

def expectedMassS04 : List Nat := [
  4087177603362330664101536858336064,
  4068567611104777774533718526413689,
  4068156618870134742133919079374804,
  4041836821134028129953358580349549,
  4007247190863470634519995941082377,
  4007578475654606761132280418993425,
  3986593212586012597027025129578363,
  3987612165222415378800180893861081,
  3960375423499651173827640692998459,
  3937753106656970024294983379574221,
  3930538093666983585903508703371165,
  3915294409439352075551725972017874,
  3893435138334762043308154943804112
]

theorem cert_MassS04 : evalMassShardRange 245 257 = expectedMassS04 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 245 13 = _
  unfold expectedMassS04
  refine evalMassShardRange_go_cons bin18_245 ?_
  refine evalMassShardRange_go_cons bin18_246 ?_
  refine evalMassShardRange_go_cons bin18_247 ?_
  refine evalMassShardRange_go_cons bin18_248 ?_
  refine evalMassShardRange_go_cons bin18_249 ?_
  refine evalMassShardRange_go_cons bin18_250 ?_
  refine evalMassShardRange_go_cons bin18_251 ?_
  refine evalMassShardRange_go_cons bin18_252 ?_
  refine evalMassShardRange_go_cons bin18_253 ?_
  refine evalMassShardRange_go_cons bin18_254 ?_
  refine evalMassShardRange_go_cons bin18_255 ?_
  refine evalMassShardRange_go_cons bin18_256 ?_
  refine evalMassShardRange_go_cons bin18_257 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
