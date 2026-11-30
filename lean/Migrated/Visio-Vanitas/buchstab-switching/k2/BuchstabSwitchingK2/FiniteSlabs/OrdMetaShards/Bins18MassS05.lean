import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_258_0 : evalWideMassSeg 1 19 4729608 305033 = ⟨3879259669442185755836504965317945, 12342586394240091936689397583⟩ := by decide +kernel
private theorem bin18_258 : certMass36 258 = 3879247326855791515744568275920362 := by
  refine certMass36_wide_eq (kFold := 1) (logW := 19) (fuel := 2) (L0 := 4729608) (L1 := 5034641) (ma := ⟨3879259669442185755836504965317945, 12342586394240091936689397583⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 305033) (by decide +kernel) (by decide +kernel) seg18_258_0]
  change runWideMassSegs 1 19 1 5034641 5034641 ⟨3879259669442185755836504965317945, 12342586394240091936689397583⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_259_0 : evalWideMassSeg 1 19 5034641 324707 = ⟨3878120277444247542930257811252706, 11574121705362402030385310097⟩ := by decide +kernel
private theorem bin18_259 : certMass36 259 = 3878108703322542180528227425942609 := by
  refine certMass36_wide_eq (kFold := 1) (logW := 19) (fuel := 2) (L0 := 5034641) (L1 := 5359348) (ma := ⟨3878120277444247542930257811252706, 11574121705362402030385310097⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 324707) (by decide +kernel) (by decide +kernel) seg18_259_0]
  change runWideMassSegs 1 19 1 5359348 5359348 ⟨3878120277444247542930257811252706, 11574121705362402030385310097⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_260_0 : evalWideMassSeg 1 19 5359348 345648 = ⟨3846246678429519427989406622020572, 10788416634878058995623834379⟩ := by decide +kernel
private theorem bin18_260 : certMass36 260 = 3846235890012884549930410998186193 := by
  refine certMass36_wide_eq (kFold := 1) (logW := 19) (fuel := 2) (L0 := 5359348) (L1 := 5704996) (ma := ⟨3846246678429519427989406622020572, 10788416634878058995623834379⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 345648) (by decide +kernel) (by decide +kernel) seg18_260_0]
  change runWideMassSegs 1 19 1 5704996 5704996 ⟨3846246678429519427989406622020572, 10788416634878058995623834379⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_261_0 : evalWideMassSeg 1 19 5704996 367941 = ⟨3843926125635614271308321619816167, 10131919436707496649963114380⟩ := by decide +kernel
private theorem bin18_261 : certMass36 261 = 3843915993716177563811671656701787 := by
  refine certMass36_wide_eq (kFold := 1) (logW := 19) (fuel := 2) (L0 := 5704996) (L1 := 6072937) (ma := ⟨3843926125635614271308321619816167, 10131919436707496649963114380⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 367941) (by decide +kernel) (by decide +kernel) seg18_261_0]
  change runWideMassSegs 1 19 1 6072937 6072937 ⟨3843926125635614271308321619816167, 10131919436707496649963114380⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_262_0 : evalWideMassSeg 1 19 6072937 391670 = ⟨3825639370644216603375816412479384, 9459651435094539624148671680⟩ := by decide +kernel
private theorem bin18_262 : certMass36 262 = 3825629910992781508836192263807704 := by
  refine certMass36_wide_eq (kFold := 1) (logW := 19) (fuel := 2) (L0 := 6072937) (L1 := 6464607) (ma := ⟨3825639370644216603375816412479384, 9459651435094539624148671680⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 391670) (by decide +kernel) (by decide +kernel) seg18_262_0]
  change runWideMassSegs 1 19 1 6464607 6464607 ⟨3825639370644216603375816412479384, 9459651435094539624148671680⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_263_0 : evalWideMassSeg 1 19 6464607 416932 = ⟨3801511143786278091696025297993400, 8839685691792515769413347339⟩ := by decide +kernel
private theorem bin18_263 : certMass36 263 = 3801502304100586299180255884646061 := by
  refine certMass36_wide_eq (kFold := 1) (logW := 19) (fuel := 2) (L0 := 6464607) (L1 := 6881539) (ma := ⟨3801511143786278091696025297993400, 8839685691792515769413347339⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 416932) (by decide +kernel) (by decide +kernel) seg18_263_0]
  change runWideMassSegs 1 19 1 6881539 6881539 ⟨3801511143786278091696025297993400, 8839685691792515769413347339⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_264_0 : evalWideMassSeg 2 19 6881539 443821 = ⟨3794182900625347539000887917411715, 16854251759035051530119614144⟩ := by decide +kernel
private theorem bin18_264 : certMass36 264 = 3794166046373588503949357797797571 := by
  refine certMass36_wide_eq (kFold := 2) (logW := 19) (fuel := 2) (L0 := 6881539) (L1 := 7325360) (ma := ⟨3794182900625347539000887917411715, 16854251759035051530119614144⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 443821) (by decide +kernel) (by decide +kernel) seg18_264_0]
  change runWideMassSegs 2 19 1 7325360 7325360 ⟨3794182900625347539000887917411715, 16854251759035051530119614144⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_265_0 : evalWideMassSeg 2 19 7325360 472445 = ⟨3781465398948141322848509241187978, 15800937486558225511458997032⟩ := by decide +kernel
private theorem bin18_265 : certMass36 265 = 3781449598010654764622997782190946 := by
  refine certMass36_wide_eq (kFold := 2) (logW := 19) (fuel := 2) (L0 := 7325360) (L1 := 7797805) (ma := ⟨3781465398948141322848509241187978, 15800937486558225511458997032⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 472445) (by decide +kernel) (by decide +kernel) seg18_265_0]
  change runWideMassSegs 2 19 1 7797805 7797805 ⟨3781465398948141322848509241187978, 15800937486558225511458997032⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_266_0 : evalWideMassSeg 2 19 7797805 502915 = ⟨3762720937364302464543020704951104, 14737586321867051746067544565⟩ := by decide +kernel
private theorem bin18_266 : certMass36 266 = 3762706199777980597491274637406539 := by
  refine certMass36_wide_eq (kFold := 2) (logW := 19) (fuel := 2) (L0 := 7797805) (L1 := 8300720) (ma := ⟨3762720937364302464543020704951104, 14737586321867051746067544565⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 502915) (by decide +kernel) (by decide +kernel) seg18_266_0]
  change runWideMassSegs 2 19 1 8300720 8300720 ⟨3762720937364302464543020704951104, 14737586321867051746067544565⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_267_0 : evalWideMassSeg 2 19 8300720 524288 = ⟨3686722307829597207471412245513780, 13573809010362365871509971715⟩ := by decide +kernel
private theorem seg18_267_1 : evalWideMassSeg 2 19 8825008 11062 = ⟨73325461055575096793718634453261, 265437048668360664453083930⟩ := by decide +kernel
private theorem bin18_267 : certMass36 267 = 3760033929639113273538594916911396 := by
  refine certMass36_wide_eq (kFold := 2) (logW := 19) (fuel := 3) (L0 := 8300720) (L1 := 8836070) (ma := ⟨3760047768885172304265130879967041, 13839246059030726535963055645⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_267_0]
  change runWideMassSegs 2 19 2 8825008 8836070 ⟨3686722307829597207471412245513780, 13573809010362365871509971715⟩ = _
  rw [runWideMassSegs_step (W := 11062) (by decide +kernel) (by decide +kernel) seg18_267_1]
  change runWideMassSegs 2 19 1 8836070 8836070 ⟨3760047768885172304265130879967041, 13839246059030726535963055645⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_268_0 : evalWideMassSeg 2 19 8836070 524288 = ⟨3444903292591532946009851113249508, 11934170809820677474379362193⟩ := by decide +kernel
private theorem seg18_268_1 : evalWideMassSeg 2 19 9360358 45590 = ⟨290741955624136154634051373233685, 981006928745320613375797356⟩ := by decide +kernel
private theorem bin18_268 : certMass36 268 = 3735632333037930534645814731323644 := by
  refine certMass36_wide_eq (kFold := 2) (logW := 19) (fuel := 3) (L0 := 8836070) (L1 := 9405948) (ma := ⟨3735645248215669100643902486483193, 12915177738565998087755159549⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_268_0]
  change runWideMassSegs 2 19 2 9360358 9405948 ⟨3444903292591532946009851113249508, 11934170809820677474379362193⟩ = _
  rw [runWideMassSegs_step (W := 45590) (by decide +kernel) (by decide +kernel) seg18_268_1]
  change runWideMassSegs 2 19 1 9405948 9405948 ⟨3735645248215669100643902486483193, 12915177738565998087755159549⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_269_0 : evalWideMassSeg 2 19 9405948 524288 = ⟨3232167493378138049420821747883557, 10552120836966949939542410992⟩ := by decide +kernel
private theorem seg18_269_1 : evalWideMassSeg 2 19 9930236 82344 = ⟨492010551815076161071318106266293, 1557105045271772543855276099⟩ := by decide +kernel
private theorem bin18_269 : certMass36 269 = 3724165935967331971769656456462759 := by
  refine certMass36_wide_eq (kFold := 2) (logW := 19) (fuel := 3) (L0 := 9405948) (L1 := 10012580) (ma := ⟨3724178045193214210492139854149850, 12109225882238722483397687091⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_269_0]
  change runWideMassSegs 2 19 2 9930236 10012580 ⟨3232167493378138049420821747883557, 10552120836966949939542410992⟩ = _
  rw [runWideMassSegs_step (W := 82344) (by decide +kernel) (by decide +kernel) seg18_269_1]
  change runWideMassSegs 2 19 1 10012580 10012580 ⟨3724178045193214210492139854149850, 12109225882238722483397687091⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_270_0 : evalWideMassSeg 2 19 10012580 524288 = ⟨3030325109274334709420804530385834, 9283910304010264078451436717⟩ := by decide +kernel
private theorem seg18_270_1 : evalWideMassSeg 2 19 10536868 121467 = ⟨678258124429124592947105508964157, 2013735304334774141882497435⟩ := by decide +kernel
private theorem bin18_270 : certMass36 270 = 3708571936057850957329689705415839 := by
  refine certMass36_wide_eq (kFold := 2) (logW := 19) (fuel := 3) (L0 := 10012580) (L1 := 10658335) (ma := ⟨3708583233703459302367910039349991, 11297645608345038220333934152⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_270_0]
  change runWideMassSegs 2 19 2 10536868 10658335 ⟨3030325109274334709420804530385834, 9283910304010264078451436717⟩ = _
  rw [runWideMassSegs_step (W := 121467) (by decide +kernel) (by decide +kernel) seg18_270_1]
  change runWideMassSegs 2 19 1 10658335 10658335 ⟨3708583233703459302367910039349991, 11297645608345038220333934152⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_271_0 : evalWideMassSeg 2 19 10658335 524288 = ⟨2838333651205011623086012244296929, 8205756588460447842268820598⟩ := by decide +kernel
private theorem seg18_271_1 : evalWideMassSeg 2 19 11182623 163116 = ⟨856263233278446413526551862943422, 2402093936048346621208465399⟩ := by decide +kernel
private theorem bin18_271 : certMass36 271 = 3694586276632933527818100629954354 := by
  refine certMass36_wide_eq (kFold := 2) (logW := 19) (fuel := 3) (L0 := 10658335) (L1 := 11345739) (ma := ⟨3694596884483458036612564107240351, 10607850524508794463477285997⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_271_0]
  change runWideMassSegs 2 19 2 11182623 11345739 ⟨2838333651205011623086012244296929, 8205756588460447842268820598⟩ = _
  rw [runWideMassSegs_step (W := 163116) (by decide +kernel) (by decide +kernel) seg18_271_1]
  change runWideMassSegs 2 19 1 11345739 11345739 ⟨3694596884483458036612564107240351, 10607850524508794463477285997⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_272_0 : evalWideMassSeg 2 19 11345739 524288 = ⟨2663432945865211080739105353643665, 7224714253178859264440431342⟩ := by decide +kernel
private theorem seg18_272_1 : evalWideMassSeg 2 19 11870027 207449 = ⟨1019382692531929099542525430777452, 2675892372553428964181201253⟩ := by decide +kernel
private theorem bin18_272 : certMass36 272 = 3682805737790514447993402162788522 := by
  refine certMass36_wide_eq (kFold := 2) (logW := 19) (fuel := 3) (L0 := 11345739) (L1 := 12077476) (ma := ⟨3682815638397140180281630784421117, 9900606625732288228621632595⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_272_0]
  change runWideMassSegs 2 19 2 11870027 12077476 ⟨2663432945865211080739105353643665, 7224714253178859264440431342⟩ = _
  rw [runWideMassSegs_step (W := 207449) (by decide +kernel) (by decide +kernel) seg18_272_1]
  change runWideMassSegs 2 19 1 12077476 12077476 ⟨3682815638397140180281630784421117, 9900606625732288228621632595⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

def expectedMassS05 : List Nat := [
  3879247326855791515744568275920362,
  3878108703322542180528227425942609,
  3846235890012884549930410998186193,
  3843915993716177563811671656701787,
  3825629910992781508836192263807704,
  3801502304100586299180255884646061,
  3794166046373588503949357797797571,
  3781449598010654764622997782190946,
  3762706199777980597491274637406539,
  3760033929639113273538594916911396,
  3735632333037930534645814731323644,
  3724165935967331971769656456462759,
  3708571936057850957329689705415839,
  3694586276632933527818100629954354,
  3682805737790514447993402162788522
]

theorem cert_MassS05 : evalMassShardRange 258 272 = expectedMassS05 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 258 15 = _
  unfold expectedMassS05
  refine evalMassShardRange_go_cons bin18_258 ?_
  refine evalMassShardRange_go_cons bin18_259 ?_
  refine evalMassShardRange_go_cons bin18_260 ?_
  refine evalMassShardRange_go_cons bin18_261 ?_
  refine evalMassShardRange_go_cons bin18_262 ?_
  refine evalMassShardRange_go_cons bin18_263 ?_
  refine evalMassShardRange_go_cons bin18_264 ?_
  refine evalMassShardRange_go_cons bin18_265 ?_
  refine evalMassShardRange_go_cons bin18_266 ?_
  refine evalMassShardRange_go_cons bin18_267 ?_
  refine evalMassShardRange_go_cons bin18_268 ?_
  refine evalMassShardRange_go_cons bin18_269 ?_
  refine evalMassShardRange_go_cons bin18_270 ?_
  refine evalMassShardRange_go_cons bin18_271 ?_
  refine evalMassShardRange_go_cons bin18_272 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
