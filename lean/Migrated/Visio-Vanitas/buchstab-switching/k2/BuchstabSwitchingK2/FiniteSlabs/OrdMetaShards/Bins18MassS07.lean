import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_282_0 : evalWideMassSeg 3 19 21196631 524288 = ⟨1387848240163567913839845964741002, 4101479491059313963863050598⟩ := by decide +kernel
private theorem seg18_282_1 : evalWideMassSeg 3 19 21720919 524288 = ⟨1354205409707171296944467093476472, 3899403667023808637620051182⟩ := by decide +kernel
private theorem seg18_282_2 : evalWideMassSeg 3 19 22245207 318489 = ⟨808697482045070960319258038875978, 2284822618734868334009804343⟩ := by decide +kernel
private theorem bin18_282 : certMass36 282 = 3550740846210033353112635604187329 := by
  refine certMass36_wide_eq (kFold := 3) (logW := 19) (fuel := 4) (L0 := 21196631) (L1 := 22563696) (ma := ⟨3550751131915810171103571097093452, 10285705776817990935492906123⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_282_0]
  change runWideMassSegs 3 19 3 21720919 22563696 ⟨1387848240163567913839845964741002, 4101479491059313963863050598⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_282_1]
  change runWideMassSegs 3 19 2 22245207 22563696 ⟨2742053649870739210784313058217474, 8000883158083122601483101780⟩ = _
  rw [runWideMassSegs_step (W := 318489) (by decide +kernel) (by decide +kernel) seg18_282_2]
  change runWideMassSegs 3 19 1 22563696 22563696 ⟨3550751131915810171103571097093452, 10285705776817990935492906123⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_283_0 : evalWideMassSeg 3 19 22563696 524288 = ⟨1304837520756574901635865737938579, 3624249455799437003542025620⟩ := by decide +kernel
private theorem seg18_283_1 : evalWideMassSeg 3 19 23087984 524288 = ⟨1271420164039220994580294819644920, 3454920009279992022404870613⟩ := by decide +kernel
private theorem seg18_283_2 : evalWideMassSeg 3 19 23612272 406658 = ⟨963977858936237636578500927463429, 2567021780625679041154654754⟩ := by decide +kernel
private theorem bin18_283 : certMass36 283 = 3540225897540787827686594383495941 := by
  refine certMass36_wide_eq (kFold := 3) (logW := 19) (fuel := 4) (L0 := 22563696) (L1 := 24018930) (ma := ⟨3540235543732033532794661485046928, 9646191245705108067101550987⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_283_0]
  change runWideMassSegs 3 19 3 23087984 24018930 ⟨1304837520756574901635865737938579, 3624249455799437003542025620⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_283_1]
  change runWideMassSegs 3 19 2 23612272 24018930 ⟨2576257684795795896216160557583499, 7079169465079429025946896233⟩ = _
  rw [runWideMassSegs_step (W := 406658) (by decide +kernel) (by decide +kernel) seg18_283_2]
  change runWideMassSegs 3 19 1 24018930 24018930 ⟨3540235543732033532794661485046928, 9646191245705108067101550987⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_284_0 : evalWideMassSeg 4 19 24018930 524288 = ⟨1217640969029407429454017849381248, 6394329779800173700331919355⟩ := by decide +kernel
private theorem seg18_284_1 : evalWideMassSeg 4 19 24543218 524288 = ⟨1196129598118322823023324704456540, 6152794678841621247727055869⟩ := by decide +kernel
private theorem seg18_284_2 : evalWideMassSeg 4 19 25067506 500512 = ⟨1113607377217017710832847388857085, 5606209244593934096122622541⟩ := by decide +kernel
private theorem bin18_284 : certMass36 284 = 3527359791031044727581145761097108 := by
  refine certMass36_wide_eq (kFold := 4) (logW := 19) (fuel := 4) (L0 := 24018930) (L1 := 25568018) (ma := ⟨3527377944364747963310189942694873, 18153333703235729044181597765⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_284_0]
  change runWideMassSegs 4 19 3 24543218 25568018 ⟨1217640969029407429454017849381248, 6394329779800173700331919355⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_284_1]
  change runWideMassSegs 4 19 2 25067506 25568018 ⟨2413770567147730252477342553837788, 12547124458641794948058975224⟩ = _
  rw [runWideMassSegs_step (W := 500512) (by decide +kernel) (by decide +kernel) seg18_284_2]
  change runWideMassSegs 4 19 1 25568018 25568018 ⟨3527377944364747963310189942694873, 18153333703235729044181597765⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_285_0 : evalWideMassSeg 4 19 25568018 524288 = ⟨1143822540231952157087966915157350, 5632166573294616634617015786⟩ := by decide +kernel
private theorem seg18_285_1 : evalWideMassSeg 4 19 26092306 524288 = ⟨1118403418534220709514052777172521, 5401497525322340266599562010⟩ := by decide +kernel
private theorem seg18_285_2 : evalWideMassSeg 4 19 26616594 524288 = ⟨1093362610393906214739547082752217, 5176758712504783095226337626⟩ := by decide +kernel
private theorem seg18_285_3 : evalWideMassSeg 4 19 27140882 76131 = ⟨156666649971507123873683638960157, 730870410577018710438689328⟩ := by decide +kernel
private theorem bin18_285 : certMass36 285 = 3512238277838364506456543532437495 := by
  refine certMass36_wide_eq (kFold := 4) (logW := 19) (fuel := 5) (L0 := 25568018) (L1 := 27217013) (ma := ⟨3512255219131586205215250414042245, 16941293221698758706881604750⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_285_0]
  change runWideMassSegs 4 19 4 26092306 27217013 ⟨1143822540231952157087966915157350, 5632166573294616634617015786⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_285_1]
  change runWideMassSegs 4 19 3 26616594 27217013 ⟨2262225958766172866602019692329871, 11033664098616956901216577796⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_285_2]
  change runWideMassSegs 4 19 2 27140882 27217013 ⟨3355588569160079081341566775082088, 16210422811121739996442915422⟩ = _
  rw [runWideMassSegs_step (W := 76131) (by decide +kernel) (by decide +kernel) seg18_285_3]
  change runWideMassSegs 4 19 1 27217013 27217013 ⟨3512255219131586205215250414042245, 16941293221698758706881604750⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_286_0 : evalWideMassSeg 4 19 27217013 524288 = ⟨1070666151092002548896364838601603, 4977605788013311283927577021⟩ := by decide +kernel
private theorem seg18_286_1 : evalWideMassSeg 4 19 27741301 524288 = ⟨1049168213885226050415238967840596, 4770403749572449287704286257⟩ := by decide +kernel
private theorem seg18_286_2 : evalWideMassSeg 4 19 28265589 524288 = ⟨1032114649652046033886581751962752, 4607243816925047744523839344⟩ := by decide +kernel
private theorem seg18_286_3 : evalWideMassSeg 4 19 28789877 182483 = ⟨352203424391587199452037518688561, 1561155812731648291905143720⟩ := by decide +kernel
private theorem bin18_286 : certMass36 286 = 3504136522611694590193615016247170 := by
  refine certMass36_wide_eq (kFold := 4) (logW := 19) (fuel := 5) (L0 := 27217013) (L1 := 28972360) (ma := ⟨3504152439020861832650223077093512, 15916409167242456608060846342⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_286_0]
  change runWideMassSegs 4 19 4 27741301 28972360 ⟨1070666151092002548896364838601603, 4977605788013311283927577021⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_286_1]
  change runWideMassSegs 4 19 3 28265589 28972360 ⟨2119834364977228599311603806442199, 9748009537585760571631863278⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_286_2]
  change runWideMassSegs 4 19 2 28789877 28972360 ⟨3151949014629274633198185558404951, 14355253354510808316155702622⟩ = _
  rw [runWideMassSegs_step (W := 182483) (by decide +kernel) (by decide +kernel) seg18_286_3]
  change runWideMassSegs 4 19 1 28972360 28972360 ⟨3504152439020861832650223077093512, 15916409167242456608060846342⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_287_0 : evalWideMassSeg 4 19 28972360 524288 = ⟨1003294795524452612999875112102117, 4378487433014340893337493906⟩ := by decide +kernel
private theorem seg18_287_1 : evalWideMassSeg 4 19 29496648 524288 = ⟨982575806224737529682459277840907, 4201700110378213408363478231⟩ := by decide +kernel
private theorem seg18_287_2 : evalWideMassSeg 4 19 30020936 524288 = ⟨968223653751431003590060720253623, 4076219469660817929689037442⟩ := by decide +kernel
private theorem seg18_287_3 : evalWideMassSeg 4 19 30545224 295692 = ⟨534454097284227612714224507420577, 2211819455584922421127830698⟩ := by decide +kernel
private theorem bin18_287 : certMass36 287 = 3488533484558380120691967099776947 := by
  refine certMass36_wide_eq (kFold := 4) (logW := 19) (fuel := 5) (L0 := 28972360) (L1 := 30840916) (ma := ⟨3488548352784848758986619617617224, 14868226468638294652517840277⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_287_0]
  change runWideMassSegs 4 19 4 29496648 30840916 ⟨1003294795524452612999875112102117, 4378487433014340893337493906⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_287_1]
  change runWideMassSegs 4 19 3 30020936 30840916 ⟨1985870601749190142682334389943024, 8580187543392554301700972137⟩ = _
  rw [runWideMassSegs_step (W := 524288) (by decide +kernel) (by decide +kernel) seg18_287_2]
  change runWideMassSegs 4 19 2 30545224 30840916 ⟨2954094255500621146272395110196647, 12656407013053372231390009579⟩ = _
  rw [runWideMassSegs_step (W := 295692) (by decide +kernel) (by decide +kernel) seg18_287_3]
  change runWideMassSegs 4 19 1 30840916 30840916 ⟨3488548352784848758986619617617224, 14868226468638294652517840277⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

def expectedMassS07 : List Nat := [
  3550740846210033353112635604187329,
  3540225897540787827686594383495941,
  3527359791031044727581145761097108,
  3512238277838364506456543532437495,
  3504136522611694590193615016247170,
  3488533484558380120691967099776947
]

theorem cert_MassS07 : evalMassShardRange 282 287 = expectedMassS07 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 282 6 = _
  unfold expectedMassS07
  refine evalMassShardRange_go_cons bin18_282 ?_
  refine evalMassShardRange_go_cons bin18_283 ?_
  refine evalMassShardRange_go_cons bin18_284 ?_
  refine evalMassShardRange_go_cons bin18_285 ?_
  refine evalMassShardRange_go_cons bin18_286 ?_
  refine evalMassShardRange_go_cons bin18_287 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
