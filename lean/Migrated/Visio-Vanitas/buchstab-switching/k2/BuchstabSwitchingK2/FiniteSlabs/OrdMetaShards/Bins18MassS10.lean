import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_298_0 : evalWideMassSeg 5 20 57618417 1048576 = ⟨971510272838177140374771832731826, 4265432699080858121323885033⟩ := by decide +kernel
private theorem seg18_298_1 : evalWideMassSeg 5 20 58666993 1048576 = ⟨951103947752742801559793013042311, 4104080475763418525444244027⟩ := by decide +kernel
private theorem seg18_298_2 : evalWideMassSeg 5 20 59715569 1048576 = ⟨935392422691619608143510582457618, 3968192106626284951163647529⟩ := by decide +kernel
private theorem seg18_298_3 : evalWideMassSeg 5 20 60764145 570341 = ⟨500929692311145243438356735417413, 2090264101453714319648688128⟩ := by decide +kernel
private theorem bin18_298 : certMass36 298 = 3358921907624301869240514583184451 := by
  refine certMass36_wide_eq (kFold := 5) (logW := 20) (fuel := 5) (L0 := 57618417) (L1 := 61334486) (ma := ⟨3358936335593684793516432163649168, 14427969382924275917580464717⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_298_0]
  change runWideMassSegs 5 20 4 58666993 61334486 ⟨971510272838177140374771832731826, 4265432699080858121323885033⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_298_1]
  change runWideMassSegs 5 20 3 59715569 61334486 ⟨1922614220590919941934564845774137, 8369513174844276646768129060⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_298_2]
  change runWideMassSegs 5 20 2 60764145 61334486 ⟨2858006643282539550078075428231755, 12337705281470561597931776589⟩ = _
  rw [runWideMassSegs_step (W := 570341) (by decide +kernel) (by decide +kernel) seg18_298_3]
  change runWideMassSegs 5 20 1 61334486 61334486 ⟨3358936335593684793516432163649168, 14427969382924275917580464717⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_299_0 : evalWideMassSeg 5 20 61334486 1048576 = ⟨911312191739971474931660676367421, 3762911090819497740698136890⟩ := by decide +kernel
private theorem seg18_299_1 : evalWideMassSeg 5 20 62383062 1048576 = ⟨894140709343220320697060794394159, 3642540471865807544045191842⟩ := by decide +kernel
private theorem seg18_299_2 : evalWideMassSeg 5 20 63431638 1048576 = ⟨879279891296461372229054585112076, 3510087950810894927978512244⟩ := by decide +kernel
private theorem seg18_299_3 : evalWideMassSeg 5 20 64480214 810006 = ⟨667132642553648982454718005554545, 2623524341319076850232455975⟩ := by decide +kernel
private theorem bin18_299 : certMass36 299 = 3351851895869447335035431107131250 := by
  refine certMass36_wide_eq (kFold := 5) (logW := 20) (fuel := 5) (L0 := 61334486) (L1 := 65290220) (ma := ⟨3351865434933302150312494061428201, 13539063854815277062954296951⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_299_0]
  change runWideMassSegs 5 20 4 62383062 65290220 ⟨911312191739971474931660676367421, 3762911090819497740698136890⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_299_1]
  change runWideMassSegs 5 20 3 63431638 65290220 ⟨1805452901083191795628721470761580, 7405451562685305284743328732⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_299_2]
  change runWideMassSegs 5 20 2 64480214 65290220 ⟨2684732792379653167857776055873656, 10915539513496200212721840976⟩ = _
  rw [runWideMassSegs_step (W := 810006) (by decide +kernel) (by decide +kernel) seg18_299_3]
  change runWideMassSegs 5 20 1 65290220 65290220 ⟨3351865434933302150312494061428201, 13539063854815277062954296951⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_300_0 : evalWideMassSeg 5 20 65290220 1048576 = ⟨852435613571921242882635352545823, 3313236230567530165461812229⟩ := by decide +kernel
private theorem seg18_300_1 : evalWideMassSeg 5 20 66338796 1048576 = ⟨837902582444872650244475027674724, 3205019793972147549726281476⟩ := by decide +kernel
private theorem seg18_300_2 : evalWideMassSeg 5 20 67387372 1048576 = ⟨824471980827297524857038015803926, 3097829375340854156973795365⟩ := by decide +kernel
private theorem seg18_300_3 : evalWideMassSeg 5 20 68435948 1048576 = ⟨810405995860204771045502697132002, 2999004027094899959711183032⟩ := by decide +kernel
private theorem seg18_300_4 : evalWideMassSeg 5 20 69484524 16554 = ⟨12994208658355304239094529231832, 47165185803559830162421404⟩ := by decide +kernel
private theorem bin18_300 : certMass36 300 = 3338197719108038714277083586894801 := by
  refine certMass36_wide_eq (kFold := 5) (logW := 20) (fuel := 6) (L0 := 65290220) (L1 := 69501078) (ma := ⟨3338210381362651493268745622388307, 12662254612778991662035493506⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_300_0]
  change runWideMassSegs 5 20 5 66338796 69501078 ⟨852435613571921242882635352545823, 3313236230567530165461812229⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_300_1]
  change runWideMassSegs 5 20 4 67387372 69501078 ⟨1690338196016793893127110380220547, 6518256024539677715188093705⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_300_2]
  change runWideMassSegs 5 20 3 68435948 69501078 ⟨2514810176844091417984148396024473, 9616085399880531872161889070⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_300_3]
  change runWideMassSegs 5 20 2 69484524 69501078 ⟨3325216172704296189029651093156475, 12615089426975431831873072102⟩ = _
  rw [runWideMassSegs_step (W := 16554) (by decide +kernel) (by decide +kernel) seg18_300_4]
  change runWideMassSegs 5 20 1 69501078 69501078 ⟨3338210381362651493268745622388307, 12662254612778991662035493506⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_301_0 : evalWideMassSeg 6 20 69501078 1048576 = ⟨797102371076959446062757377578787, 5817531973807566126039580926⟩ := by decide +kernel
private theorem seg18_301_1 : evalWideMassSeg 6 20 70549654 1048576 = ⟨787440290920170539560145844211585, 5659937139862889919128324263⟩ := by decide +kernel
private theorem seg18_301_2 : evalWideMassSeg 6 20 71598230 1048576 = ⟨774081667003043880509846703791036, 5485416323771720004782164776⟩ := by decide +kernel
private theorem seg18_301_3 : evalWideMassSeg 6 20 72646806 1048576 = ⟨763121445847320201880880636881184, 5325881670288981653996625203⟩ := by decide +kernel
private theorem seg18_301_4 : evalWideMassSeg 6 20 73695382 288130 = ⟨207478776511587870552437551197723, 1437032926119963318455310623⟩ := by decide +kernel
private theorem bin18_301 : certMass36 301 = 3329200825559048087445045711654524 := by
  refine certMass36_wide_eq (kFold := 6) (logW := 20) (fuel := 6) (L0 := 69501078) (L1 := 73983512) (ma := ⟨3329224551359081938566068113660315, 23725800033851121022402005791⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_301_0]
  change runWideMassSegs 6 20 5 70549654 73983512 ⟨797102371076959446062757377578787, 5817531973807566126039580926⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_301_1]
  change runWideMassSegs 6 20 4 71598230 73983512 ⟨1584542661997129985622903221790372, 11477469113670456045167905189⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_301_2]
  change runWideMassSegs 6 20 3 72646806 73983512 ⟨2358624329000173866132749925581408, 16962885437442176049950069965⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_301_3]
  change runWideMassSegs 6 20 2 73695382 73983512 ⟨3121745774847494068013630562462592, 22288767107731157703946695168⟩ = _
  rw [runWideMassSegs_step (W := 288130) (by decide +kernel) (by decide +kernel) seg18_301_4]
  change runWideMassSegs 6 20 1 73983512 73983512 ⟨3329224551359081938566068113660315, 23725800033851121022402005791⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

def expectedMassS10 : List Nat := [
  3358921907624301869240514583184451,
  3351851895869447335035431107131250,
  3338197719108038714277083586894801,
  3329200825559048087445045711654524
]

theorem cert_MassS10 : evalMassShardRange 298 301 = expectedMassS10 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 298 4 = _
  unfold expectedMassS10
  refine evalMassShardRange_go_cons bin18_298 ?_
  refine evalMassShardRange_go_cons bin18_299 ?_
  refine evalMassShardRange_go_cons bin18_300 ?_
  refine evalMassShardRange_go_cons bin18_301 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
