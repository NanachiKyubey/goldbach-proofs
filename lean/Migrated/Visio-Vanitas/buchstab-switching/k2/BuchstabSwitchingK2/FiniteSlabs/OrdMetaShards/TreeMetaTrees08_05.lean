import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr01
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr02
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr03
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr04
import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaRel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore
open BuchstabSwitchingK2.FiniteSlabs

private def plan_TreeMetaTrees08_05 : PlanTree := (PlanTree.push 0 [] brBD_0 (PlanTree.push 1 dl0 brBD_1 (PlanTree.push 2 dl2 brBD_2 (PlanTree.push 3 dl8 brBD_4 (PlanTree.push 4 dl51 brBD_7 (PlanTree.push 5 dl73 brBD_16 (PlanTree.push 6 dl84 brBD_29 (PlanTree.push 7 dl86 brBD_46 (PlanTree.push 8 dl65 brBD_64 (PlanTree.push 9 dl88 brBD_89 (PlanTree.push 10 dl99 brBD_115 (PlanTree.push 11 dl90 brBD_144 (PlanTree.push 12 dl92 brBD_174 (PlanTree.push 13 dl97 brBD_205 (PlanTree.check 182727692074592841441 1383528562089188883469 93228848651779582930 679429587710827542685 4172430027676742709296586908531223815148603127721258929679371066684061006734022133603843903869171705770778940914693157385161843783940540406613478065790788123669577270148354795613763169232410298368227052041507408507439714168692982007923857319545438001038524209466614969396050788352 228 PlanTree.done) PlanTree.done) PlanTree.done) PlanTree.done) PlanTree.done) PlanTree.done) PlanTree.done) PlanTree.done) PlanTree.done) PlanTree.done) (PlanTree.push 4 dl6 brBD_8 (PlanTree.push 5 dl10 brBD_9 (PlanTree.check 20120833333333333910 96656560654311400894 10297222222222222628 46696063504134395935 9202328462387419561144413260845492499588683908338258276049394260370715604411905082392576 9 PlanTree.done) PlanTree.done) PlanTree.done)) PlanTree.done) PlanTree.done) PlanTree.done) PlanTree.done)
private theorem plan_TreeMetaTrees08_05_ok : checkPlanRel PState.rootInit plan_TreeMetaTrees08_05 = true := by decide +kernel
private theorem plan_TreeMetaTrees08_05_holds : PlanBoundsHold [] plan_TreeMetaTrees08_05 :=
  checkPlanRel_sound (⟨brSpec_0, ⟨brSpec_1, ⟨brSpec_2, ⟨brSpec_4, ⟨brSpec_7, ⟨brSpec_16, ⟨brSpec_29, ⟨brSpec_46, ⟨brSpec_64, ⟨brSpec_89, ⟨brSpec_115, ⟨brSpec_144, ⟨brSpec_174, ⟨brSpec_205, trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, ⟨brSpec_8, ⟨brSpec_9, trivial, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩) plan_TreeMetaTrees08_05_ok
theorem bounds_d45 : TreeBounds d45 182727692074592841441 1383528562089188883469 93228848651779582930 679429587710827542685 4172430027676742709296586908531223815148603127721258929679371066684061006734022133603843903869171705770778940914693157385161843783940540406613478065790788123669577270148354795613763169232410298368227052041507408507439714168692982007923857319545438001038524209466614969396050788352 228 := plan_TreeMetaTrees08_05_holds.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
theorem bounds_d6 : TreeBounds d6 20120833333333333910 96656560654311400894 10297222222222222628 46696063504134395935 9202328462387419561144413260845492499588683908338258276049394260370715604411905082392576 9 := plan_TreeMetaTrees08_05_holds.1.1.1.1.2.1.1.1

end BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore
