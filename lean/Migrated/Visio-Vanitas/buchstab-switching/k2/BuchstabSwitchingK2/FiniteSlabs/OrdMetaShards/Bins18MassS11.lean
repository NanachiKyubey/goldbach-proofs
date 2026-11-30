import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_302_0 : evalWideMassSeg 6 20 73983512 1048576 = ⟨747235340043144795545169528517438, 5118512466338838260847752494⟩ := by decide +kernel
private theorem seg18_302_1 : evalWideMassSeg 6 20 75032088 1048576 = ⟨735475634280397445861973825205438, 4985206050985182311682304737⟩ := by decide +kernel
private theorem seg18_302_2 : evalWideMassSeg 6 20 76080664 1048576 = ⟨726170215405173052171204252048160, 4853169677939480919034988559⟩ := by decide +kernel
private theorem seg18_302_3 : evalWideMassSeg 6 20 77129240 1048576 = ⟨716935233046390730762293167696518, 4727168172522419338184349155⟩ := by decide +kernel
private theorem seg18_302_4 : evalWideMassSeg 6 20 78177816 577223 = ⟨389628363929454847554384639941043, 2543632261784404091400908227⟩ := by decide +kernel
private theorem bin18_302 : certMass36 302 = 3315422559015931301570104263105425 := by
  refine certMass36_wide_eq (kFold := 6) (logW := 20) (fuel := 6) (L0 := 73983512) (L1 := 78755039) (ma := ⟨3315444786704560871895025413408597, 22227688629570324921150303172⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_302_0]
  change runWideMassSegs 6 20 5 75032088 78755039 ⟨747235340043144795545169528517438, 5118512466338838260847752494⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_302_1]
  change runWideMassSegs 6 20 4 76080664 78755039 ⟨1482710974323542241407143353722876, 10103718517324020572530057231⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_302_2]
  change runWideMassSegs 6 20 3 77129240 78755039 ⟨2208881189728715293578347605771036, 14956888195263501491565045790⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_302_3]
  change runWideMassSegs 6 20 2 78177816 78755039 ⟨2925816422775106024340640773467554, 19684056367785920829749394945⟩ = _
  rw [runWideMassSegs_step (W := 577223) (by decide +kernel) (by decide +kernel) seg18_302_4]
  change runWideMassSegs 6 20 1 78755039 78755039 ⟨3315444786704560871895025413408597, 22227688629570324921150303172⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

private theorem seg18_303_0 : evalWideMassSeg 6 20 78755039 1048576 = ⟨699521396137242454829527142734570, 4521499598000209626093080490⟩ := by decide +kernel
private theorem seg18_303_1 : evalWideMassSeg 6 20 79803615 1048576 = ⟨691063250236161887480982037208298, 4384952544340895657846713099⟩ := by decide +kernel
private theorem seg18_303_2 : evalWideMassSeg 6 20 80852191 1048576 = ⟨682159691649177166220089487484541, 4285014482916365187821799537⟩ := by decide +kernel
private theorem seg18_303_3 : evalWideMassSeg 6 20 81900767 1048576 = ⟨671135568638692233845048049749161, 4159332216608068962819029514⟩ := by decide +kernel
private theorem seg18_303_4 : evalWideMassSeg 6 20 82949343 884960 = ⟨561389420687331700204705836421232, 3448548264453557977307334740⟩ := by decide +kernel
private theorem bin18_303 : certMass36 303 = 3305248528001499123482940665640422 := by
  refine certMass36_wide_eq (kFold := 6) (logW := 20) (fuel := 6) (L0 := 78755039) (L1 := 83834303) (ma := ⟨3305269327348605442580352553597802, 20799347106319097411887957380⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_303_0]
  change runWideMassSegs 6 20 5 79803615 83834303 ⟨699521396137242454829527142734570, 4521499598000209626093080490⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_303_1]
  change runWideMassSegs 6 20 4 80852191 83834303 ⟨1390584646373404342310509179942868, 8906452142341105283939793589⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_303_2]
  change runWideMassSegs 6 20 3 81900767 83834303 ⟨2072744338022581508530598667427409, 13191466625257470471761593126⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_303_3]
  change runWideMassSegs 6 20 2 82949343 83834303 ⟨2743879906661273742375646717176570, 17350798841865539434580622640⟩ = _
  rw [runWideMassSegs_step (W := 884960) (by decide +kernel) (by decide +kernel) seg18_303_4]
  change runWideMassSegs 6 20 1 83834303 83834303 ⟨3305269327348605442580352553597802, 20799347106319097411887957380⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

def expectedMassS11 : List Nat := [
  3315422559015931301570104263105425,
  3305248528001499123482940665640422
]

theorem cert_MassS11 : evalMassShardRange 302 303 = expectedMassS11 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 302 2 = _
  unfold expectedMassS11
  refine evalMassShardRange_go_cons bin18_302 ?_
  refine evalMassShardRange_go_cons bin18_303 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
