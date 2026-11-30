import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_304_0 : evalWideMassSeg 6 20 83834303 1048576 = ⟨656955967854144373949102743010044, 3978184627941993886624411690⟩ := by decide +kernel
private theorem seg18_304_1 : evalWideMassSeg 6 20 84882879 1048576 = ⟨648415753641402267095013934553560, 3888771507759722929949246530⟩ := by decide +kernel
private theorem seg18_304_2 : evalWideMassSeg 6 20 85931455 1048576 = ⟨639257374974223909100303147201706, 3771622207195019926142315880⟩ := by decide +kernel
private theorem seg18_304_3 : evalWideMassSeg 6 20 86980031 1048576 = ⟨631698347834505579584917402538391, 3694689738879180009039450518⟩ := by decide +kernel
private theorem seg18_304_4 : evalWideMassSeg 6 20 88028607 1048576 = ⟨624576548711413399049866588594673, 3607006281292098950410303906⟩ := by decide +kernel
private theorem seg18_304_5 : evalWideMassSeg 6 20 89077183 163967 = ⟨96076017879184465790735453602932, 549429211957411260053837796⟩ := by decide +kernel
private theorem bin18_304 : certMass36 304 = 3296960521191298969142977049934986 := by
  refine certMass36_wide_eq (kFold := 6) (logW := 20) (fuel := 7) (L0 := 83834303) (L1 := 89241150) (ma := ⟨3296980010894873994569939269501306, 19489703575025426962219566320⟩) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_304_0]
  change runWideMassSegs 6 20 6 84882879 89241150 ⟨656955967854144373949102743010044, 3978184627941993886624411690⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_304_1]
  change runWideMassSegs 6 20 5 85931455 89241150 ⟨1305371721495546641044116677563604, 7866956135701716816573658220⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_304_2]
  change runWideMassSegs 6 20 4 86980031 89241150 ⟨1944629096469770550144419824765310, 11638578342896736742715974100⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_304_3]
  change runWideMassSegs 6 20 3 88028607 89241150 ⟨2576327444304276129729337227303701, 15333268081775916751755424618⟩ = _
  rw [runWideMassSegs_step (W := 1048576) (by decide +kernel) (by decide +kernel) seg18_304_4]
  change runWideMassSegs 6 20 2 89077183 89241150 ⟨3200903993015689528779203815898374, 18940274363068015702165728524⟩ = _
  rw [runWideMassSegs_step (W := 163967) (by decide +kernel) (by decide +kernel) seg18_304_5]
  change runWideMassSegs 6 20 1 89241150 89241150 ⟨3296980010894873994569939269501306, 19489703575025426962219566320⟩ = _
  exact runWideMassSegs_done (by decide +kernel)

def expectedMassS12 : List Nat := [
  3296960521191298969142977049934986
]

theorem cert_MassS12 : evalMassShardRange 304 304 = expectedMassS12 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 304 1 = _
  unfold expectedMassS12
  refine evalMassShardRange_go_cons bin18_304 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
