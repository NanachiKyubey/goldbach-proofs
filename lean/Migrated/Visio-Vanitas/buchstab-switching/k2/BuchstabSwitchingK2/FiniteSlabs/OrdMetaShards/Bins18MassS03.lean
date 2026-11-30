import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_238_0 : evalExactMassSeg 1355055 65536 = 3191513910499855228230629093494128 := by decide +kernel
private theorem seg18_238_1 : evalExactMassSeg 1420591 21858 = 1017494219807216193652562212283389 := by decide +kernel
private theorem bin18_238 : certMass36 238 = 4209008130307071421883191305777517 := by
  refine certMass36_exact_eq (fuel := 3) (L0 := 1355055) (L1 := 1442449) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_238_0]
  change runExactMassSegs 2 1420591 1442449 3191513910499855228230629093494128 = _
  rw [runExactMassSegs_step (W := 21858) (by decide +kernel) (by decide +kernel) seg18_238_1]
  change runExactMassSegs 1 1442449 1442449 4209008130307071421883191305777517 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_239_0 : evalExactMassSeg 1442449 65536 = 2978250174402271175972175524383661 := by decide +kernel
private theorem seg18_239_1 : evalExactMassSeg 1507985 27494 = 1194693994995446440914211792430116 := by decide +kernel
private theorem bin18_239 : certMass36 239 = 4172944169397717616886387316813777 := by
  refine certMass36_exact_eq (fuel := 3) (L0 := 1442449) (L1 := 1535479) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_239_0]
  change runExactMassSegs 2 1507985 1535479 2978250174402271175972175524383661 = _
  rw [runExactMassSegs_step (W := 27494) (by decide +kernel) (by decide +kernel) seg18_239_1]
  change runExactMassSegs 1 1535479 1535479 4172944169397717616886387316813777 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_240_0 : evalExactMassSeg 1535479 65536 = 2815974661495205299077728012722867 := by decide +kernel
private theorem seg18_240_1 : evalExactMassSeg 1601015 33494 = 1390579146045059455374381781754744 := by decide +kernel
private theorem bin18_240 : certMass36 240 = 4206553807540264754452109794477611 := by
  refine certMass36_exact_eq (fuel := 3) (L0 := 1535479) (L1 := 1634509) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_240_0]
  change runExactMassSegs 2 1601015 1634509 2815974661495205299077728012722867 = _
  rw [runExactMassSegs_step (W := 33494) (by decide +kernel) (by decide +kernel) seg18_240_1]
  change runExactMassSegs 1 1634509 1634509 4206553807540264754452109794477611 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_241_0 : evalExactMassSeg 1634509 65536 = 2605742994074782432077393811278566 := by decide +kernel
private theorem seg18_241_1 : evalExactMassSeg 1700045 39880 = 1538367771859592089351519455263056 := by decide +kernel
private theorem bin18_241 : certMass36 241 = 4144110765934374521428913266541622 := by
  refine certMass36_exact_eq (fuel := 3) (L0 := 1634509) (L1 := 1739925) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_241_0]
  change runExactMassSegs 2 1700045 1739925 2605742994074782432077393811278566 = _
  rw [runExactMassSegs_step (W := 39880) (by decide +kernel) (by decide +kernel) seg18_241_1]
  change runExactMassSegs 1 1739925 1739925 4144110765934374521428913266541622 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_242_0 : evalExactMassSeg 1739925 65536 = 2438331102729952842908631172869998 := by decide +kernel
private theorem seg18_242_1 : evalExactMassSeg 1805461 46680 = 1697065205224102405646018605475077 := by decide +kernel
private theorem bin18_242 : certMass36 242 = 4135396307954055248554649778345075 := by
  refine certMass36_exact_eq (fuel := 3) (L0 := 1739925) (L1 := 1852141) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_242_0]
  change runExactMassSegs 2 1805461 1852141 2438331102729952842908631172869998 = _
  rw [runExactMassSegs_step (W := 46680) (by decide +kernel) (by decide +kernel) seg18_242_1]
  change runExactMassSegs 1 1852141 1852141 4135396307954055248554649778345075 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_243_0 : evalExactMassSeg 1852141 65536 = 2295554672456993220337008987627576 := by decide +kernel
private theorem seg18_243_1 : evalExactMassSeg 1917677 53917 = 1831019920259411477246825209031299 := by decide +kernel
private theorem bin18_243 : certMass36 243 = 4126574592716404697583834196658875 := by
  refine certMass36_exact_eq (fuel := 3) (L0 := 1852141) (L1 := 1971594) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_243_0]
  change runExactMassSegs 2 1917677 1971594 2295554672456993220337008987627576 = _
  rw [runExactMassSegs_step (W := 53917) (by decide +kernel) (by decide +kernel) seg18_243_1]
  change runExactMassSegs 1 1971594 1971594 4126574592716404697583834196658875 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_244_0 : evalExactMassSeg 1971594 65536 = 2148862883760960646800287267097427 := by decide +kernel
private theorem seg18_244_1 : evalExactMassSeg 2037130 61621 = 1954440557152739569463734155514552 := by decide +kernel
private theorem bin18_244 : certMass36 244 = 4103303440913700216264021422611979 := by
  refine certMass36_exact_eq (fuel := 3) (L0 := 1971594) (L1 := 2098751) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_244_0]
  change runExactMassSegs 2 2037130 2098751 2148862883760960646800287267097427 = _
  rw [runExactMassSegs_step (W := 61621) (by decide +kernel) (by decide +kernel) seg18_244_1]
  change runExactMassSegs 1 2098751 2098751 4103303440913700216264021422611979 = _
  exact runExactMassSegs_done (by decide +kernel)

def expectedMassS03 : List Nat := [
  4209008130307071421883191305777517,
  4172944169397717616886387316813777,
  4206553807540264754452109794477611,
  4144110765934374521428913266541622,
  4135396307954055248554649778345075,
  4126574592716404697583834196658875,
  4103303440913700216264021422611979
]

theorem cert_MassS03 : evalMassShardRange 238 244 = expectedMassS03 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 238 7 = _
  unfold expectedMassS03
  refine evalMassShardRange_go_cons bin18_238 ?_
  refine evalMassShardRange_go_cons bin18_239 ?_
  refine evalMassShardRange_go_cons bin18_240 ?_
  refine evalMassShardRange_go_cons bin18_241 ?_
  refine evalMassShardRange_go_cons bin18_242 ?_
  refine evalMassShardRange_go_cons bin18_243 ?_
  refine evalMassShardRange_go_cons bin18_244 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
