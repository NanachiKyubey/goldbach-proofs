import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_226_0 : evalExactMassSeg 640083 41282 = 4417201421531632889754238494730738 := by decide +kernel
private theorem bin18_226 : certMass36 226 = 4417201421531632889754238494730738 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 640083) (L1 := 681365) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 41282) (by decide +kernel) (by decide +kernel) seg18_226_0]
  change runExactMassSegs 1 681365 681365 4417201421531632889754238494730738 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_227_0 : evalExactMassSeg 681365 43944 = 4423216005166847704968678196820653 := by decide +kernel
private theorem bin18_227 : certMass36 227 = 4423216005166847704968678196820653 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 681365) (L1 := 725309) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 43944) (by decide +kernel) (by decide +kernel) seg18_227_0]
  change runExactMassSegs 1 725309 725309 4423216005166847704968678196820653 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_228_0 : evalExactMassSeg 725309 46778 = 4393091379829859393281416544278310 := by decide +kernel
private theorem bin18_228 : certMass36 228 = 4393091379829859393281416544278310 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 725309) (L1 := 772087) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 46778) (by decide +kernel) (by decide +kernel) seg18_228_0]
  change runExactMassSegs 1 772087 772087 4393091379829859393281416544278310 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_229_0 : evalExactMassSeg 772087 49796 = 4360572213687617211810511960870553 := by decide +kernel
private theorem bin18_229 : certMass36 229 = 4360572213687617211810511960870553 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 772087) (L1 := 821883) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 49796) (by decide +kernel) (by decide +kernel) seg18_229_0]
  change runExactMassSegs 1 821883 821883 4360572213687617211810511960870553 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_230_0 : evalExactMassSeg 821883 53006 = 4360497197873895813323974140089596 := by decide +kernel
private theorem bin18_230 : certMass36 230 = 4360497197873895813323974140089596 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 821883) (L1 := 874889) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 53006) (by decide +kernel) (by decide +kernel) seg18_230_0]
  change runExactMassSegs 1 874889 874889 4360497197873895813323974140089596 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_231_0 : evalExactMassSeg 874889 56426 = 4339391197736040727828598633420179 := by decide +kernel
private theorem bin18_231 : certMass36 231 = 4339391197736040727828598633420179 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 874889) (L1 := 931315) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 56426) (by decide +kernel) (by decide +kernel) seg18_231_0]
  change runExactMassSegs 1 931315 931315 4339391197736040727828598633420179 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_232_0 : evalExactMassSeg 931315 60065 = 4317918442460109847743898285096513 := by decide +kernel
private theorem bin18_232 : certMass36 232 = 4317918442460109847743898285096513 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 931315) (L1 := 991380) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 60065) (by decide +kernel) (by decide +kernel) seg18_232_0]
  change runExactMassSegs 1 991380 991380 4317918442460109847743898285096513 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_233_0 : evalExactMassSeg 991380 63938 = 4311753940117880294676578521292510 := by decide +kernel
private theorem bin18_233 : certMass36 233 = 4311753940117880294676578521292510 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 991380) (L1 := 1055318) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 63938) (by decide +kernel) (by decide +kernel) seg18_233_0]
  change runExactMassSegs 1 1055318 1055318 4311753940117880294676578521292510 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_234_0 : evalExactMassSeg 1055318 65536 = 4122928939661539094807540456796281 := by decide +kernel
private theorem seg18_234_1 : evalExactMassSeg 1120854 2526 = 151941159089984540541203718988994 := by decide +kernel
private theorem bin18_234 : certMass36 234 = 4274870098751523635348744175785275 := by
  refine certMass36_exact_eq (fuel := 3) (L0 := 1055318) (L1 := 1123380) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_234_0]
  change runExactMassSegs 2 1120854 1123380 4122928939661539094807540456796281 = _
  rw [runExactMassSegs_step (W := 2526) (by decide +kernel) (by decide +kernel) seg18_234_1]
  change runExactMassSegs 1 1123380 1123380 4274870098751523635348744175785275 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_235_0 : evalExactMassSeg 1123380 65536 = 3857347836039012253748855939515000 := by decide +kernel
private theorem seg18_235_1 : evalExactMassSeg 1188916 6916 = 402548350343304200501294299282208 := by decide +kernel
private theorem bin18_235 : certMass36 235 = 4259896186382316454250150238797208 := by
  refine certMass36_exact_eq (fuel := 3) (L0 := 1123380) (L1 := 1195832) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_235_0]
  change runExactMassSegs 2 1188916 1195832 3857347836039012253748855939515000 = _
  rw [runExactMassSegs_step (W := 6916) (by decide +kernel) (by decide +kernel) seg18_235_1]
  change runExactMassSegs 1 1195832 1195832 4259896186382316454250150238797208 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_236_0 : evalExactMassSeg 1195832 65536 = 3609457463028940233195959055926522 := by decide +kernel
private theorem seg18_236_1 : evalExactMassSeg 1261368 11589 = 626256413577945793156118158320533 := by decide +kernel
private theorem bin18_236 : certMass36 236 = 4235713876606886026352077214247055 := by
  refine certMass36_exact_eq (fuel := 3) (L0 := 1195832) (L1 := 1272957) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_236_0]
  change runExactMassSegs 2 1261368 1272957 3609457463028940233195959055926522 = _
  rw [runExactMassSegs_step (W := 11589) (by decide +kernel) (by decide +kernel) seg18_236_1]
  change runExactMassSegs 1 1272957 1272957 4235713876606886026352077214247055 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_237_0 : evalExactMassSeg 1272957 65536 = 3404303929403058047547221340950564 := by decide +kernel
private theorem seg18_237_1 : evalExactMassSeg 1338493 16562 = 837178181932662635339605873152322 := by decide +kernel
private theorem bin18_237 : certMass36 237 = 4241482111335720682886827214102886 := by
  refine certMass36_exact_eq (fuel := 3) (L0 := 1272957) (L1 := 1355055) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 65536) (by decide +kernel) (by decide +kernel) seg18_237_0]
  change runExactMassSegs 2 1338493 1355055 3404303929403058047547221340950564 = _
  rw [runExactMassSegs_step (W := 16562) (by decide +kernel) (by decide +kernel) seg18_237_1]
  change runExactMassSegs 1 1355055 1355055 4241482111335720682886827214102886 = _
  exact runExactMassSegs_done (by decide +kernel)

def expectedMassS02 : List Nat := [
  4417201421531632889754238494730738,
  4423216005166847704968678196820653,
  4393091379829859393281416544278310,
  4360572213687617211810511960870553,
  4360497197873895813323974140089596,
  4339391197736040727828598633420179,
  4317918442460109847743898285096513,
  4311753940117880294676578521292510,
  4274870098751523635348744175785275,
  4259896186382316454250150238797208,
  4235713876606886026352077214247055,
  4241482111335720682886827214102886
]

theorem cert_MassS02 : evalMassShardRange 226 237 = expectedMassS02 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 226 12 = _
  unfold expectedMassS02
  refine evalMassShardRange_go_cons bin18_226 ?_
  refine evalMassShardRange_go_cons bin18_227 ?_
  refine evalMassShardRange_go_cons bin18_228 ?_
  refine evalMassShardRange_go_cons bin18_229 ?_
  refine evalMassShardRange_go_cons bin18_230 ?_
  refine evalMassShardRange_go_cons bin18_231 ?_
  refine evalMassShardRange_go_cons bin18_232 ?_
  refine evalMassShardRange_go_cons bin18_233 ?_
  refine evalMassShardRange_go_cons bin18_234 ?_
  refine evalMassShardRange_go_cons bin18_235 ?_
  refine evalMassShardRange_go_cons bin18_236 ?_
  refine evalMassShardRange_go_cons bin18_237 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
