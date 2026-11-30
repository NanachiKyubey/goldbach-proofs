import BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.Bins18MassCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Mass

open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem seg18_147_0 : evalExactMassSeg 4591 296 = 7074066879626367419625832743067439 := by decide +kernel
private theorem bin18_147 : certMass36 147 = 7074066879626367419625832743067439 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 4591) (L1 := 4887) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 296) (by decide +kernel) (by decide +kernel) seg18_147_0]
  change runExactMassSegs 1 4887 4887 7074066879626367419625832743067439 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_148_0 : evalExactMassSeg 4887 315 = 6843236746410614820629873568713120 := by decide +kernel
private theorem bin18_148 : certMass36 148 = 6843236746410614820629873568713120 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 4887) (L1 := 5202) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 315) (by decide +kernel) (by decide +kernel) seg18_148_0]
  change runExactMassSegs 1 5202 5202 6843236746410614820629873568713120 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_149_0 : evalExactMassSeg 5202 336 = 6333237027851962030064949104134701 := by decide +kernel
private theorem bin18_149 : certMass36 149 = 6333237027851962030064949104134701 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 5202) (L1 := 5538) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 336) (by decide +kernel) (by decide +kernel) seg18_149_0]
  change runExactMassSegs 1 5538 5538 6333237027851962030064949104134701 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_150_0 : evalExactMassSeg 5538 357 = 6217367733909215923073862376388017 := by decide +kernel
private theorem bin18_150 : certMass36 150 = 6217367733909215923073862376388017 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 5538) (L1 := 5895) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 357) (by decide +kernel) (by decide +kernel) seg18_150_0]
  change runExactMassSegs 1 5895 5895 6217367733909215923073862376388017 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_151_0 : evalExactMassSeg 5895 380 = 7066836990994402729423877069888024 := by decide +kernel
private theorem bin18_151 : certMass36 151 = 7066836990994402729423877069888024 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 5895) (L1 := 6275) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 380) (by decide +kernel) (by decide +kernel) seg18_151_0]
  change runExactMassSegs 1 6275 6275 7066836990994402729423877069888024 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_152_0 : evalExactMassSeg 6275 405 = 6644353966765345235343454117578070 := by decide +kernel
private theorem bin18_152 : certMass36 152 = 6644353966765345235343454117578070 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 6275) (L1 := 6680) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 405) (by decide +kernel) (by decide +kernel) seg18_152_0]
  change runExactMassSegs 1 6680 6680 6644353966765345235343454117578070 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_153_0 : evalExactMassSeg 6680 431 = 6314412381349104805325024753021229 := by decide +kernel
private theorem bin18_153 : certMass36 153 = 6314412381349104805325024753021229 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 6680) (L1 := 7111) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 431) (by decide +kernel) (by decide +kernel) seg18_153_0]
  change runExactMassSegs 1 7111 7111 6314412381349104805325024753021229 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_154_0 : evalExactMassSeg 7111 458 = 6537261219444839535165721364764379 := by decide +kernel
private theorem bin18_154 : certMass36 154 = 6537261219444839535165721364764379 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 7111) (L1 := 7569) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 458) (by decide +kernel) (by decide +kernel) seg18_154_0]
  change runExactMassSegs 1 7569 7569 6537261219444839535165721364764379 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_155_0 : evalExactMassSeg 7569 488 = 6915316376673104948665786989043805 := by decide +kernel
private theorem bin18_155 : certMass36 155 = 6915316376673104948665786989043805 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 7569) (L1 := 8057) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 488) (by decide +kernel) (by decide +kernel) seg18_155_0]
  change runExactMassSegs 1 8057 8057 6915316376673104948665786989043805 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_156_0 : evalExactMassSeg 8057 520 = 5948702174736354864190294109787458 := by decide +kernel
private theorem bin18_156 : certMass36 156 = 5948702174736354864190294109787458 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 8057) (L1 := 8577) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 520) (by decide +kernel) (by decide +kernel) seg18_156_0]
  change runExactMassSegs 1 8577 8577 5948702174736354864190294109787458 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_157_0 : evalExactMassSeg 8577 553 = 6662195702808491311286478294036391 := by decide +kernel
private theorem bin18_157 : certMass36 157 = 6662195702808491311286478294036391 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 8577) (L1 := 9130) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 553) (by decide +kernel) (by decide +kernel) seg18_157_0]
  change runExactMassSegs 1 9130 9130 6662195702808491311286478294036391 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_158_0 : evalExactMassSeg 9130 589 = 5835526453784730363605809205882730 := by decide +kernel
private theorem bin18_158 : certMass36 158 = 5835526453784730363605809205882730 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 9130) (L1 := 9719) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 589) (by decide +kernel) (by decide +kernel) seg18_158_0]
  change runExactMassSegs 1 9719 9719 5835526453784730363605809205882730 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_159_0 : evalExactMassSeg 9719 627 = 6289722782215327430129984942067892 := by decide +kernel
private theorem bin18_159 : certMass36 159 = 6289722782215327430129984942067892 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 9719) (L1 := 10346) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 627) (by decide +kernel) (by decide +kernel) seg18_159_0]
  change runExactMassSegs 1 10346 10346 6289722782215327430129984942067892 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_160_0 : evalExactMassSeg 10346 667 = 6419706933524889729156036183483777 := by decide +kernel
private theorem bin18_160 : certMass36 160 = 6419706933524889729156036183483777 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 10346) (L1 := 11013) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 667) (by decide +kernel) (by decide +kernel) seg18_160_0]
  change runExactMassSegs 1 11013 11013 6419706933524889729156036183483777 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_161_0 : evalExactMassSeg 11013 711 = 6342001985520209217077088406549669 := by decide +kernel
private theorem bin18_161 : certMass36 161 = 6342001985520209217077088406549669 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 11013) (L1 := 11724) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 711) (by decide +kernel) (by decide +kernel) seg18_161_0]
  change runExactMassSegs 1 11724 11724 6342001985520209217077088406549669 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_162_0 : evalExactMassSeg 11724 756 = 6085099296695581798468175223328157 := by decide +kernel
private theorem bin18_162 : certMass36 162 = 6085099296695581798468175223328157 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 11724) (L1 := 12480) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 756) (by decide +kernel) (by decide +kernel) seg18_162_0]
  change runExactMassSegs 1 12480 12480 6085099296695581798468175223328157 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_163_0 : evalExactMassSeg 12480 804 = 6135138051639672858777285714529945 := by decide +kernel
private theorem bin18_163 : certMass36 163 = 6135138051639672858777285714529945 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 12480) (L1 := 13284) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 804) (by decide +kernel) (by decide +kernel) seg18_163_0]
  change runExactMassSegs 1 13284 13284 6135138051639672858777285714529945 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_164_0 : evalExactMassSeg 13284 857 = 5986079030195544804597330179564116 := by decide +kernel
private theorem bin18_164 : certMass36 164 = 5986079030195544804597330179564116 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 13284) (L1 := 14141) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 857) (by decide +kernel) (by decide +kernel) seg18_164_0]
  change runExactMassSegs 1 14141 14141 5986079030195544804597330179564116 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_165_0 : evalExactMassSeg 14141 912 = 6039846690220206383965455538839459 := by decide +kernel
private theorem bin18_165 : certMass36 165 = 6039846690220206383965455538839459 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 14141) (L1 := 15053) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 912) (by decide +kernel) (by decide +kernel) seg18_165_0]
  change runExactMassSegs 1 15053 15053 6039846690220206383965455538839459 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_166_0 : evalExactMassSeg 15053 971 = 5832210612489259393965928599014217 := by decide +kernel
private theorem bin18_166 : certMass36 166 = 5832210612489259393965928599014217 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 15053) (L1 := 16024) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 971) (by decide +kernel) (by decide +kernel) seg18_166_0]
  change runExactMassSegs 1 16024 16024 5832210612489259393965928599014217 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_167_0 : evalExactMassSeg 16024 1034 = 6299137122519324977570747649401362 := by decide +kernel
private theorem bin18_167 : certMass36 167 = 6299137122519324977570747649401362 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 16024) (L1 := 17058) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 1034) (by decide +kernel) (by decide +kernel) seg18_167_0]
  change runExactMassSegs 1 17058 17058 6299137122519324977570747649401362 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_168_0 : evalExactMassSeg 17058 1100 = 5970060763687867316556821883350545 := by decide +kernel
private theorem bin18_168 : certMass36 168 = 5970060763687867316556821883350545 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 17058) (L1 := 18158) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 1100) (by decide +kernel) (by decide +kernel) seg18_168_0]
  change runExactMassSegs 1 18158 18158 5970060763687867316556821883350545 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_169_0 : evalExactMassSeg 18158 1171 = 5822915334220159531530624474315290 := by decide +kernel
private theorem bin18_169 : certMass36 169 = 5822915334220159531530624474315290 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 18158) (L1 := 19329) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 1171) (by decide +kernel) (by decide +kernel) seg18_169_0]
  change runExactMassSegs 1 19329 19329 5822915334220159531530624474315290 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_170_0 : evalExactMassSeg 19329 1246 = 5870178646922853158105872989215046 := by decide +kernel
private theorem bin18_170 : certMass36 170 = 5870178646922853158105872989215046 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 19329) (L1 := 20575) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 1246) (by decide +kernel) (by decide +kernel) seg18_170_0]
  change runExactMassSegs 1 20575 20575 5870178646922853158105872989215046 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_171_0 : evalExactMassSeg 20575 1327 = 6080542140594228148319017328575176 := by decide +kernel
private theorem bin18_171 : certMass36 171 = 6080542140594228148319017328575176 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 20575) (L1 := 21902) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 1327) (by decide +kernel) (by decide +kernel) seg18_171_0]
  change runExactMassSegs 1 21902 21902 6080542140594228148319017328575176 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_172_0 : evalExactMassSeg 21902 1413 = 5597814087516119365489670070459805 := by decide +kernel
private theorem bin18_172 : certMass36 172 = 5597814087516119365489670070459805 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 21902) (L1 := 23315) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 1413) (by decide +kernel) (by decide +kernel) seg18_172_0]
  change runExactMassSegs 1 23315 23315 5597814087516119365489670070459805 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_173_0 : evalExactMassSeg 23315 1504 = 5838581770457610327972925856548799 := by decide +kernel
private theorem bin18_173 : certMass36 173 = 5838581770457610327972925856548799 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 23315) (L1 := 24819) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 1504) (by decide +kernel) (by decide +kernel) seg18_173_0]
  change runExactMassSegs 1 24819 24819 5838581770457610327972925856548799 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_174_0 : evalExactMassSeg 24819 1600 = 5741291596454982710351230960594809 := by decide +kernel
private theorem bin18_174 : certMass36 174 = 5741291596454982710351230960594809 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 24819) (L1 := 26419) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 1600) (by decide +kernel) (by decide +kernel) seg18_174_0]
  change runExactMassSegs 1 26419 26419 5741291596454982710351230960594809 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_175_0 : evalExactMassSeg 26419 1704 = 5740516568938102071465170863101524 := by decide +kernel
private theorem bin18_175 : certMass36 175 = 5740516568938102071465170863101524 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 26419) (L1 := 28123) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 1704) (by decide +kernel) (by decide +kernel) seg18_175_0]
  change runExactMassSegs 1 28123 28123 5740516568938102071465170863101524 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_176_0 : evalExactMassSeg 28123 1814 = 5911915351628220178413082072339897 := by decide +kernel
private theorem bin18_176 : certMass36 176 = 5911915351628220178413082072339897 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 28123) (L1 := 29937) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 1814) (by decide +kernel) (by decide +kernel) seg18_176_0]
  change runExactMassSegs 1 29937 29937 5911915351628220178413082072339897 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_177_0 : evalExactMassSeg 29937 1931 = 5546926380900431974632150391878337 := by decide +kernel
private theorem bin18_177 : certMass36 177 = 5546926380900431974632150391878337 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 29937) (L1 := 31868) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 1931) (by decide +kernel) (by decide +kernel) seg18_177_0]
  change runExactMassSegs 1 31868 31868 5546926380900431974632150391878337 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_178_0 : evalExactMassSeg 31868 2055 = 5575106720878273766202965090359734 := by decide +kernel
private theorem bin18_178 : certMass36 178 = 5575106720878273766202965090359734 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 31868) (L1 := 33923) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 2055) (by decide +kernel) (by decide +kernel) seg18_178_0]
  change runExactMassSegs 1 33923 33923 5575106720878273766202965090359734 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_179_0 : evalExactMassSeg 33923 2188 = 5550865674750257955055386024723831 := by decide +kernel
private theorem bin18_179 : certMass36 179 = 5550865674750257955055386024723831 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 33923) (L1 := 36111) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 2188) (by decide +kernel) (by decide +kernel) seg18_179_0]
  change runExactMassSegs 1 36111 36111 5550865674750257955055386024723831 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_180_0 : evalExactMassSeg 36111 2329 = 5515200633128773277675826815335135 := by decide +kernel
private theorem bin18_180 : certMass36 180 = 5515200633128773277675826815335135 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 36111) (L1 := 38440) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 2329) (by decide +kernel) (by decide +kernel) seg18_180_0]
  change runExactMassSegs 1 38440 38440 5515200633128773277675826815335135 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_181_0 : evalExactMassSeg 38440 2479 = 5583985584108558343348127011065989 := by decide +kernel
private theorem bin18_181 : certMass36 181 = 5583985584108558343348127011065989 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 38440) (L1 := 40919) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 2479) (by decide +kernel) (by decide +kernel) seg18_181_0]
  change runExactMassSegs 1 40919 40919 5583985584108558343348127011065989 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_182_0 : evalExactMassSeg 40919 2639 = 5426032152512834248677195876686895 := by decide +kernel
private theorem bin18_182 : certMass36 182 = 5426032152512834248677195876686895 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 40919) (L1 := 43558) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 2639) (by decide +kernel) (by decide +kernel) seg18_182_0]
  change runExactMassSegs 1 43558 43558 5426032152512834248677195876686895 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_183_0 : evalExactMassSeg 43558 2809 = 5549540511242043939320828711709672 := by decide +kernel
private theorem bin18_183 : certMass36 183 = 5549540511242043939320828711709672 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 43558) (L1 := 46367) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 2809) (by decide +kernel) (by decide +kernel) seg18_183_0]
  change runExactMassSegs 1 46367 46367 5549540511242043939320828711709672 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_184_0 : evalExactMassSeg 46367 2991 = 5416217148022966003059509869635632 := by decide +kernel
private theorem bin18_184 : certMass36 184 = 5416217148022966003059509869635632 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 46367) (L1 := 49358) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 2991) (by decide +kernel) (by decide +kernel) seg18_184_0]
  change runExactMassSegs 1 49358 49358 5416217148022966003059509869635632 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_185_0 : evalExactMassSeg 49358 3183 = 5430273604509764999145235982396182 := by decide +kernel
private theorem bin18_185 : certMass36 185 = 5430273604509764999145235982396182 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 49358) (L1 := 52541) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 3183) (by decide +kernel) (by decide +kernel) seg18_185_0]
  change runExactMassSegs 1 52541 52541 5430273604509764999145235982396182 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_186_0 : evalExactMassSeg 52541 3389 = 5339389861529470216856732888860647 := by decide +kernel
private theorem bin18_186 : certMass36 186 = 5339389861529470216856732888860647 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 52541) (L1 := 55930) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 3389) (by decide +kernel) (by decide +kernel) seg18_186_0]
  change runExactMassSegs 1 55930 55930 5339389861529470216856732888860647 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_187_0 : evalExactMassSeg 55930 3607 = 5302208382990915080356158447137449 := by decide +kernel
private theorem bin18_187 : certMass36 187 = 5302208382990915080356158447137449 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 55930) (L1 := 59537) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 3607) (by decide +kernel) (by decide +kernel) seg18_187_0]
  change runExactMassSegs 1 59537 59537 5302208382990915080356158447137449 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_188_0 : evalExactMassSeg 59537 3840 = 5412822734711258402233682526985878 := by decide +kernel
private theorem bin18_188 : certMass36 188 = 5412822734711258402233682526985878 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 59537) (L1 := 63377) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 3840) (by decide +kernel) (by decide +kernel) seg18_188_0]
  change runExactMassSegs 1 63377 63377 5412822734711258402233682526985878 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_189_0 : evalExactMassSeg 63377 4087 = 5252736170700458040126880115050014 := by decide +kernel
private theorem bin18_189 : certMass36 189 = 5252736170700458040126880115050014 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 63377) (L1 := 67464) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 4087) (by decide +kernel) (by decide +kernel) seg18_189_0]
  change runExactMassSegs 1 67464 67464 5252736170700458040126880115050014 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_190_0 : evalExactMassSeg 67464 4351 = 5331505343461567518213166741223600 := by decide +kernel
private theorem bin18_190 : certMass36 190 = 5331505343461567518213166741223600 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 67464) (L1 := 71815) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 4351) (by decide +kernel) (by decide +kernel) seg18_190_0]
  change runExactMassSegs 1 71815 71815 5331505343461567518213166741223600 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_191_0 : evalExactMassSeg 71815 4632 = 5300292234038534590781033465720797 := by decide +kernel
private theorem bin18_191 : certMass36 191 = 5300292234038534590781033465720797 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 71815) (L1 := 76447) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 4632) (by decide +kernel) (by decide +kernel) seg18_191_0]
  change runExactMassSegs 1 76447 76447 5300292234038534590781033465720797 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_192_0 : evalExactMassSeg 76447 4930 = 5146246658715149433773348330702807 := by decide +kernel
private theorem bin18_192 : certMass36 192 = 5146246658715149433773348330702807 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 76447) (L1 := 81377) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 4930) (by decide +kernel) (by decide +kernel) seg18_192_0]
  change runExactMassSegs 1 81377 81377 5146246658715149433773348330702807 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_193_0 : evalExactMassSeg 81377 5249 = 5125064460312109163104830133421653 := by decide +kernel
private theorem bin18_193 : certMass36 193 = 5125064460312109163104830133421653 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 81377) (L1 := 86626) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 5249) (by decide +kernel) (by decide +kernel) seg18_193_0]
  change runExactMassSegs 1 86626 86626 5125064460312109163104830133421653 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_194_0 : evalExactMassSeg 86626 5587 = 5168052942191937430947465125836284 := by decide +kernel
private theorem bin18_194 : certMass36 194 = 5168052942191937430947465125836284 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 86626) (L1 := 92213) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 5587) (by decide +kernel) (by decide +kernel) seg18_194_0]
  change runExactMassSegs 1 92213 92213 5168052942191937430947465125836284 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_195_0 : evalExactMassSeg 92213 5947 = 5187586482079969866413462674552243 := by decide +kernel
private theorem bin18_195 : certMass36 195 = 5187586482079969866413462674552243 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 92213) (L1 := 98160) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 5947) (by decide +kernel) (by decide +kernel) seg18_195_0]
  change runExactMassSegs 1 98160 98160 5187586482079969866413462674552243 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_196_0 : evalExactMassSeg 98160 6331 = 5093158474885996988529932996033125 := by decide +kernel
private theorem bin18_196 : certMass36 196 = 5093158474885996988529932996033125 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 98160) (L1 := 104491) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 6331) (by decide +kernel) (by decide +kernel) seg18_196_0]
  change runExactMassSegs 1 104491 104491 5093158474885996988529932996033125 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_197_0 : evalExactMassSeg 104491 6739 = 5096646252228472924028523528314362 := by decide +kernel
private theorem bin18_197 : certMass36 197 = 5096646252228472924028523528314362 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 104491) (L1 := 111230) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 6739) (by decide +kernel) (by decide +kernel) seg18_197_0]
  change runExactMassSegs 1 111230 111230 5096646252228472924028523528314362 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_198_0 : evalExactMassSeg 111230 7173 = 5020209478192391967215850980177576 := by decide +kernel
private theorem bin18_198 : certMass36 198 = 5020209478192391967215850980177576 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 111230) (L1 := 118403) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 7173) (by decide +kernel) (by decide +kernel) seg18_198_0]
  change runExactMassSegs 1 118403 118403 5020209478192391967215850980177576 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_199_0 : evalExactMassSeg 118403 7637 = 5081978662854829784632873516849206 := by decide +kernel
private theorem bin18_199 : certMass36 199 = 5081978662854829784632873516849206 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 118403) (L1 := 126040) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 7637) (by decide +kernel) (by decide +kernel) seg18_199_0]
  change runExactMassSegs 1 126040 126040 5081978662854829784632873516849206 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_200_0 : evalExactMassSeg 126040 8129 = 5003459178935058609748265414909888 := by decide +kernel
private theorem bin18_200 : certMass36 200 = 5003459178935058609748265414909888 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 126040) (L1 := 134169) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 8129) (by decide +kernel) (by decide +kernel) seg18_200_0]
  change runExactMassSegs 1 134169 134169 5003459178935058609748265414909888 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_201_0 : evalExactMassSeg 134169 8653 = 4993996642092133591057429360051292 := by decide +kernel
private theorem bin18_201 : certMass36 201 = 4993996642092133591057429360051292 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 134169) (L1 := 142822) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 8653) (by decide +kernel) (by decide +kernel) seg18_201_0]
  change runExactMassSegs 1 142822 142822 4993996642092133591057429360051292 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_202_0 : evalExactMassSeg 142822 9211 = 4863202627930060137871627995434252 := by decide +kernel
private theorem bin18_202 : certMass36 202 = 4863202627930060137871627995434252 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 142822) (L1 := 152033) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 9211) (by decide +kernel) (by decide +kernel) seg18_202_0]
  change runExactMassSegs 1 152033 152033 4863202627930060137871627995434252 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_203_0 : evalExactMassSeg 152033 9805 = 5003487004667919213599957468417037 := by decide +kernel
private theorem bin18_203 : certMass36 203 = 5003487004667919213599957468417037 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 152033) (L1 := 161838) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 9805) (by decide +kernel) (by decide +kernel) seg18_203_0]
  change runExactMassSegs 1 161838 161838 5003487004667919213599957468417037 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_204_0 : evalExactMassSeg 161838 10438 = 4926094973585623888933268520227172 := by decide +kernel
private theorem bin18_204 : certMass36 204 = 4926094973585623888933268520227172 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 161838) (L1 := 172276) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 10438) (by decide +kernel) (by decide +kernel) seg18_204_0]
  change runExactMassSegs 1 172276 172276 4926094973585623888933268520227172 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_205_0 : evalExactMassSeg 172276 11111 = 4891774449626854256438874505573473 := by decide +kernel
private theorem bin18_205 : certMass36 205 = 4891774449626854256438874505573473 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 172276) (L1 := 183387) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 11111) (by decide +kernel) (by decide +kernel) seg18_205_0]
  change runExactMassSegs 1 183387 183387 4891774449626854256438874505573473 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_206_0 : evalExactMassSeg 183387 11827 = 4813051054934238414052870602452355 := by decide +kernel
private theorem bin18_206 : certMass36 206 = 4813051054934238414052870602452355 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 183387) (L1 := 195214) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 11827) (by decide +kernel) (by decide +kernel) seg18_206_0]
  change runExactMassSegs 1 195214 195214 4813051054934238414052870602452355 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_207_0 : evalExactMassSeg 195214 12590 = 4820942733324967957694651756260200 := by decide +kernel
private theorem bin18_207 : certMass36 207 = 4820942733324967957694651756260200 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 195214) (L1 := 207804) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 12590) (by decide +kernel) (by decide +kernel) seg18_207_0]
  change runExactMassSegs 1 207804 207804 4820942733324967957694651756260200 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_208_0 : evalExactMassSeg 207804 13403 = 4854726639792680413380834908691453 := by decide +kernel
private theorem bin18_208 : certMass36 208 = 4854726639792680413380834908691453 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 207804) (L1 := 221207) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 13403) (by decide +kernel) (by decide +kernel) seg18_208_0]
  change runExactMassSegs 1 221207 221207 4854726639792680413380834908691453 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_209_0 : evalExactMassSeg 221207 14266 = 4768198944681731935379421610097887 := by decide +kernel
private theorem bin18_209 : certMass36 209 = 4768198944681731935379421610097887 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 221207) (L1 := 235473) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 14266) (by decide +kernel) (by decide +kernel) seg18_209_0]
  change runExactMassSegs 1 235473 235473 4768198944681731935379421610097887 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_210_0 : evalExactMassSeg 235473 15187 = 4818667265786338011781708432143506 := by decide +kernel
private theorem bin18_210 : certMass36 210 = 4818667265786338011781708432143506 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 235473) (L1 := 250660) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 15187) (by decide +kernel) (by decide +kernel) seg18_210_0]
  change runExactMassSegs 1 250660 250660 4818667265786338011781708432143506 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_211_0 : evalExactMassSeg 250660 16166 = 4737136976913579156410584733113501 := by decide +kernel
private theorem bin18_211 : certMass36 211 = 4737136976913579156410584733113501 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 250660) (L1 := 266826) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 16166) (by decide +kernel) (by decide +kernel) seg18_211_0]
  change runExactMassSegs 1 266826 266826 4737136976913579156410584733113501 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_212_0 : evalExactMassSeg 266826 17209 = 4676270826802408022696314694399242 := by decide +kernel
private theorem bin18_212 : certMass36 212 = 4676270826802408022696314694399242 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 266826) (L1 := 284035) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 17209) (by decide +kernel) (by decide +kernel) seg18_212_0]
  change runExactMassSegs 1 284035 284035 4676270826802408022696314694399242 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_213_0 : evalExactMassSeg 284035 18319 = 4744858396603790256662850171416151 := by decide +kernel
private theorem bin18_213 : certMass36 213 = 4744858396603790256662850171416151 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 284035) (L1 := 302354) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 18319) (by decide +kernel) (by decide +kernel) seg18_213_0]
  change runExactMassSegs 1 302354 302354 4744858396603790256662850171416151 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_214_0 : evalExactMassSeg 302354 19500 = 4629752010075732059125481110071622 := by decide +kernel
private theorem bin18_214 : certMass36 214 = 4629752010075732059125481110071622 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 302354) (L1 := 321854) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 19500) (by decide +kernel) (by decide +kernel) seg18_214_0]
  change runExactMassSegs 1 321854 321854 4629752010075732059125481110071622 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_215_0 : evalExactMassSeg 321854 20758 = 4679378241018213903152558395275282 := by decide +kernel
private theorem bin18_215 : certMass36 215 = 4679378241018213903152558395275282 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 321854) (L1 := 342612) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 20758) (by decide +kernel) (by decide +kernel) seg18_215_0]
  change runExactMassSegs 1 342612 342612 4679378241018213903152558395275282 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_216_0 : evalExactMassSeg 342612 22096 = 4655808077474833598255933580855456 := by decide +kernel
private theorem bin18_216 : certMass36 216 = 4655808077474833598255933580855456 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 342612) (L1 := 364708) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 22096) (by decide +kernel) (by decide +kernel) seg18_216_0]
  change runExactMassSegs 1 364708 364708 4655808077474833598255933580855456 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_217_0 : evalExactMassSeg 364708 23522 = 4596558127686514477686457282672851 := by decide +kernel
private theorem bin18_217 : certMass36 217 = 4596558127686514477686457282672851 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 364708) (L1 := 388230) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 23522) (by decide +kernel) (by decide +kernel) seg18_217_0]
  change runExactMassSegs 1 388230 388230 4596558127686514477686457282672851 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_218_0 : evalExactMassSeg 388230 25039 = 4632855435024734372272123469060295 := by decide +kernel
private theorem bin18_218 : certMass36 218 = 4632855435024734372272123469060295 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 388230) (L1 := 413269) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 25039) (by decide +kernel) (by decide +kernel) seg18_218_0]
  change runExactMassSegs 1 413269 413269 4632855435024734372272123469060295 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_219_0 : evalExactMassSeg 413269 26653 = 4570831960669284392106898936468093 := by decide +kernel
private theorem bin18_219 : certMass36 219 = 4570831960669284392106898936468093 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 413269) (L1 := 439922) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 26653) (by decide +kernel) (by decide +kernel) seg18_219_0]
  change runExactMassSegs 1 439922 439922 4570831960669284392106898936468093 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_220_0 : evalExactMassSeg 439922 28373 = 4553283997990180182606324109608113 := by decide +kernel
private theorem bin18_220 : certMass36 220 = 4553283997990180182606324109608113 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 439922) (L1 := 468295) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 28373) (by decide +kernel) (by decide +kernel) seg18_220_0]
  change runExactMassSegs 1 468295 468295 4553283997990180182606324109608113 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_221_0 : evalExactMassSeg 468295 30202 = 4479488695763545853268547003018739 := by decide +kernel
private theorem bin18_221 : certMass36 221 = 4479488695763545853268547003018739 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 468295) (L1 := 498497) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 30202) (by decide +kernel) (by decide +kernel) seg18_221_0]
  change runExactMassSegs 1 498497 498497 4479488695763545853268547003018739 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_222_0 : evalExactMassSeg 498497 32150 = 4516514671063804852427752919673680 := by decide +kernel
private theorem bin18_222 : certMass36 222 = 4516514671063804852427752919673680 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 498497) (L1 := 530647) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 32150) (by decide +kernel) (by decide +kernel) seg18_222_0]
  change runExactMassSegs 1 530647 530647 4516514671063804852427752919673680 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_223_0 : evalExactMassSeg 530647 34224 = 4515373375033476059584969315016299 := by decide +kernel
private theorem bin18_223 : certMass36 223 = 4515373375033476059584969315016299 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 530647) (L1 := 564871) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 34224) (by decide +kernel) (by decide +kernel) seg18_223_0]
  change runExactMassSegs 1 564871 564871 4515373375033476059584969315016299 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_224_0 : evalExactMassSeg 564871 36431 = 4504109775444379124822552832517239 := by decide +kernel
private theorem bin18_224 : certMass36 224 = 4504109775444379124822552832517239 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 564871) (L1 := 601302) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 36431) (by decide +kernel) (by decide +kernel) seg18_224_0]
  change runExactMassSegs 1 601302 601302 4504109775444379124822552832517239 = _
  exact runExactMassSegs_done (by decide +kernel)

private theorem seg18_225_0 : evalExactMassSeg 601302 38781 = 4433802851899883820838701372048034 := by decide +kernel
private theorem bin18_225 : certMass36 225 = 4433802851899883820838701372048034 := by
  refine certMass36_exact_eq (fuel := 2) (L0 := 601302) (L1 := 640083) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  rw [runExactMassSegs_step (W := 38781) (by decide +kernel) (by decide +kernel) seg18_225_0]
  change runExactMassSegs 1 640083 640083 4433802851899883820838701372048034 = _
  exact runExactMassSegs_done (by decide +kernel)

def expectedMassS01 : List Nat := [
  7074066879626367419625832743067439,
  6843236746410614820629873568713120,
  6333237027851962030064949104134701,
  6217367733909215923073862376388017,
  7066836990994402729423877069888024,
  6644353966765345235343454117578070,
  6314412381349104805325024753021229,
  6537261219444839535165721364764379,
  6915316376673104948665786989043805,
  5948702174736354864190294109787458,
  6662195702808491311286478294036391,
  5835526453784730363605809205882730,
  6289722782215327430129984942067892,
  6419706933524889729156036183483777,
  6342001985520209217077088406549669,
  6085099296695581798468175223328157,
  6135138051639672858777285714529945,
  5986079030195544804597330179564116,
  6039846690220206383965455538839459,
  5832210612489259393965928599014217,
  6299137122519324977570747649401362,
  5970060763687867316556821883350545,
  5822915334220159531530624474315290,
  5870178646922853158105872989215046,
  6080542140594228148319017328575176,
  5597814087516119365489670070459805,
  5838581770457610327972925856548799,
  5741291596454982710351230960594809,
  5740516568938102071465170863101524,
  5911915351628220178413082072339897,
  5546926380900431974632150391878337,
  5575106720878273766202965090359734,
  5550865674750257955055386024723831,
  5515200633128773277675826815335135,
  5583985584108558343348127011065989,
  5426032152512834248677195876686895,
  5549540511242043939320828711709672,
  5416217148022966003059509869635632,
  5430273604509764999145235982396182,
  5339389861529470216856732888860647,
  5302208382990915080356158447137449,
  5412822734711258402233682526985878,
  5252736170700458040126880115050014,
  5331505343461567518213166741223600,
  5300292234038534590781033465720797,
  5146246658715149433773348330702807,
  5125064460312109163104830133421653,
  5168052942191937430947465125836284,
  5187586482079969866413462674552243,
  5093158474885996988529932996033125,
  5096646252228472924028523528314362,
  5020209478192391967215850980177576,
  5081978662854829784632873516849206,
  5003459178935058609748265414909888,
  4993996642092133591057429360051292,
  4863202627930060137871627995434252,
  5003487004667919213599957468417037,
  4926094973585623888933268520227172,
  4891774449626854256438874505573473,
  4813051054934238414052870602452355,
  4820942733324967957694651756260200,
  4854726639792680413380834908691453,
  4768198944681731935379421610097887,
  4818667265786338011781708432143506,
  4737136976913579156410584733113501,
  4676270826802408022696314694399242,
  4744858396603790256662850171416151,
  4629752010075732059125481110071622,
  4679378241018213903152558395275282,
  4655808077474833598255933580855456,
  4596558127686514477686457282672851,
  4632855435024734372272123469060295,
  4570831960669284392106898936468093,
  4553283997990180182606324109608113,
  4479488695763545853268547003018739,
  4516514671063804852427752919673680,
  4515373375033476059584969315016299,
  4504109775444379124822552832517239,
  4433802851899883820838701372048034
]

theorem cert_MassS01 : evalMassShardRange 147 225 = expectedMassS01 := by
  refine evalMassShardRange_of_go (by decide +kernel) ?_
  change evalMassShardRange.go 147 79 = _
  unfold expectedMassS01
  refine evalMassShardRange_go_cons bin18_147 ?_
  refine evalMassShardRange_go_cons bin18_148 ?_
  refine evalMassShardRange_go_cons bin18_149 ?_
  refine evalMassShardRange_go_cons bin18_150 ?_
  refine evalMassShardRange_go_cons bin18_151 ?_
  refine evalMassShardRange_go_cons bin18_152 ?_
  refine evalMassShardRange_go_cons bin18_153 ?_
  refine evalMassShardRange_go_cons bin18_154 ?_
  refine evalMassShardRange_go_cons bin18_155 ?_
  refine evalMassShardRange_go_cons bin18_156 ?_
  refine evalMassShardRange_go_cons bin18_157 ?_
  refine evalMassShardRange_go_cons bin18_158 ?_
  refine evalMassShardRange_go_cons bin18_159 ?_
  refine evalMassShardRange_go_cons bin18_160 ?_
  refine evalMassShardRange_go_cons bin18_161 ?_
  refine evalMassShardRange_go_cons bin18_162 ?_
  refine evalMassShardRange_go_cons bin18_163 ?_
  refine evalMassShardRange_go_cons bin18_164 ?_
  refine evalMassShardRange_go_cons bin18_165 ?_
  refine evalMassShardRange_go_cons bin18_166 ?_
  refine evalMassShardRange_go_cons bin18_167 ?_
  refine evalMassShardRange_go_cons bin18_168 ?_
  refine evalMassShardRange_go_cons bin18_169 ?_
  refine evalMassShardRange_go_cons bin18_170 ?_
  refine evalMassShardRange_go_cons bin18_171 ?_
  refine evalMassShardRange_go_cons bin18_172 ?_
  refine evalMassShardRange_go_cons bin18_173 ?_
  refine evalMassShardRange_go_cons bin18_174 ?_
  refine evalMassShardRange_go_cons bin18_175 ?_
  refine evalMassShardRange_go_cons bin18_176 ?_
  refine evalMassShardRange_go_cons bin18_177 ?_
  refine evalMassShardRange_go_cons bin18_178 ?_
  refine evalMassShardRange_go_cons bin18_179 ?_
  refine evalMassShardRange_go_cons bin18_180 ?_
  refine evalMassShardRange_go_cons bin18_181 ?_
  refine evalMassShardRange_go_cons bin18_182 ?_
  refine evalMassShardRange_go_cons bin18_183 ?_
  refine evalMassShardRange_go_cons bin18_184 ?_
  refine evalMassShardRange_go_cons bin18_185 ?_
  refine evalMassShardRange_go_cons bin18_186 ?_
  refine evalMassShardRange_go_cons bin18_187 ?_
  refine evalMassShardRange_go_cons bin18_188 ?_
  refine evalMassShardRange_go_cons bin18_189 ?_
  refine evalMassShardRange_go_cons bin18_190 ?_
  refine evalMassShardRange_go_cons bin18_191 ?_
  refine evalMassShardRange_go_cons bin18_192 ?_
  refine evalMassShardRange_go_cons bin18_193 ?_
  refine evalMassShardRange_go_cons bin18_194 ?_
  refine evalMassShardRange_go_cons bin18_195 ?_
  refine evalMassShardRange_go_cons bin18_196 ?_
  refine evalMassShardRange_go_cons bin18_197 ?_
  refine evalMassShardRange_go_cons bin18_198 ?_
  refine evalMassShardRange_go_cons bin18_199 ?_
  refine evalMassShardRange_go_cons bin18_200 ?_
  refine evalMassShardRange_go_cons bin18_201 ?_
  refine evalMassShardRange_go_cons bin18_202 ?_
  refine evalMassShardRange_go_cons bin18_203 ?_
  refine evalMassShardRange_go_cons bin18_204 ?_
  refine evalMassShardRange_go_cons bin18_205 ?_
  refine evalMassShardRange_go_cons bin18_206 ?_
  refine evalMassShardRange_go_cons bin18_207 ?_
  refine evalMassShardRange_go_cons bin18_208 ?_
  refine evalMassShardRange_go_cons bin18_209 ?_
  refine evalMassShardRange_go_cons bin18_210 ?_
  refine evalMassShardRange_go_cons bin18_211 ?_
  refine evalMassShardRange_go_cons bin18_212 ?_
  refine evalMassShardRange_go_cons bin18_213 ?_
  refine evalMassShardRange_go_cons bin18_214 ?_
  refine evalMassShardRange_go_cons bin18_215 ?_
  refine evalMassShardRange_go_cons bin18_216 ?_
  refine evalMassShardRange_go_cons bin18_217 ?_
  refine evalMassShardRange_go_cons bin18_218 ?_
  refine evalMassShardRange_go_cons bin18_219 ?_
  refine evalMassShardRange_go_cons bin18_220 ?_
  refine evalMassShardRange_go_cons bin18_221 ?_
  refine evalMassShardRange_go_cons bin18_222 ?_
  refine evalMassShardRange_go_cons bin18_223 ?_
  refine evalMassShardRange_go_cons bin18_224 ?_
  refine evalMassShardRange_go_cons bin18_225 ?_
  rfl

end BuchstabSwitchingK2.FiniteSlabs.Bins18Mass
