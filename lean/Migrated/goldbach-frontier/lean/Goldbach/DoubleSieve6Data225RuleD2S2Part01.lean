import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD2S2Chunk001 : List (List ℕ) :=
  [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [3, 0], [2, 2], [3, 1], [4, 0], [3, 2], [4, 1], [5, 0]]

theorem momentsD2S2Chunk001_checked :
    ((massRule 2 2).denCheck 12 && momentsD2S2Chunk001.all ((massRule 2 2).checkMoment 12)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
