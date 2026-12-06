import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD3S2Chunk001 : List (List ℕ) :=
  [[0, 0, 0], [1, 0, 0], [1, 1, 0], [2, 0, 0], [1, 1, 1], [2, 1, 0], [3, 0, 0], [2, 1, 1], [2, 2, 0], [3, 1, 0], [4, 0, 0], [2, 2, 1], [3, 1, 1], [3, 2, 0], [4, 1, 0], [5, 0, 0]]

theorem momentsD3S2Chunk001_checked :
    ((massRule 3 2).denCheck 105 && momentsD3S2Chunk001.all ((massRule 3 2).checkMoment 105)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
