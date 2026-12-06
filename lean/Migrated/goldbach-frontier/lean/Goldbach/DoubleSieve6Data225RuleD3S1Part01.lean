import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD3S1Chunk001 : List (List ℕ) :=
  [[0, 0, 0], [1, 0, 0], [1, 1, 0], [2, 0, 0], [1, 1, 1], [2, 1, 0], [3, 0, 0]]

theorem momentsD3S1Chunk001_checked :
    ((massRule 3 1).denCheck 15 && momentsD3S1Chunk001.all ((massRule 3 1).checkMoment 15)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
