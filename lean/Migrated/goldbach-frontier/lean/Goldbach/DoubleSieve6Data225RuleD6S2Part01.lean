import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD6S2Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0], [2, 1, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0], [2, 1, 1, 0, 0, 0], [2, 2, 0, 0, 0, 0], [3, 1, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0], [2, 1, 1, 1, 0, 0], [2, 2, 1, 0, 0, 0], [3, 1, 1, 0, 0, 0], [3, 2, 0, 0, 0, 0], [4, 1, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0]]

theorem momentsD6S2Chunk001_checked :
    ((massRule 6 2).denCheck 120 && momentsD6S2Chunk001.all ((massRule 6 2).checkMoment 120)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
