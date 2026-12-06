import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD7S1Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0, 0]]

theorem momentsD7S1Chunk001_checked :
    ((massRule 7 1).denCheck 63 && momentsD7S1Chunk001.all ((massRule 7 1).checkMoment 63)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
