import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD7S2Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0], [2, 1, 1, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0, 0], [3, 1, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0], [2, 1, 1, 1, 0, 0, 0], [2, 2, 1, 0, 0, 0, 0], [3, 1, 1, 0, 0, 0, 0], [3, 2, 0, 0, 0, 0, 0], [4, 1, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0]]

theorem momentsD7S2Chunk001_checked :
    ((massRule 7 2).denCheck 693 && momentsD7S2Chunk001.all ((massRule 7 2).checkMoment 693)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
