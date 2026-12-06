import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD2S5Chunk001 : List (List ℕ) :=
  [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [3, 0], [2, 2], [3, 1], [4, 0], [3, 2], [4, 1], [5, 0], [3, 3], [4, 2], [5, 1], [6, 0], [4, 3], [5, 2], [6, 1], [7, 0], [4, 4], [5, 3], [6, 2], [7, 1], [8, 0], [5, 4], [6, 3], [7, 2], [8, 1], [9, 0], [5, 5], [6, 4], [7, 3], [8, 2], [9, 1], [10, 0], [6, 5], [7, 4], [8, 3], [9, 2], [10, 1], [11, 0]]

theorem momentsD2S5Chunk001_checked :
    ((massRule 2 5).denCheck 120 && momentsD2S5Chunk001.all ((massRule 2 5).checkMoment 120)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
