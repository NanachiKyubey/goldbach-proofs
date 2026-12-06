import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD2S3Chunk001 : List (List ℕ) :=
  [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [3, 0], [2, 2], [3, 1], [4, 0], [3, 2], [4, 1], [5, 0], [3, 3], [4, 2], [5, 1], [6, 0], [4, 3], [5, 2], [6, 1], [7, 0]]

theorem momentsD2S3Chunk001_checked :
    ((massRule 2 3).denCheck 24 && momentsD2S3Chunk001.all ((massRule 2 3).checkMoment 24)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
