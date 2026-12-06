import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD7S3Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0], [2, 1, 1, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0, 0], [3, 1, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0], [2, 1, 1, 1, 0, 0, 0], [2, 2, 1, 0, 0, 0, 0], [3, 1, 1, 0, 0, 0, 0], [3, 2, 0, 0, 0, 0, 0], [4, 1, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 0], [2, 1, 1, 1, 1, 0, 0], [2, 2, 1, 1, 0, 0, 0], [2, 2, 2, 0, 0, 0, 0], [3, 1, 1, 1, 0, 0, 0], [3, 2, 1, 0, 0, 0, 0], [3, 3, 0, 0, 0, 0, 0], [4, 1, 1, 0, 0, 0, 0], [4, 2, 0, 0, 0, 0, 0], [5, 1, 0, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0, 0]]

theorem momentsD7S3Chunk001_checked :
    ((massRule 7 3).denCheck 9009 && momentsD7S3Chunk001.all ((massRule 7 3).checkMoment 9009)) = true := by
  decide +kernel

def momentsD7S3Chunk002 : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 0], [2, 2, 1, 1, 1, 0, 0], [2, 2, 2, 1, 0, 0, 0], [3, 1, 1, 1, 1, 0, 0], [3, 2, 1, 1, 0, 0, 0], [3, 2, 2, 0, 0, 0, 0], [3, 3, 1, 0, 0, 0, 0], [4, 1, 1, 1, 0, 0, 0], [4, 2, 1, 0, 0, 0, 0], [4, 3, 0, 0, 0, 0, 0], [5, 1, 1, 0, 0, 0, 0], [5, 2, 0, 0, 0, 0, 0], [6, 1, 0, 0, 0, 0, 0], [7, 0, 0, 0, 0, 0, 0]]

theorem momentsD7S3Chunk002_checked :
    ((massRule 7 3).denCheck 9009 && momentsD7S3Chunk002.all ((massRule 7 3).checkMoment 9009)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
