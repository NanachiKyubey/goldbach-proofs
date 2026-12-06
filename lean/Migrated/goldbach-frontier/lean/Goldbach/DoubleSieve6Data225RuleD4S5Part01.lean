import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD4S5Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0], [1, 0, 0, 0], [1, 1, 0, 0], [2, 0, 0, 0], [1, 1, 1, 0], [2, 1, 0, 0], [3, 0, 0, 0], [1, 1, 1, 1], [2, 1, 1, 0], [2, 2, 0, 0], [3, 1, 0, 0], [4, 0, 0, 0], [2, 1, 1, 1], [2, 2, 1, 0], [3, 1, 1, 0], [3, 2, 0, 0], [4, 1, 0, 0], [5, 0, 0, 0], [2, 2, 1, 1], [2, 2, 2, 0], [3, 1, 1, 1], [3, 2, 1, 0], [3, 3, 0, 0], [4, 1, 1, 0], [4, 2, 0, 0], [5, 1, 0, 0], [6, 0, 0, 0], [2, 2, 2, 1]]

theorem momentsD4S5Chunk001_checked :
    ((massRule 4 5).denCheck 840 && momentsD4S5Chunk001.all ((massRule 4 5).checkMoment 840)) = true := by
  decide +kernel

def momentsD4S5Chunk002 : List (List ℕ) :=
  [[3, 2, 1, 1], [3, 2, 2, 0], [3, 3, 1, 0], [4, 1, 1, 1], [4, 2, 1, 0], [4, 3, 0, 0], [5, 1, 1, 0], [5, 2, 0, 0], [6, 1, 0, 0], [7, 0, 0, 0], [2, 2, 2, 2], [3, 2, 2, 1], [3, 3, 1, 1], [3, 3, 2, 0], [4, 2, 1, 1], [4, 2, 2, 0], [4, 3, 1, 0], [4, 4, 0, 0], [5, 1, 1, 1], [5, 2, 1, 0], [5, 3, 0, 0], [6, 1, 1, 0], [6, 2, 0, 0], [7, 1, 0, 0], [8, 0, 0, 0], [3, 2, 2, 2], [3, 3, 2, 1], [3, 3, 3, 0]]

theorem momentsD4S5Chunk002_checked :
    ((massRule 4 5).denCheck 840 && momentsD4S5Chunk002.all ((massRule 4 5).checkMoment 840)) = true := by
  decide +kernel

def momentsD4S5Chunk003 : List (List ℕ) :=
  [[4, 2, 2, 1], [4, 3, 1, 1], [4, 3, 2, 0], [4, 4, 1, 0], [5, 2, 1, 1], [5, 2, 2, 0], [5, 3, 1, 0], [5, 4, 0, 0], [6, 1, 1, 1], [6, 2, 1, 0], [6, 3, 0, 0], [7, 1, 1, 0], [7, 2, 0, 0], [8, 1, 0, 0], [9, 0, 0, 0], [3, 3, 2, 2], [3, 3, 3, 1], [4, 2, 2, 2], [4, 3, 2, 1], [4, 3, 3, 0], [4, 4, 1, 1], [4, 4, 2, 0], [5, 2, 2, 1], [5, 3, 1, 1], [5, 3, 2, 0], [5, 4, 1, 0], [5, 5, 0, 0], [6, 2, 1, 1]]

theorem momentsD4S5Chunk003_checked :
    ((massRule 4 5).denCheck 840 && momentsD4S5Chunk003.all ((massRule 4 5).checkMoment 840)) = true := by
  decide +kernel

def momentsD4S5Chunk004 : List (List ℕ) :=
  [[6, 2, 2, 0], [6, 3, 1, 0], [6, 4, 0, 0], [7, 1, 1, 1], [7, 2, 1, 0], [7, 3, 0, 0], [8, 1, 1, 0], [8, 2, 0, 0], [9, 1, 0, 0], [10, 0, 0, 0], [3, 3, 3, 2], [4, 3, 2, 2], [4, 3, 3, 1], [4, 4, 2, 1], [4, 4, 3, 0], [5, 2, 2, 2], [5, 3, 2, 1], [5, 3, 3, 0], [5, 4, 1, 1], [5, 4, 2, 0], [5, 5, 1, 0], [6, 2, 2, 1], [6, 3, 1, 1], [6, 3, 2, 0], [6, 4, 1, 0], [6, 5, 0, 0], [7, 2, 1, 1], [7, 2, 2, 0]]

theorem momentsD4S5Chunk004_checked :
    ((massRule 4 5).denCheck 840 && momentsD4S5Chunk004.all ((massRule 4 5).checkMoment 840)) = true := by
  decide +kernel

def momentsD4S5Chunk005 : List (List ℕ) :=
  [[7, 3, 1, 0], [7, 4, 0, 0], [8, 1, 1, 1], [8, 2, 1, 0], [8, 3, 0, 0], [9, 1, 1, 0], [9, 2, 0, 0], [10, 1, 0, 0], [11, 0, 0, 0]]

theorem momentsD4S5Chunk005_checked :
    ((massRule 4 5).denCheck 840 && momentsD4S5Chunk005.all ((massRule 4 5).checkMoment 840)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
