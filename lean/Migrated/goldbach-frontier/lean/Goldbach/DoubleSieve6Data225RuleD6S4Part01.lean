import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD6S4Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0], [2, 1, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0], [2, 1, 1, 0, 0, 0], [2, 2, 0, 0, 0, 0], [3, 1, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0], [2, 1, 1, 1, 0, 0], [2, 2, 1, 0, 0, 0], [3, 1, 1, 0, 0, 0], [3, 2, 0, 0, 0, 0]]

theorem momentsD6S4Chunk001_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk001.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

def momentsD6S4Chunk002 : List (List ℕ) :=
  [[4, 1, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 0], [2, 2, 1, 1, 0, 0], [2, 2, 2, 0, 0, 0], [3, 1, 1, 1, 0, 0], [3, 2, 1, 0, 0, 0], [3, 3, 0, 0, 0, 0], [4, 1, 1, 0, 0, 0], [4, 2, 0, 0, 0, 0], [5, 1, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 0], [2, 2, 2, 1, 0, 0], [3, 1, 1, 1, 1, 0]]

theorem momentsD6S4Chunk002_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk002.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

def momentsD6S4Chunk003 : List (List ℕ) :=
  [[3, 2, 1, 1, 0, 0], [3, 2, 2, 0, 0, 0], [3, 3, 1, 0, 0, 0], [4, 1, 1, 1, 0, 0], [4, 2, 1, 0, 0, 0], [4, 3, 0, 0, 0, 0], [5, 1, 1, 0, 0, 0], [5, 2, 0, 0, 0, 0], [6, 1, 0, 0, 0, 0], [7, 0, 0, 0, 0, 0], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1, 0], [2, 2, 2, 2, 0, 0], [3, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1, 0], [3, 2, 2, 1, 0, 0], [3, 3, 1, 1, 0, 0]]

theorem momentsD6S4Chunk003_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk003.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

def momentsD6S4Chunk004 : List (List ℕ) :=
  [[3, 3, 2, 0, 0, 0], [4, 1, 1, 1, 1, 0], [4, 2, 1, 1, 0, 0], [4, 2, 2, 0, 0, 0], [4, 3, 1, 0, 0, 0], [4, 4, 0, 0, 0, 0], [5, 1, 1, 1, 0, 0], [5, 2, 1, 0, 0, 0], [5, 3, 0, 0, 0, 0], [6, 1, 1, 0, 0, 0], [6, 2, 0, 0, 0, 0], [7, 1, 0, 0, 0, 0], [8, 0, 0, 0, 0, 0], [2, 2, 2, 1, 1, 1], [2, 2, 2, 2, 1, 0], [3, 2, 1, 1, 1, 1], [3, 2, 2, 1, 1, 0]]

theorem momentsD6S4Chunk004_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk004.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

def momentsD6S4Chunk005 : List (List ℕ) :=
  [[3, 2, 2, 2, 0, 0], [3, 3, 1, 1, 1, 0], [3, 3, 2, 1, 0, 0], [3, 3, 3, 0, 0, 0], [4, 1, 1, 1, 1, 1], [4, 2, 1, 1, 1, 0], [4, 2, 2, 1, 0, 0], [4, 3, 1, 1, 0, 0], [4, 3, 2, 0, 0, 0], [4, 4, 1, 0, 0, 0], [5, 1, 1, 1, 1, 0], [5, 2, 1, 1, 0, 0], [5, 2, 2, 0, 0, 0], [5, 3, 1, 0, 0, 0], [5, 4, 0, 0, 0, 0], [6, 1, 1, 1, 0, 0], [6, 2, 1, 0, 0, 0]]

theorem momentsD6S4Chunk005_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk005.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

def momentsD6S4Chunk006 : List (List ℕ) :=
  [[6, 3, 0, 0, 0, 0], [7, 1, 1, 0, 0, 0], [7, 2, 0, 0, 0, 0], [8, 1, 0, 0, 0, 0], [9, 0, 0, 0, 0, 0]]

theorem momentsD6S4Chunk006_checked :
    ((massRule 6 4).denCheck 840 && momentsD6S4Chunk006.all ((massRule 6 4).checkMoment 840)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
