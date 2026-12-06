import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD7S4Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0], [2, 1, 1, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0, 0]]

theorem momentsD7S4Chunk001_checked :
    ((massRule 7 4).denCheck 45045 && momentsD7S4Chunk001.all ((massRule 7 4).checkMoment 45045)) = true := by
  decide +kernel

def momentsD7S4Chunk002 : List (List ℕ) :=
  [[3, 1, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 0], [2, 1, 1, 1, 0, 0, 0], [2, 2, 1, 0, 0, 0, 0], [3, 1, 1, 0, 0, 0, 0], [3, 2, 0, 0, 0, 0, 0], [4, 1, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 0]]

theorem momentsD7S4Chunk002_checked :
    ((massRule 7 4).denCheck 45045 && momentsD7S4Chunk002.all ((massRule 7 4).checkMoment 45045)) = true := by
  decide +kernel

def momentsD7S4Chunk003 : List (List ℕ) :=
  [[2, 1, 1, 1, 1, 0, 0], [2, 2, 1, 1, 0, 0, 0], [2, 2, 2, 0, 0, 0, 0], [3, 1, 1, 1, 0, 0, 0], [3, 2, 1, 0, 0, 0, 0], [3, 3, 0, 0, 0, 0, 0], [4, 1, 1, 0, 0, 0, 0], [4, 2, 0, 0, 0, 0, 0], [5, 1, 0, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0, 0]]

theorem momentsD7S4Chunk003_checked :
    ((massRule 7 4).denCheck 45045 && momentsD7S4Chunk003.all ((massRule 7 4).checkMoment 45045)) = true := by
  decide +kernel

def momentsD7S4Chunk004 : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 0], [2, 2, 1, 1, 1, 0, 0], [2, 2, 2, 1, 0, 0, 0], [3, 1, 1, 1, 1, 0, 0], [3, 2, 1, 1, 0, 0, 0], [3, 2, 2, 0, 0, 0, 0], [3, 3, 1, 0, 0, 0, 0], [4, 1, 1, 1, 0, 0, 0], [4, 2, 1, 0, 0, 0, 0]]

theorem momentsD7S4Chunk004_checked :
    ((massRule 7 4).denCheck 45045 && momentsD7S4Chunk004.all ((massRule 7 4).checkMoment 45045)) = true := by
  decide +kernel

def momentsD7S4Chunk005 : List (List ℕ) :=
  [[4, 3, 0, 0, 0, 0, 0], [5, 1, 1, 0, 0, 0, 0], [5, 2, 0, 0, 0, 0, 0], [6, 1, 0, 0, 0, 0, 0], [7, 0, 0, 0, 0, 0, 0], [2, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 0], [2, 2, 2, 1, 1, 0, 0], [2, 2, 2, 2, 0, 0, 0], [3, 1, 1, 1, 1, 1, 0]]

theorem momentsD7S4Chunk005_checked :
    ((massRule 7 4).denCheck 45045 && momentsD7S4Chunk005.all ((massRule 7 4).checkMoment 45045)) = true := by
  decide +kernel

def momentsD7S4Chunk006 : List (List ℕ) :=
  [[3, 2, 1, 1, 1, 0, 0], [3, 2, 2, 1, 0, 0, 0], [3, 3, 1, 1, 0, 0, 0], [3, 3, 2, 0, 0, 0, 0], [4, 1, 1, 1, 1, 0, 0], [4, 2, 1, 1, 0, 0, 0], [4, 2, 2, 0, 0, 0, 0], [4, 3, 1, 0, 0, 0, 0], [4, 4, 0, 0, 0, 0, 0], [5, 1, 1, 1, 0, 0, 0]]

theorem momentsD7S4Chunk006_checked :
    ((massRule 7 4).denCheck 45045 && momentsD7S4Chunk006.all ((massRule 7 4).checkMoment 45045)) = true := by
  decide +kernel

def momentsD7S4Chunk007 : List (List ℕ) :=
  [[5, 2, 1, 0, 0, 0, 0], [5, 3, 0, 0, 0, 0, 0], [6, 1, 1, 0, 0, 0, 0], [6, 2, 0, 0, 0, 0, 0], [7, 1, 0, 0, 0, 0, 0], [8, 0, 0, 0, 0, 0, 0], [2, 2, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1, 0], [2, 2, 2, 2, 1, 0, 0], [3, 1, 1, 1, 1, 1, 1]]

theorem momentsD7S4Chunk007_checked :
    ((massRule 7 4).denCheck 45045 && momentsD7S4Chunk007.all ((massRule 7 4).checkMoment 45045)) = true := by
  decide +kernel

def momentsD7S4Chunk008 : List (List ℕ) :=
  [[3, 2, 1, 1, 1, 1, 0], [3, 2, 2, 1, 1, 0, 0], [3, 2, 2, 2, 0, 0, 0], [3, 3, 1, 1, 1, 0, 0], [3, 3, 2, 1, 0, 0, 0], [3, 3, 3, 0, 0, 0, 0], [4, 1, 1, 1, 1, 1, 0], [4, 2, 1, 1, 1, 0, 0], [4, 2, 2, 1, 0, 0, 0], [4, 3, 1, 1, 0, 0, 0]]

theorem momentsD7S4Chunk008_checked :
    ((massRule 7 4).denCheck 45045 && momentsD7S4Chunk008.all ((massRule 7 4).checkMoment 45045)) = true := by
  decide +kernel

def momentsD7S4Chunk009 : List (List ℕ) :=
  [[4, 3, 2, 0, 0, 0, 0], [4, 4, 1, 0, 0, 0, 0], [5, 1, 1, 1, 1, 0, 0], [5, 2, 1, 1, 0, 0, 0], [5, 2, 2, 0, 0, 0, 0], [5, 3, 1, 0, 0, 0, 0], [5, 4, 0, 0, 0, 0, 0], [6, 1, 1, 1, 0, 0, 0], [6, 2, 1, 0, 0, 0, 0], [6, 3, 0, 0, 0, 0, 0]]

theorem momentsD7S4Chunk009_checked :
    ((massRule 7 4).denCheck 45045 && momentsD7S4Chunk009.all ((massRule 7 4).checkMoment 45045)) = true := by
  decide +kernel

def momentsD7S4Chunk010 : List (List ℕ) :=
  [[7, 1, 1, 0, 0, 0, 0], [7, 2, 0, 0, 0, 0, 0], [8, 1, 0, 0, 0, 0, 0], [9, 0, 0, 0, 0, 0, 0]]

theorem momentsD7S4Chunk010_checked :
    ((massRule 7 4).denCheck 45045 && momentsD7S4Chunk010.all ((massRule 7 4).checkMoment 45045)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
