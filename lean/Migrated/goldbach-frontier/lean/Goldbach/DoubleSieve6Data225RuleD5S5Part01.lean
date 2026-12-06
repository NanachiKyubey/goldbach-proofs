import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD5S5Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [1, 1, 0, 0, 0], [2, 0, 0, 0, 0], [1, 1, 1, 0, 0], [2, 1, 0, 0, 0], [3, 0, 0, 0, 0], [1, 1, 1, 1, 0], [2, 1, 1, 0, 0], [2, 2, 0, 0, 0], [3, 1, 0, 0, 0], [4, 0, 0, 0, 0], [1, 1, 1, 1, 1], [2, 1, 1, 1, 0]]

theorem momentsD5S5Chunk001_checked :
    ((massRule 5 5).denCheck 45045 && momentsD5S5Chunk001.all ((massRule 5 5).checkMoment 45045)) = true := by
  decide +kernel

def momentsD5S5Chunk002 : List (List ℕ) :=
  [[2, 2, 1, 0, 0], [3, 1, 1, 0, 0], [3, 2, 0, 0, 0], [4, 1, 0, 0, 0], [5, 0, 0, 0, 0], [2, 1, 1, 1, 1], [2, 2, 1, 1, 0], [2, 2, 2, 0, 0], [3, 1, 1, 1, 0], [3, 2, 1, 0, 0], [3, 3, 0, 0, 0], [4, 1, 1, 0, 0], [4, 2, 0, 0, 0], [5, 1, 0, 0, 0]]

theorem momentsD5S5Chunk002_checked :
    ((massRule 5 5).denCheck 45045 && momentsD5S5Chunk002.all ((massRule 5 5).checkMoment 45045)) = true := by
  decide +kernel

def momentsD5S5Chunk003 : List (List ℕ) :=
  [[6, 0, 0, 0, 0], [2, 2, 1, 1, 1], [2, 2, 2, 1, 0], [3, 1, 1, 1, 1], [3, 2, 1, 1, 0], [3, 2, 2, 0, 0], [3, 3, 1, 0, 0], [4, 1, 1, 1, 0], [4, 2, 1, 0, 0], [4, 3, 0, 0, 0], [5, 1, 1, 0, 0], [5, 2, 0, 0, 0], [6, 1, 0, 0, 0], [7, 0, 0, 0, 0]]

theorem momentsD5S5Chunk003_checked :
    ((massRule 5 5).denCheck 45045 && momentsD5S5Chunk003.all ((massRule 5 5).checkMoment 45045)) = true := by
  decide +kernel

def momentsD5S5Chunk004 : List (List ℕ) :=
  [[2, 2, 2, 1, 1], [2, 2, 2, 2, 0], [3, 2, 1, 1, 1], [3, 2, 2, 1, 0], [3, 3, 1, 1, 0], [3, 3, 2, 0, 0], [4, 1, 1, 1, 1], [4, 2, 1, 1, 0], [4, 2, 2, 0, 0], [4, 3, 1, 0, 0], [4, 4, 0, 0, 0], [5, 1, 1, 1, 0], [5, 2, 1, 0, 0], [5, 3, 0, 0, 0]]

theorem momentsD5S5Chunk004_checked :
    ((massRule 5 5).denCheck 45045 && momentsD5S5Chunk004.all ((massRule 5 5).checkMoment 45045)) = true := by
  decide +kernel

def momentsD5S5Chunk005 : List (List ℕ) :=
  [[6, 1, 1, 0, 0], [6, 2, 0, 0, 0], [7, 1, 0, 0, 0], [8, 0, 0, 0, 0], [2, 2, 2, 2, 1], [3, 2, 2, 1, 1], [3, 2, 2, 2, 0], [3, 3, 1, 1, 1], [3, 3, 2, 1, 0], [3, 3, 3, 0, 0], [4, 2, 1, 1, 1], [4, 2, 2, 1, 0], [4, 3, 1, 1, 0], [4, 3, 2, 0, 0]]

theorem momentsD5S5Chunk005_checked :
    ((massRule 5 5).denCheck 45045 && momentsD5S5Chunk005.all ((massRule 5 5).checkMoment 45045)) = true := by
  decide +kernel

def momentsD5S5Chunk006 : List (List ℕ) :=
  [[4, 4, 1, 0, 0], [5, 1, 1, 1, 1], [5, 2, 1, 1, 0], [5, 2, 2, 0, 0], [5, 3, 1, 0, 0], [5, 4, 0, 0, 0], [6, 1, 1, 1, 0], [6, 2, 1, 0, 0], [6, 3, 0, 0, 0], [7, 1, 1, 0, 0], [7, 2, 0, 0, 0], [8, 1, 0, 0, 0], [9, 0, 0, 0, 0], [2, 2, 2, 2, 2]]

theorem momentsD5S5Chunk006_checked :
    ((massRule 5 5).denCheck 45045 && momentsD5S5Chunk006.all ((massRule 5 5).checkMoment 45045)) = true := by
  decide +kernel

def momentsD5S5Chunk007 : List (List ℕ) :=
  [[3, 2, 2, 2, 1], [3, 3, 2, 1, 1], [3, 3, 2, 2, 0], [3, 3, 3, 1, 0], [4, 2, 2, 1, 1], [4, 2, 2, 2, 0], [4, 3, 1, 1, 1], [4, 3, 2, 1, 0], [4, 3, 3, 0, 0], [4, 4, 1, 1, 0], [4, 4, 2, 0, 0], [5, 2, 1, 1, 1], [5, 2, 2, 1, 0], [5, 3, 1, 1, 0]]

theorem momentsD5S5Chunk007_checked :
    ((massRule 5 5).denCheck 45045 && momentsD5S5Chunk007.all ((massRule 5 5).checkMoment 45045)) = true := by
  decide +kernel

def momentsD5S5Chunk008 : List (List ℕ) :=
  [[5, 3, 2, 0, 0], [5, 4, 1, 0, 0], [5, 5, 0, 0, 0], [6, 1, 1, 1, 1], [6, 2, 1, 1, 0], [6, 2, 2, 0, 0], [6, 3, 1, 0, 0], [6, 4, 0, 0, 0], [7, 1, 1, 1, 0], [7, 2, 1, 0, 0], [7, 3, 0, 0, 0], [8, 1, 1, 0, 0], [8, 2, 0, 0, 0], [9, 1, 0, 0, 0]]

theorem momentsD5S5Chunk008_checked :
    ((massRule 5 5).denCheck 45045 && momentsD5S5Chunk008.all ((massRule 5 5).checkMoment 45045)) = true := by
  decide +kernel

def momentsD5S5Chunk009 : List (List ℕ) :=
  [[10, 0, 0, 0, 0], [3, 2, 2, 2, 2], [3, 3, 2, 2, 1], [3, 3, 3, 1, 1], [3, 3, 3, 2, 0], [4, 2, 2, 2, 1], [4, 3, 2, 1, 1], [4, 3, 2, 2, 0], [4, 3, 3, 1, 0], [4, 4, 1, 1, 1], [4, 4, 2, 1, 0], [4, 4, 3, 0, 0], [5, 2, 2, 1, 1], [5, 2, 2, 2, 0]]

theorem momentsD5S5Chunk009_checked :
    ((massRule 5 5).denCheck 45045 && momentsD5S5Chunk009.all ((massRule 5 5).checkMoment 45045)) = true := by
  decide +kernel

def momentsD5S5Chunk010 : List (List ℕ) :=
  [[5, 3, 1, 1, 1], [5, 3, 2, 1, 0], [5, 3, 3, 0, 0], [5, 4, 1, 1, 0], [5, 4, 2, 0, 0], [5, 5, 1, 0, 0], [6, 2, 1, 1, 1], [6, 2, 2, 1, 0], [6, 3, 1, 1, 0], [6, 3, 2, 0, 0], [6, 4, 1, 0, 0], [6, 5, 0, 0, 0], [7, 1, 1, 1, 1], [7, 2, 1, 1, 0]]

theorem momentsD5S5Chunk010_checked :
    ((massRule 5 5).denCheck 45045 && momentsD5S5Chunk010.all ((massRule 5 5).checkMoment 45045)) = true := by
  decide +kernel

def momentsD5S5Chunk011 : List (List ℕ) :=
  [[7, 2, 2, 0, 0], [7, 3, 1, 0, 0], [7, 4, 0, 0, 0], [8, 1, 1, 1, 0], [8, 2, 1, 0, 0], [8, 3, 0, 0, 0], [9, 1, 1, 0, 0], [9, 2, 0, 0, 0], [10, 1, 0, 0, 0], [11, 0, 0, 0, 0]]

theorem momentsD5S5Chunk011_checked :
    ((massRule 5 5).denCheck 45045 && momentsD5S5Chunk011.all ((massRule 5 5).checkMoment 45045)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
