import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD6S5Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0], [2, 1, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0]]

theorem momentsD6S5Chunk001_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk001.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk002 : List (List ℕ) :=
  [[1, 1, 1, 1, 0, 0], [2, 1, 1, 0, 0, 0], [2, 2, 0, 0, 0, 0], [3, 1, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0], [2, 1, 1, 1, 0, 0]]

theorem momentsD6S5Chunk002_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk002.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk003 : List (List ℕ) :=
  [[2, 2, 1, 0, 0, 0], [3, 1, 1, 0, 0, 0], [3, 2, 0, 0, 0, 0], [4, 1, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 0]]

theorem momentsD6S5Chunk003_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk003.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk004 : List (List ℕ) :=
  [[2, 2, 1, 1, 0, 0], [2, 2, 2, 0, 0, 0], [3, 1, 1, 1, 0, 0], [3, 2, 1, 0, 0, 0], [3, 3, 0, 0, 0, 0], [4, 1, 1, 0, 0, 0], [4, 2, 0, 0, 0, 0]]

theorem momentsD6S5Chunk004_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk004.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk005 : List (List ℕ) :=
  [[5, 1, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0], [2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 0], [2, 2, 2, 1, 0, 0], [3, 1, 1, 1, 1, 0], [3, 2, 1, 1, 0, 0]]

theorem momentsD6S5Chunk005_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk005.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk006 : List (List ℕ) :=
  [[3, 2, 2, 0, 0, 0], [3, 3, 1, 0, 0, 0], [4, 1, 1, 1, 0, 0], [4, 2, 1, 0, 0, 0], [4, 3, 0, 0, 0, 0], [5, 1, 1, 0, 0, 0], [5, 2, 0, 0, 0, 0]]

theorem momentsD6S5Chunk006_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk006.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk007 : List (List ℕ) :=
  [[6, 1, 0, 0, 0, 0], [7, 0, 0, 0, 0, 0], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1, 0], [2, 2, 2, 2, 0, 0], [3, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1, 0]]

theorem momentsD6S5Chunk007_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk007.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk008 : List (List ℕ) :=
  [[3, 2, 2, 1, 0, 0], [3, 3, 1, 1, 0, 0], [3, 3, 2, 0, 0, 0], [4, 1, 1, 1, 1, 0], [4, 2, 1, 1, 0, 0], [4, 2, 2, 0, 0, 0], [4, 3, 1, 0, 0, 0]]

theorem momentsD6S5Chunk008_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk008.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk009 : List (List ℕ) :=
  [[4, 4, 0, 0, 0, 0], [5, 1, 1, 1, 0, 0], [5, 2, 1, 0, 0, 0], [5, 3, 0, 0, 0, 0], [6, 1, 1, 0, 0, 0], [6, 2, 0, 0, 0, 0], [7, 1, 0, 0, 0, 0]]

theorem momentsD6S5Chunk009_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk009.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk010 : List (List ℕ) :=
  [[8, 0, 0, 0, 0, 0], [2, 2, 2, 1, 1, 1], [2, 2, 2, 2, 1, 0], [3, 2, 1, 1, 1, 1], [3, 2, 2, 1, 1, 0], [3, 2, 2, 2, 0, 0], [3, 3, 1, 1, 1, 0]]

theorem momentsD6S5Chunk010_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk010.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk011 : List (List ℕ) :=
  [[3, 3, 2, 1, 0, 0], [3, 3, 3, 0, 0, 0], [4, 1, 1, 1, 1, 1], [4, 2, 1, 1, 1, 0], [4, 2, 2, 1, 0, 0], [4, 3, 1, 1, 0, 0], [4, 3, 2, 0, 0, 0]]

theorem momentsD6S5Chunk011_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk011.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk012 : List (List ℕ) :=
  [[4, 4, 1, 0, 0, 0], [5, 1, 1, 1, 1, 0], [5, 2, 1, 1, 0, 0], [5, 2, 2, 0, 0, 0], [5, 3, 1, 0, 0, 0], [5, 4, 0, 0, 0, 0], [6, 1, 1, 1, 0, 0]]

theorem momentsD6S5Chunk012_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk012.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk013 : List (List ℕ) :=
  [[6, 2, 1, 0, 0, 0], [6, 3, 0, 0, 0, 0], [7, 1, 1, 0, 0, 0], [7, 2, 0, 0, 0, 0], [8, 1, 0, 0, 0, 0], [9, 0, 0, 0, 0, 0], [2, 2, 2, 2, 1, 1]]

theorem momentsD6S5Chunk013_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk013.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk014 : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 0], [3, 2, 2, 1, 1, 1], [3, 2, 2, 2, 1, 0], [3, 3, 1, 1, 1, 1], [3, 3, 2, 1, 1, 0], [3, 3, 2, 2, 0, 0], [3, 3, 3, 1, 0, 0]]

theorem momentsD6S5Chunk014_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk014.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk015 : List (List ℕ) :=
  [[4, 2, 1, 1, 1, 1], [4, 2, 2, 1, 1, 0], [4, 2, 2, 2, 0, 0], [4, 3, 1, 1, 1, 0], [4, 3, 2, 1, 0, 0], [4, 3, 3, 0, 0, 0], [4, 4, 1, 1, 0, 0]]

theorem momentsD6S5Chunk015_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk015.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk016 : List (List ℕ) :=
  [[4, 4, 2, 0, 0, 0], [5, 1, 1, 1, 1, 1], [5, 2, 1, 1, 1, 0], [5, 2, 2, 1, 0, 0], [5, 3, 1, 1, 0, 0], [5, 3, 2, 0, 0, 0], [5, 4, 1, 0, 0, 0]]

theorem momentsD6S5Chunk016_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk016.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
