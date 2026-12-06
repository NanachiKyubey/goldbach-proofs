import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD7S5Chunk001 : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 0, 0]]

theorem momentsD7S5Chunk001_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk001.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk002 : List (List ℕ) :=
  [[1, 1, 1, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0], [3, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 0, 0, 0]]

theorem momentsD7S5Chunk002_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk002.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk003 : List (List ℕ) :=
  [[2, 1, 1, 0, 0, 0, 0], [2, 2, 0, 0, 0, 0, 0], [3, 1, 0, 0, 0, 0, 0], [4, 0, 0, 0, 0, 0, 0]]

theorem momentsD7S5Chunk003_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk003.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk004 : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 0, 0], [2, 1, 1, 1, 0, 0, 0], [2, 2, 1, 0, 0, 0, 0], [3, 1, 1, 0, 0, 0, 0]]

theorem momentsD7S5Chunk004_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk004.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk005 : List (List ℕ) :=
  [[3, 2, 0, 0, 0, 0, 0], [4, 1, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 0]]

theorem momentsD7S5Chunk005_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk005.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk006 : List (List ℕ) :=
  [[2, 1, 1, 1, 1, 0, 0], [2, 2, 1, 1, 0, 0, 0], [2, 2, 2, 0, 0, 0, 0], [3, 1, 1, 1, 0, 0, 0]]

theorem momentsD7S5Chunk006_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk006.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk007 : List (List ℕ) :=
  [[3, 2, 1, 0, 0, 0, 0], [3, 3, 0, 0, 0, 0, 0], [4, 1, 1, 0, 0, 0, 0], [4, 2, 0, 0, 0, 0, 0]]

theorem momentsD7S5Chunk007_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk007.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk008 : List (List ℕ) :=
  [[5, 1, 0, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 0]]

theorem momentsD7S5Chunk008_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk008.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk009 : List (List ℕ) :=
  [[2, 2, 1, 1, 1, 0, 0], [2, 2, 2, 1, 0, 0, 0], [3, 1, 1, 1, 1, 0, 0], [3, 2, 1, 1, 0, 0, 0]]

theorem momentsD7S5Chunk009_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk009.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk010 : List (List ℕ) :=
  [[3, 2, 2, 0, 0, 0, 0], [3, 3, 1, 0, 0, 0, 0], [4, 1, 1, 1, 0, 0, 0], [4, 2, 1, 0, 0, 0, 0]]

theorem momentsD7S5Chunk010_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk010.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk011 : List (List ℕ) :=
  [[4, 3, 0, 0, 0, 0, 0], [5, 1, 1, 0, 0, 0, 0], [5, 2, 0, 0, 0, 0, 0], [6, 1, 0, 0, 0, 0, 0]]

theorem momentsD7S5Chunk011_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk011.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk012 : List (List ℕ) :=
  [[7, 0, 0, 0, 0, 0, 0], [2, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 0], [2, 2, 2, 1, 1, 0, 0]]

theorem momentsD7S5Chunk012_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk012.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk013 : List (List ℕ) :=
  [[2, 2, 2, 2, 0, 0, 0], [3, 1, 1, 1, 1, 1, 0], [3, 2, 1, 1, 1, 0, 0], [3, 2, 2, 1, 0, 0, 0]]

theorem momentsD7S5Chunk013_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk013.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk014 : List (List ℕ) :=
  [[3, 3, 1, 1, 0, 0, 0], [3, 3, 2, 0, 0, 0, 0], [4, 1, 1, 1, 1, 0, 0], [4, 2, 1, 1, 0, 0, 0]]

theorem momentsD7S5Chunk014_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk014.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk015 : List (List ℕ) :=
  [[4, 2, 2, 0, 0, 0, 0], [4, 3, 1, 0, 0, 0, 0], [4, 4, 0, 0, 0, 0, 0], [5, 1, 1, 1, 0, 0, 0]]

theorem momentsD7S5Chunk015_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk015.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk016 : List (List ℕ) :=
  [[5, 2, 1, 0, 0, 0, 0], [5, 3, 0, 0, 0, 0, 0], [6, 1, 1, 0, 0, 0, 0], [6, 2, 0, 0, 0, 0, 0]]

theorem momentsD7S5Chunk016_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk016.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
