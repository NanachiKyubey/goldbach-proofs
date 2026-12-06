import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD7S5Chunk033 : List (List ℕ) :=
  [[8, 1, 1, 0, 0, 0, 0], [8, 2, 0, 0, 0, 0, 0], [9, 1, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0]]

theorem momentsD7S5Chunk033_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk033.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk034 : List (List ℕ) :=
  [[2, 2, 2, 2, 1, 1, 1], [2, 2, 2, 2, 2, 1, 0], [3, 2, 2, 1, 1, 1, 1], [3, 2, 2, 2, 1, 1, 0]]

theorem momentsD7S5Chunk034_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk034.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk035 : List (List ℕ) :=
  [[3, 2, 2, 2, 2, 0, 0], [3, 3, 1, 1, 1, 1, 1], [3, 3, 2, 1, 1, 1, 0], [3, 3, 2, 2, 1, 0, 0]]

theorem momentsD7S5Chunk035_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk035.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk036 : List (List ℕ) :=
  [[3, 3, 3, 1, 1, 0, 0], [3, 3, 3, 2, 0, 0, 0], [4, 2, 1, 1, 1, 1, 1], [4, 2, 2, 1, 1, 1, 0]]

theorem momentsD7S5Chunk036_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk036.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk037 : List (List ℕ) :=
  [[4, 2, 2, 2, 1, 0, 0], [4, 3, 1, 1, 1, 1, 0], [4, 3, 2, 1, 1, 0, 0], [4, 3, 2, 2, 0, 0, 0]]

theorem momentsD7S5Chunk037_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk037.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk038 : List (List ℕ) :=
  [[4, 3, 3, 1, 0, 0, 0], [4, 4, 1, 1, 1, 0, 0], [4, 4, 2, 1, 0, 0, 0], [4, 4, 3, 0, 0, 0, 0]]

theorem momentsD7S5Chunk038_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk038.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk039 : List (List ℕ) :=
  [[5, 1, 1, 1, 1, 1, 1], [5, 2, 1, 1, 1, 1, 0], [5, 2, 2, 1, 1, 0, 0], [5, 2, 2, 2, 0, 0, 0]]

theorem momentsD7S5Chunk039_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk039.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk040 : List (List ℕ) :=
  [[5, 3, 1, 1, 1, 0, 0], [5, 3, 2, 1, 0, 0, 0], [5, 3, 3, 0, 0, 0, 0], [5, 4, 1, 1, 0, 0, 0]]

theorem momentsD7S5Chunk040_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk040.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk041 : List (List ℕ) :=
  [[5, 4, 2, 0, 0, 0, 0], [5, 5, 1, 0, 0, 0, 0], [6, 1, 1, 1, 1, 1, 0], [6, 2, 1, 1, 1, 0, 0]]

theorem momentsD7S5Chunk041_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk041.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk042 : List (List ℕ) :=
  [[6, 2, 2, 1, 0, 0, 0], [6, 3, 1, 1, 0, 0, 0], [6, 3, 2, 0, 0, 0, 0], [6, 4, 1, 0, 0, 0, 0]]

theorem momentsD7S5Chunk042_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk042.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk043 : List (List ℕ) :=
  [[6, 5, 0, 0, 0, 0, 0], [7, 1, 1, 1, 1, 0, 0], [7, 2, 1, 1, 0, 0, 0], [7, 2, 2, 0, 0, 0, 0]]

theorem momentsD7S5Chunk043_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk043.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk044 : List (List ℕ) :=
  [[7, 3, 1, 0, 0, 0, 0], [7, 4, 0, 0, 0, 0, 0], [8, 1, 1, 1, 0, 0, 0], [8, 2, 1, 0, 0, 0, 0]]

theorem momentsD7S5Chunk044_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk044.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk045 : List (List ℕ) :=
  [[8, 3, 0, 0, 0, 0, 0], [9, 1, 1, 0, 0, 0, 0], [9, 2, 0, 0, 0, 0, 0], [10, 1, 0, 0, 0, 0, 0]]

theorem momentsD7S5Chunk045_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk045.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk046 : List (List ℕ) :=
  [[11, 0, 0, 0, 0, 0, 0]]

theorem momentsD7S5Chunk046_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk046.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
