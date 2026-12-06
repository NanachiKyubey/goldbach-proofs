import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD7S5Chunk017 : List (List ℕ) :=
  [[7, 1, 0, 0, 0, 0, 0], [8, 0, 0, 0, 0, 0, 0], [2, 2, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1, 0]]

theorem momentsD7S5Chunk017_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk017.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk018 : List (List ℕ) :=
  [[2, 2, 2, 2, 1, 0, 0], [3, 1, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1, 1, 0], [3, 2, 2, 1, 1, 0, 0]]

theorem momentsD7S5Chunk018_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk018.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk019 : List (List ℕ) :=
  [[3, 2, 2, 2, 0, 0, 0], [3, 3, 1, 1, 1, 0, 0], [3, 3, 2, 1, 0, 0, 0], [3, 3, 3, 0, 0, 0, 0]]

theorem momentsD7S5Chunk019_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk019.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk020 : List (List ℕ) :=
  [[4, 1, 1, 1, 1, 1, 0], [4, 2, 1, 1, 1, 0, 0], [4, 2, 2, 1, 0, 0, 0], [4, 3, 1, 1, 0, 0, 0]]

theorem momentsD7S5Chunk020_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk020.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk021 : List (List ℕ) :=
  [[4, 3, 2, 0, 0, 0, 0], [4, 4, 1, 0, 0, 0, 0], [5, 1, 1, 1, 1, 0, 0], [5, 2, 1, 1, 0, 0, 0]]

theorem momentsD7S5Chunk021_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk021.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk022 : List (List ℕ) :=
  [[5, 2, 2, 0, 0, 0, 0], [5, 3, 1, 0, 0, 0, 0], [5, 4, 0, 0, 0, 0, 0], [6, 1, 1, 1, 0, 0, 0]]

theorem momentsD7S5Chunk022_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk022.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk023 : List (List ℕ) :=
  [[6, 2, 1, 0, 0, 0, 0], [6, 3, 0, 0, 0, 0, 0], [7, 1, 1, 0, 0, 0, 0], [7, 2, 0, 0, 0, 0, 0]]

theorem momentsD7S5Chunk023_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk023.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk024 : List (List ℕ) :=
  [[8, 1, 0, 0, 0, 0, 0], [9, 0, 0, 0, 0, 0, 0], [2, 2, 2, 1, 1, 1, 1], [2, 2, 2, 2, 1, 1, 0]]

theorem momentsD7S5Chunk024_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk024.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk025 : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 0, 0], [3, 2, 1, 1, 1, 1, 1], [3, 2, 2, 1, 1, 1, 0], [3, 2, 2, 2, 1, 0, 0]]

theorem momentsD7S5Chunk025_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk025.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk026 : List (List ℕ) :=
  [[3, 3, 1, 1, 1, 1, 0], [3, 3, 2, 1, 1, 0, 0], [3, 3, 2, 2, 0, 0, 0], [3, 3, 3, 1, 0, 0, 0]]

theorem momentsD7S5Chunk026_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk026.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk027 : List (List ℕ) :=
  [[4, 1, 1, 1, 1, 1, 1], [4, 2, 1, 1, 1, 1, 0], [4, 2, 2, 1, 1, 0, 0], [4, 2, 2, 2, 0, 0, 0]]

theorem momentsD7S5Chunk027_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk027.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk028 : List (List ℕ) :=
  [[4, 3, 1, 1, 1, 0, 0], [4, 3, 2, 1, 0, 0, 0], [4, 3, 3, 0, 0, 0, 0], [4, 4, 1, 1, 0, 0, 0]]

theorem momentsD7S5Chunk028_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk028.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk029 : List (List ℕ) :=
  [[4, 4, 2, 0, 0, 0, 0], [5, 1, 1, 1, 1, 1, 0], [5, 2, 1, 1, 1, 0, 0], [5, 2, 2, 1, 0, 0, 0]]

theorem momentsD7S5Chunk029_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk029.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk030 : List (List ℕ) :=
  [[5, 3, 1, 1, 0, 0, 0], [5, 3, 2, 0, 0, 0, 0], [5, 4, 1, 0, 0, 0, 0], [5, 5, 0, 0, 0, 0, 0]]

theorem momentsD7S5Chunk030_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk030.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk031 : List (List ℕ) :=
  [[6, 1, 1, 1, 1, 0, 0], [6, 2, 1, 1, 0, 0, 0], [6, 2, 2, 0, 0, 0, 0], [6, 3, 1, 0, 0, 0, 0]]

theorem momentsD7S5Chunk031_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk031.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

def momentsD7S5Chunk032 : List (List ℕ) :=
  [[6, 4, 0, 0, 0, 0, 0], [7, 1, 1, 1, 0, 0, 0], [7, 2, 1, 0, 0, 0, 0], [7, 3, 0, 0, 0, 0, 0]]

theorem momentsD7S5Chunk032_checked :
    ((massRule 7 5).denCheck 765765 && momentsD7S5Chunk032.all ((massRule 7 5).checkMoment 765765)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
