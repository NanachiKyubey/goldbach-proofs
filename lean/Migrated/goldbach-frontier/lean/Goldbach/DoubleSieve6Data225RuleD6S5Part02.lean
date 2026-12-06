import Goldbach.DoubleSieve6MassRuleCompute

namespace Goldbach.DS6.Finite

set_option maxRecDepth 20000
set_option maxHeartbeats 0


def momentsD6S5Chunk017 : List (List ℕ) :=
  [[5, 5, 0, 0, 0, 0], [6, 1, 1, 1, 1, 0], [6, 2, 1, 1, 0, 0], [6, 2, 2, 0, 0, 0], [6, 3, 1, 0, 0, 0], [6, 4, 0, 0, 0, 0], [7, 1, 1, 1, 0, 0]]

theorem momentsD6S5Chunk017_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk017.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk018 : List (List ℕ) :=
  [[7, 2, 1, 0, 0, 0], [7, 3, 0, 0, 0, 0], [8, 1, 1, 0, 0, 0], [8, 2, 0, 0, 0, 0], [9, 1, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0], [2, 2, 2, 2, 2, 1]]

theorem momentsD6S5Chunk018_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk018.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk019 : List (List ℕ) :=
  [[3, 2, 2, 2, 1, 1], [3, 2, 2, 2, 2, 0], [3, 3, 2, 1, 1, 1], [3, 3, 2, 2, 1, 0], [3, 3, 3, 1, 1, 0], [3, 3, 3, 2, 0, 0], [4, 2, 2, 1, 1, 1]]

theorem momentsD6S5Chunk019_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk019.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk020 : List (List ℕ) :=
  [[4, 2, 2, 2, 1, 0], [4, 3, 1, 1, 1, 1], [4, 3, 2, 1, 1, 0], [4, 3, 2, 2, 0, 0], [4, 3, 3, 1, 0, 0], [4, 4, 1, 1, 1, 0], [4, 4, 2, 1, 0, 0]]

theorem momentsD6S5Chunk020_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk020.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk021 : List (List ℕ) :=
  [[4, 4, 3, 0, 0, 0], [5, 2, 1, 1, 1, 1], [5, 2, 2, 1, 1, 0], [5, 2, 2, 2, 0, 0], [5, 3, 1, 1, 1, 0], [5, 3, 2, 1, 0, 0], [5, 3, 3, 0, 0, 0]]

theorem momentsD6S5Chunk021_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk021.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk022 : List (List ℕ) :=
  [[5, 4, 1, 1, 0, 0], [5, 4, 2, 0, 0, 0], [5, 5, 1, 0, 0, 0], [6, 1, 1, 1, 1, 1], [6, 2, 1, 1, 1, 0], [6, 2, 2, 1, 0, 0], [6, 3, 1, 1, 0, 0]]

theorem momentsD6S5Chunk022_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk022.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk023 : List (List ℕ) :=
  [[6, 3, 2, 0, 0, 0], [6, 4, 1, 0, 0, 0], [6, 5, 0, 0, 0, 0], [7, 1, 1, 1, 1, 0], [7, 2, 1, 1, 0, 0], [7, 2, 2, 0, 0, 0], [7, 3, 1, 0, 0, 0]]

theorem momentsD6S5Chunk023_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk023.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk024 : List (List ℕ) :=
  [[7, 4, 0, 0, 0, 0], [8, 1, 1, 1, 0, 0], [8, 2, 1, 0, 0, 0], [8, 3, 0, 0, 0, 0], [9, 1, 1, 0, 0, 0], [9, 2, 0, 0, 0, 0], [10, 1, 0, 0, 0, 0]]

theorem momentsD6S5Chunk024_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk024.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

def momentsD6S5Chunk025 : List (List ℕ) :=
  [[11, 0, 0, 0, 0, 0]]

theorem momentsD6S5Chunk025_checked :
    ((massRule 6 5).denCheck 1680 && momentsD6S5Chunk025.all ((massRule 6 5).checkMoment 1680)) = true := by
  decide +kernel

end Goldbach.DS6.Finite
