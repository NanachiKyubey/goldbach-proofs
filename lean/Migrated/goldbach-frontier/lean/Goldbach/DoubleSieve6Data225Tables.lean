import Goldbach.DoubleSieve6Score

namespace Goldbach.DS6.Finite

def compactGrid : Grid :=
  ⟨3600, 464, 2032, 566, [464, 566, 928, 1104, 1466, 1800, 1916], [1104, 1568, 1800, 2032], [1104, 1568, 1800], [1104, 1568, 1800, 2032]⟩

def compactD1 : NatTable :=
  ⟨10000000, [
    (.constant, ⟨10000000, 0⟩),
    (.full 0, ⟨0, 37500000⟩),
    (.typeI [0] none, ⟨0, 10000000⟩),
    (.typeI [1] none, ⟨0, 10000000⟩),
    (.typeI [2] none, ⟨0, 10000000⟩),
    (.typeI [3] none, ⟨0, 10000000⟩),
    (.typeI [4] none, ⟨0, 10000000⟩),
    (.typeI [5] none, ⟨10000000, 0⟩),
    (.typeI [0, 1] (some 0), ⟨5000000, 0⟩),
    (.typeI [0, 0, 0] (some 1), ⟨0, 25000000⟩),
    (.typeI [0, 0, 1] (some 1), ⟨0, 20000000⟩),
    (.typeI [0, 1] (some 1), ⟨5000000, 0⟩),
    (.typeI [0, 2] (some 1), ⟨5000000, 0⟩),
    (.typeI [1, 1] (some 1), ⟨10000000, 0⟩),
    (.typeI [1, 2] (some 1), ⟨10000000, 0⟩),
    (.typeI [0, 0, 0] (some 2), ⟨0, 25000000⟩),
    (.typeI [0, 0, 1] (some 2), ⟨0, 20000000⟩),
    (.typeI [0, 1, 1] (some 2), ⟨0, 20000000⟩),
    (.typeI [0, 2] (some 2), ⟨0, 15000000⟩),
    (.typeI [0, 3] (some 2), ⟨0, 10000000⟩),
    (.typeI [1, 1] (some 2), ⟨0, 10000000⟩),
    (.typeI [1, 1, 1] (some 2), ⟨0, 20000000⟩),
    (.typeI [1, 2] (some 2), ⟨0, 10000000⟩),
    (.typeI [1, 3] (some 2), ⟨0, 10000000⟩),
    (.typeI [0, 0, 0, 0] (some 3), ⟨20000000, 0⟩),
    (.typeI [0, 0, 0, 1] (some 3), ⟨20000000, 0⟩),
    (.typeI [0, 3] (some 3), ⟨20000000, 0⟩),
    (.typeI [0, 4] (some 3), ⟨20000000, 0⟩),
    (.typeI [1, 1] (some 3), ⟨20000000, 0⟩),
    (.typeI [1, 2] (some 3), ⟨20000000, 0⟩),
    (.typeI [1, 3] (some 3), ⟨20000000, 0⟩),
    (.typeI [2, 2] (some 3), ⟨20000000, 0⟩),
    (.split 0 0 none, ⟨80000000, 0⟩),
    (.split 0 1 none, ⟨75000000, 0⟩)]⟩

def compactD2 : NatTable :=
  ⟨10000000, [
    (.constant, ⟨10000000, 0⟩),
    (.full 0, ⟨0, 41111111⟩),
    (.typeI [0] none, ⟨0, 10000000⟩),
    (.typeI [1] none, ⟨0, 7777778⟩),
    (.typeI [2] none, ⟨0, 5555556⟩),
    (.typeI [3] none, ⟨0, 3333333⟩),
    (.typeI [4] none, ⟨0, 1111111⟩),
    (.typeI [0, 0] (some 0), ⟨14444444, 0⟩),
    (.typeI [0, 1] (some 0), ⟨10000000, 0⟩),
    (.typeI [0, 0] (some 1), ⟨14444444, 0⟩),
    (.typeI [0, 0, 0] (some 1), ⟨0, 3333333⟩),
    (.typeI [0, 0, 1] (some 1), ⟨0, 3333333⟩),
    (.typeI [0, 1] (some 1), ⟨10000000, 0⟩),
    (.typeI [0, 2] (some 1), ⟨7777778, 0⟩),
    (.typeI [1, 1] (some 1), ⟨5555556, 0⟩),
    (.typeI [1, 2] (some 1), ⟨3333333, 0⟩),
    (.typeI [0, 0, 0] (some 2), ⟨0, 3333333⟩),
    (.typeI [0, 0, 1] (some 2), ⟨0, 3333333⟩),
    (.typeI [0, 1, 1] (some 2), ⟨0, 3333333⟩),
    (.typeI [0, 2] (some 2), ⟨5555556, 0⟩),
    (.typeI [0, 3] (some 2), ⟨3333333, 0⟩),
    (.typeI [1, 1] (some 2), ⟨3333333, 0⟩),
    (.typeI [1, 1, 1] (some 2), ⟨0, 3333333⟩),
    (.typeI [1, 2] (some 2), ⟨2222222, 0⟩),
    (.typeI [1, 3] (some 2), ⟨1111111, 0⟩),
    (.typeI [0, 0, 0, 0] (some 3), ⟨20000000, 0⟩),
    (.typeI [0, 0, 0, 1] (some 3), ⟨15555556, 0⟩),
    (.typeI [0, 0, 1] (some 3), ⟨0, 2222222⟩),
    (.typeI [0, 1, 1] (some 3), ⟨0, 2222222⟩),
    (.typeI [0, 3] (some 3), ⟨6666667, 0⟩),
    (.typeI [0, 4] (some 3), ⟨4444444, 0⟩),
    (.typeI [1, 1] (some 3), ⟨4444444, 0⟩),
    (.typeI [1, 1, 1] (some 3), ⟨0, 2222222⟩),
    (.typeI [1, 2] (some 3), ⟨4444444, 0⟩),
    (.typeI [1, 3] (some 3), ⟨2222222, 0⟩),
    (.typeI [2, 2] (some 3), ⟨2222222, 0⟩),
    (.split 0 0 none, ⟨80000000, 0⟩),
    (.split 0 1 none, ⟨80000000, 0⟩)]⟩

def compactD3 : NatTable :=
  ⟨10000000, [
    (.full 0, ⟨40000000, 0⟩),
    (.typeI [5] none, ⟨10000000, 0⟩),
    (.typeI [0, 0] (some 0), ⟨0, 10000000⟩),
    (.typeI [0, 1] (some 0), ⟨0, 5000000⟩),
    (.typeI [0, 0] (some 1), ⟨0, 10000000⟩),
    (.typeI [0, 0, 0] (some 1), ⟨0, 15000000⟩),
    (.typeI [0, 0, 1] (some 1), ⟨0, 10000000⟩),
    (.typeI [0, 1] (some 1), ⟨0, 5000000⟩),
    (.typeI [0, 2] (some 1), ⟨0, 5000000⟩),
    (.typeI [0, 1, 1] (some 2), ⟨3333333, 0⟩),
    (.typeI [0, 2] (some 2), ⟨0, 5000000⟩),
    (.split 0 0 none, ⟨0, 75000000⟩),
    (.split 0 1 none, ⟨0, 80000000⟩)]⟩

def compactD4 : NatTable :=
  ⟨10000000, [
    (.full 0, ⟨0, 37777778⟩),
    (.typeI [2] none, ⟨1111111, 0⟩),
    (.typeI [3] none, ⟨2222222, 0⟩),
    (.typeI [0, 0] (some 0), ⟨0, 8888889⟩),
    (.typeI [0, 1] (some 0), ⟨0, 4444444⟩),
    (.typeI [0, 0] (some 1), ⟨0, 8888889⟩),
    (.typeI [0, 0, 0] (some 1), ⟨0, 8000000⟩),
    (.typeI [0, 0, 1] (some 1), ⟨0, 6035714⟩),
    (.typeI [0, 1] (some 1), ⟨0, 4444444⟩),
    (.typeI [0, 2] (some 1), ⟨0, 5555556⟩),
    (.typeI [1, 2] (some 1), ⟨369048, 0⟩),
    (.typeI [0, 0, 0] (some 2), ⟨0, 5777778⟩),
    (.typeI [0, 0, 1] (some 2), ⟨0, 3555556⟩),
    (.typeI [0, 1, 1] (some 2), ⟨0, 1333333⟩),
    (.typeI [0, 2] (some 2), ⟨0, 3333333⟩),
    (.typeI [0, 3] (some 2), ⟨0, 4444444⟩),
    (.typeI [1, 1] (some 2), ⟨2222222, 0⟩),
    (.typeI [1, 1, 1] (some 2), ⟨1666667, 0⟩),
    (.typeI [1, 2] (some 2), ⟨555556, 0⟩),
    (.typeI [0, 0, 1] (some 3), ⟨0, 8888889⟩),
    (.typeI [0, 0, 2] (some 3), ⟨0, 7777778⟩),
    (.typeI [0, 1, 1] (some 3), ⟨0, 4444444⟩),
    (.typeI [0, 3] (some 3), ⟨0, 6666667⟩),
    (.typeI [0, 4] (some 3), ⟨0, 4444444⟩),
    (.typeI [1, 1] (some 3), ⟨2222222, 0⟩),
    (.typeI [1, 2] (some 3), ⟨0, 1111111⟩),
    (.typeI [1, 3] (some 3), ⟨0, 2222222⟩),
    (.typeI [2, 2] (some 3), ⟨0, 1297619⟩),
    (.split 0 0 none, ⟨80000000, 0⟩),
    (.split 0 1 none, ⟨80000000, 0⟩)]⟩

def compact225 : Witness where
  exponent := 29 / 225
  leftGrid := compactGrid
  rightGrid := compactGrid
  tables := ⟨compactD1.table, [(compactD2.table, compactD3.table)], some compactD4.table⟩
  terminalSlot := .left
  peak := 6 / 1
  margin := 23195005217329561118692999615427532526220862146050379 / 2000000000000000000000000000000000000000000000000000000000

end Goldbach.DS6.Finite
