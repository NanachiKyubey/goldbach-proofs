import GBLinnikDir14Grid
namespace GBLinnikDir14
open GBLinnikPureDir7.FP

def boundsPair (N j : ℕ) : ℚ×ℚ := (cosLo N j,cosHi N j)
def cachedCompWeight (w e t : ℚ) (p : ℚ×ℚ) : ℕ := fixedWeightNat t (quadCap w e p.1 p.2)
theorem gridWeight_eq_cache {N : ℕ} {w e t : ℚ} {W : List ℕ} {P : List (ℚ×ℚ)}
    (hp : (List.range N).map (boundsPair N)=P)
    (hw : P.map (cachedCompWeight w e t)=W) :
    (List.range N).map (gridWeight w e t N)=W := by
  rw [←hw,←hp,List.map_map]
  rfl

end GBLinnikDir14
