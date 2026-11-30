import GBLinnikPureDir7Raw
open Finset
namespace GBLinnikPureDir7.Wide

def natCmp (d m : ℕ) (p v : List ℕ) : Bool :=
  (List.zipWith (fun x y => decide (x*d ≤ m*y)) p v).all id

theorem natCmp_read {p v : List ℕ} {d m j : ℕ} (hp : j < p.length)
    (hv : j < v.length) (h : natCmp d m p v = true) :
    p.getD j 0 * d ≤ m * v.getD j 0 := by
  have hz : j < (List.zipWith (fun x y => decide (x*d ≤ m*y)) p v).length := by
    simpa [List.length_zipWith] using And.intro hp hv
  have hh := List.all_eq_true.mp h
    ((List.zipWith (fun x y => decide (x*d ≤ m*y)) p v)[j]) (List.getElem_mem hz)
  rw [List.getElem_zipWith] at hh
  have hh' : decide (p[j]*d ≤ m*v[j]) = true := hh
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hp,List.getElem?_eq_getElem hv]
    using of_decide_eq_true hh'

end GBLinnikPureDir7.Wide
#print axioms GBLinnikPureDir7.Wide.natCmp_read
