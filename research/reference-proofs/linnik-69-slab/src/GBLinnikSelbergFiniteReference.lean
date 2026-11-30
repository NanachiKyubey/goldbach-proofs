import GBLinnikSelbergFiniteMath
open GBLinnikSelbergWeighted

namespace GBLinnikSelbergFiniteReference

def selbergGrid : List ℕ := [12000,18000,24000,32000,44000,60000,90000,140000,220000]

def scale : ℕ := 10^12

def rowCheck (z : ℕ) : Bool :=
  let c := (phiStarSet z).card
  let g := Gint scale z
  selbergMaskRows.all fun (mask,num,den) =>
    (2041 * num) * (Aint scale z mask)^2 ≤ (1000 * den) * scale * g * c^2

def gridCheck : Bool := selbergGrid.all rowCheck

theorem directedRows_of_rowCheck {z : ℕ} (h : rowCheck z = true) :
    DirectedRows scale z := by
  intro k hk
  have hh := List.all_eq_true.mp h k hk
  exact of_decide_eq_true hh

theorem directedRows_of_gridCheck {z : ℕ} (hz : z ∈ selbergGrid) (h : gridCheck = true) :
    DirectedRows scale z := directedRows_of_rowCheck (List.all_eq_true.mp h z hz)

end GBLinnikSelbergFiniteReference

#print axioms GBLinnikSelbergFiniteReference.directedRows_of_gridCheck
