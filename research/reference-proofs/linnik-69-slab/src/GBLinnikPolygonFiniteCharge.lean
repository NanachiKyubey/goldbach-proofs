import GBLinnikPolygonBatch
import GBLinnikTableWitness

open Finset
namespace GBLinnikPolygon.Batch
/-- Exact arithmetic envelope for any already-certified polygon coefficients.
The final layer (index n) is the full two-disc upper bound. -/
def envelope (r : Array Layer) : ℕ → ℚ
  | 0 => 0
  | j+1 => max (envelope r j)
    (if j+1 < r.size then r[j+1]!.rad * max (0:ℚ) (r[j+1]!.top-r[0]!.top)
      else max (0:ℚ) (1-r[0]!.top))

def charge (r : Array Layer) (S₂ : ℚ) (ε : Array ℚ) : ℚ :=
  S₂ * ∑ j ∈ range r.size, (envelope r (j+1)-envelope r j)*ε[j]!

theorem envelope_mono (r : Array Layer) : Monotone (envelope r) :=
  monotone_nat_of_le_succ (fun _ => le_max_left _ _)

theorem envelope_ge (r : Array Layer) (j : ℕ) (hj : 0 < j) (h : j < r.size) :
    r[j]!.rad * max (0:ℚ) (r[j]!.top-r[0]!.top) ≤ envelope r j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [envelope,if_pos h]
  exact le_max_right _ _

theorem envelope_top (r : Array Layer) (hr : 0 < r.size) :
    max (0:ℚ) (1-r[0]!.top) ≤ envelope r r.size := by
  generalize hn : r.size=k at hr ⊢
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [envelope,hn,lt_self_iff_false,ite_false]
  exact le_max_right _ _

theorem charge_cast (r : Array Layer) (S₂ : ℚ) (ε : Array ℚ) :
    (charge r S₂ ε : ℝ) = (S₂:ℝ) *
      ∑ j ∈ range r.size, ((envelope r (j+1):ℝ)-(envelope r j:ℝ))*(ε[j]!:ℝ) := by
  unfold charge
  push_cast
  rfl
end GBLinnikPolygon.Batch
