import Goldbach.DoubleSieve6MassCompute
import Goldbach.DoubleSieve6ChambersDet

/-! Decode a mass row as the same simplex used for the geometric checks. -/

namespace Goldbach.DS6.Finite

open Finset MeasureTheory DS5Chambers

/-- Read the simplex's homogeneous coordinates from the common-denominator
columns used by quadrature. -/
def MassInput.simplex {n : ℕ} (T : MassInput) (g : Grid) : Simplex n :=
  fun j => ⟨fun i => g.denominator * (T.columns[i.val]!).getD j.val 0, T.unitDen⟩

noncomputable def MassInput.vertices {k : ℕ} (T : MassInput) : Fin k → Fin k → ℝ :=
  fun j i => ((T.columns[i.val]!).getD j.val 0 : ℝ) / T.unitDen

theorem MassInput.coordinates_eq {n : ℕ} (T : MassInput) {g : Grid} (hg : 0 < g.denominator)
    (j i : Fin (n + 1)) : ((T.simplex g j).coordinates g i) = T.vertices j i := by
  have hG : (0 : ℝ) < g.denominator := by exact_mod_cast hg
  simp only [MassInput.simplex, MassInput.vertices, Point.coordinates, Nat.cast_mul]
  rw [mul_div_mul_left _ _ hG.ne']

/-- A reduced volume fraction is checked against the unsigned integer
edge determinant over the common vertex denominator. -/
def MassInput.volumeCheck (T : MassInput) (n : ℕ) : Bool :=
  let v : Fin (n + 1) → Fin n → ℕ := fun j i => (T.columns[i.val]!).getD j.val 0
  decide (0 < T.unitDen ∧ 0 < T.volumeNum ∧
    T.volumeNum * (T.unitDen ^ n * n.factorial) = T.volumeDen * laneAbs (determinant n (vertexDiff v)))

theorem MassInput.volumeCheck_sound {T : MassInput} {n : ℕ} {g : Grid} (hg : 0 < g.denominator)
    (h : T.volumeCheck n = true) :
    volume.real ((T.simplex (n := n) g).hull g) = (T.volumeNum : ℝ) / T.volumeDen := by
  simp only [MassInput.volumeCheck, decide_eq_true_eq] at h
  have he : (T.simplex (n := n) g).free g = fun j (i : Fin n) =>
      ((T.columns[i.val]!).getD j.val 0 : ℝ) / T.unitDen := by
    funext j i
    exact T.coordinates_eq hg j i.castSucc
  rw [Simplex.hull, he]
  exact volume_of_det _ h.1 h.2.1 h.2.2

end Goldbach.DS6.Finite
