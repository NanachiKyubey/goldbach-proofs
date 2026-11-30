import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.Basic

theorem Conjectures.Cuts.Task5399f8568f53bb9d20bc647f :
    ∀ (x1 x2 : ℕ) (x3 x4 : ℤ), (0 : ℕ) < x1 → ↑x1 * x4 = ↑x2 * x3 → x1 / x1.gcd x3.natAbs ∣ x2 ∧ x4 = ↑x2 * x3 / ↑x1 := by
  intro L s D E hL h
  let g := L.gcd D.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hL
  have hlen : (L/g)*g = L := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hrise : (D.natAbs/g)*g = D.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have habs : L*E.natAbs = s*D.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs h
  have hred : (L/g)*E.natAbs = s*(D.natAbs/g) := by
    apply Nat.mul_right_cancel hg
    calc
      (L/g)*E.natAbs*g = (L/g*g)*E.natAbs := by ac_rfl
      _ = s*D.natAbs := by rw [hlen, habs]
      _ = s*(D.natAbs/g)*g := by rw [Nat.mul_assoc,hrise]
  refine ⟨(Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right ⟨E.natAbs, hred.symm⟩, ?_⟩
  rw [← h, Int.mul_ediv_cancel_left _ (by omega)]
