import Goldbach.DoubleSieve7Modulus
import Goldbach.DoubleSieve7SpectralEstimateZero
import Batteries.Tactic.OpenPrivate

namespace Goldbach.DS7

open Finset

noncomputable section

open private modulusKernel from Goldbach.DoubleSieve7Modulus

/-- A signed determinant dyad in the lifted opening has exactly the
modulus and sign convention of the varying-coefficient Pascadi average. -/
theorem reducedModulusAverage_dyad_eq_varying (R : ℕ) (H J : ℝ) (f s : ℤ)
    (γ : ℕ → ℝ → ℂ) (weight : ℝ → ℂ) :
    let M := ⌈(5 / 2 : ℝ) * H⌉₊
    (∑ j ∈ determinantDyad J, reducedModulusAverage M R f (s * (j : ℤ))
      (fun h => γ j ((h : ℝ) / H) * weight ((h : ℝ) / H))) =
      varyingModulusAverage R f.natAbs H J (if 0 ≤ f then -s else s) γ weight := by
  intro M
  let E : ℕ ↪ ℕ := ⟨fun i => i + 1, fun _ _ h => Nat.succ.inj h⟩
  have he : Icc 1 M = (range M).map E := by
    ext h
    rw [mem_Icc, mem_map]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨h - 1, mem_range.mpr (by omega), by change h - 1 + 1 = h; omega⟩
    · rintro ⟨i, hi, rfl⟩
      have h := mem_range.mp hi
      change 1 ≤ i + 1 ∧ i + 1 ≤ M
      omega
  unfold varyingModulusAverage
  refine sum_congr rfl fun j _ => ?_
  unfold reducedModulusAverage
  rw [he, sum_map]
  refine sum_congr rfl fun i _ => ?_
  change (if hi : i + 1 = 0 then 0 else
    let _ : NeZero (i + 1) := ⟨hi⟩
    if (i + 1).Coprime R then
      γ j (((i + 1 : ℕ) : ℝ) / H) * weight (((i + 1 : ℕ) : ℝ) / H) *
        reducedKloosterman (h := i + 1) R f (s * (j : ℤ)) else 0) = _
  rw [dif_neg (Nat.succ_ne_zero i)]
  by_cases hi : (i + 1).Coprime R
  · rw [if_pos hi, reducedKloosterman_natAbs, modulusKernel, if_pos hi, mul_assoc]
  · simp [modulusKernel, hi]

end

end Goldbach.DS7
